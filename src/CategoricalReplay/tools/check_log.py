#!/usr/bin/env python3
"""Normalize one node capture and check extracted Fetch, ChainSync, BlockFetch, TxSubmission2 or bounded Notify sessions.

Uses the existing normalizer, preserving its session boundaries and
source maps. Exit 0: all prefixes accepted; 1: protocol rejection; 2: invalid
capture/input; 3: runtime failure or an inconclusive checker invocation.
"""
import argparse
import math
import re
import runpy
import subprocess
import sys
import tempfile
from pathlib import Path

TAGS = {0: "accepted-prefix", 1: "protocol-rejected", 2: "invalid-input"}


def natural(text):
    if not re.fullmatch(r"[0-9]+", text):
        raise argparse.ArgumentTypeError("expected a decimal natural")
    return int(text)


def positive_time(text):
    value = float(text)
    if not math.isfinite(value) or value <= 0:
        raise argparse.ArgumentTypeError("timeout must be positive and finite")
    return value


def heap_size(text):
    if not re.fullmatch(r"[1-9][0-9]*[KMG]?", text):
        raise argparse.ArgumentTypeError("heap must be a positive RTS size, e.g. 1G")
    return text


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("log", type=Path)
    parser.add_argument("--binary", required=True, type=Path,
                        help="unified CategoricalReplay executable")
    parser.add_argument("--protocol", choices=("fetch", "chainsync", "blockfetch", "txsubmission2", "notify"), default="fetch")
    parser.add_argument("--depth", type=natural, default=None)
    parser.add_argument("--connection-lifecycle", action="store_true")
    parser.add_argument("--timeout", type=positive_time, default=60.0,
                        help="per-session checker timeout in seconds (default 60)")
    parser.add_argument("--heap", type=heap_size, default="1G")
    args = parser.parse_args(argv)
    binary = args.binary.resolve()
    depth = args.depth if args.depth is not None else {"fetch": 150, "chainsync": 300, "blockfetch": 100, "txsubmission2": 4, "notify": 1}[args.protocol]
    label = {"fetch": "Fetch", "chainsync": "ChainSync", "blockfetch": "BlockFetch", "txsubmission2": "TxSubmission2", "notify": "Notify"}[args.protocol]
    normalizer = (Path(__file__).resolve().parents[2] /
                  "Network_CSP_Model/Cardano_network/Replay/LogProcessing/normalize_logs.py")
    if not binary.is_file():
        print("inconclusive: checker binary is missing: " + str(binary), file=sys.stderr)
        return 3
    try:
        adapter = runpy.run_path(str(normalizer))
        with tempfile.TemporaryDirectory(prefix="categorical-fetch-") as temporary:
            output = Path(temporary) / "normalized"
            with args.log.open(encoding="utf-8") as stream:
                sessions = adapter["split"](
                    stream, str(output), include_notify=args.protocol == "notify",
                    include_control=args.protocol in ("chainsync", "blockfetch"),
                    include_txsubmission2=args.protocol == "txsubmission2",
                    connection_lifecycle=args.connection_lifecycle)
            if args.protocol != "fetch":
                sessions = [row for row in sessions if row[7] == args.protocol]
            if not sessions:
                print("invalid-input: capture contains no " + label + " sessions", file=sys.stderr)
                return 2
            codes = []
            for row in sessions:
                qualifier = "-" + args.protocol if args.protocol != "fetch" else ""
                session = output / (row[0] + qualifier + "-" + row[2] + ".txt")
                protocol_args = ["--" + args.protocol] if args.protocol != "fetch" else []
                command = [str(binary)] + protocol_args + [str(session), str(depth),
                           "--source-map", str(session.with_suffix(".src")),
                           "+RTS", "-M" + args.heap, "-RTS"]
                print(str(args.log) + ": " + session.name, flush=True)
                try:
                    checked = subprocess.run(command, capture_output=True, text=True,
                                             timeout=args.timeout)
                except (OSError, subprocess.TimeoutExpired) as error:
                    print("inconclusive: " + str(error), file=sys.stderr)
                    codes.append(3)
                    continue
                print(checked.stdout, end="", flush=True)
                if checked.stderr:
                    print(checked.stderr, end="", file=sys.stderr)
                first = checked.stdout.splitlines()
                if (checked.returncode not in TAGS or not first or
                        first[0] != TAGS[checked.returncode]):
                    print("inconclusive: checker verdict tag/exit code missing or inconsistent",
                          file=sys.stderr)
                    codes.append(3)
                else:
                    codes.append(checked.returncode)
            print("checked " + str(len(sessions)) + " " + label + " session(s)")
            # Runtime failures take precedence over input errors and rejections.
            return max(codes)
    except (OSError, ValueError, KeyError, TypeError) as error:
        print("invalid-input: " + str(error), file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
