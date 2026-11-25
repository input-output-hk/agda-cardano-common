#!/usr/bin/env python3
"""Save a reproducible, protocol-isolated categorical replay batch bundle."""
import argparse
import collections
import hashlib
import json
import math
import os
from pathlib import Path
import platform
import re
import runpy
import shutil
import signal
import subprocess
import sys
import time
from datetime import datetime, timezone

SCHEMA_VERSION = 1
DEFAULTS = {"fetch": 150, "chainsync": 300, "blockfetch": 100,
            "txsubmission2": 4, "notify": 1}
PREFIXES = {"fetch": "LeiosFetch.Remote.", "chainsync": "ChainSync.Remote.",
            "blockfetch": "BlockFetch.Remote.", "txsubmission2": "TxSubmission.Remote.",
            "notify": "LeiosNotify.Remote."}
TAGS = {0: "accepted-prefix", 1: "protocol-rejected", 2: "invalid-input"}
EXIT_CODES = {"accepted-prefix": 0, "protocol-rejected": 1, "invalid-input": 2,
              "inconclusive": 3, "incomplete": 4}
NORMALIZER = (Path(__file__).resolve().parents[2] /
              "Network_CSP_Model/Cardano_network/Replay/LogProcessing/normalize_logs.py")


class MissingEvidence(ValueError):
    def __init__(self, line, message):
        super().__init__("raw line " + str(line) + ": " + message)
        self.line = line


class ChangedArtifact(OSError):
    pass


def utc_now():
    return datetime.now(timezone.utc).isoformat()


def natural(text):
    if not re.fullmatch(r"[0-9]+", text):
        raise argparse.ArgumentTypeError("expected a decimal natural")
    return int(text)


def positive_integer(text):
    value = natural(text)
    if value == 0:
        raise argparse.ArgumentTypeError("expected a positive integer")
    return value


def positive_time(text):
    value = float(text)
    if not math.isfinite(value) or value <= 0:
        raise argparse.ArgumentTypeError("timeout must be positive and finite")
    return value


def heap_size(text):
    if not re.fullmatch(r"[1-9][0-9]*[KMG]?", text):
        raise argparse.ArgumentTypeError("expected an RTS heap size such as 1G")
    return text


def fingerprint(path):
    before = path.stat()
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(block)
    after = path.stat()
    if (before.st_size, before.st_mtime_ns, before.st_ino) != (
            after.st_size, after.st_mtime_ns, after.st_ino):
        raise ChangedArtifact(str(path) + " changed while fingerprinting")
    return {"sha256": digest.hexdigest(), "size_bytes": after.st_size}


def write_json(path, value):
    temporary = path.with_name(path.name + ".tmp")
    temporary.write_text(json.dumps(value, indent=2, ensure_ascii=False) + "\n",
                         encoding="utf-8")
    temporary.replace(path)


def pinned_copy(source, destination):
    identity = fingerprint(source)
    shutil.copy2(source, destination)
    if fingerprint(destination) != identity:
        raise ChangedArtifact(str(source) + " changed while being copied")
    return identity


def kill_process(process):
    if process.poll() is not None:
        return
    try:
        if os.name == "posix":
            os.killpg(process.pid, signal.SIGKILL)
        else:
            process.kill()
    except ProcessLookupError:
        pass
    process.wait()


def run_process(command, prefix, output_root, timeout, max_output):
    """Keep output on disk; timeout/overflow never becomes a protocol rejection."""
    stdout = Path(str(prefix) + ".stdout")
    stderr = Path(str(prefix) + ".stderr")
    started = time.monotonic()
    process = None
    failure = None
    error = None
    with stdout.open("wb") as out, stderr.open("wb") as err:
        try:
            process = subprocess.Popen(command, stdin=subprocess.DEVNULL, stdout=out,
                                       stderr=err, start_new_session=os.name == "posix")
            while process.poll() is None:
                if time.monotonic() - started > timeout:
                    failure = "timeout"
                    break
                if stdout.stat().st_size + stderr.stat().st_size > max_output:
                    failure = "output-limit"
                    break
                time.sleep(0.02)
        except OSError as exception:
            failure, error = "launch-failed", str(exception)
        finally:
            if process is not None:
                kill_process(process)
    # A fast process can overflow and exit between polls.
    sizes = [stdout.stat().st_size, stderr.stat().st_size]
    if sum(sizes) > max_output:
        failure = failure or "output-limit"
    remaining = max_output
    truncated = []
    for path, size in zip((stdout, stderr), sizes):
        keep = min(size, remaining)
        truncated.append(keep < size)
        if keep < size:
            with path.open("r+b") as stream:
                stream.truncate(keep)
        remaining -= keep
    return {
        "command": list(map(str, command)),
        "exit_code": process.returncode if process is not None else None,
        "failure": failure, "error": error,
        "seconds": time.monotonic() - started,
        "stdout_file": str(stdout.relative_to(output_root)),
        "stderr_file": str(stderr.relative_to(output_root)),
        "stdout_truncated": truncated[0], "stderr_truncated": truncated[1],
        "stdout_sha256": fingerprint(stdout)["sha256"],
        "stderr_sha256": fingerprint(stderr)["sha256"],
    }


def process_text(process, output_root):
    return (output_root / process["stdout_file"]).read_text(encoding="utf-8",
                                                          errors="replace")


def checker_verdict(process, output_root):
    if process["failure"]:
        return "inconclusive"
    rows = process_text(process, output_root).splitlines()
    expected = TAGS.get(process["exit_code"])
    if not rows or expected is None or rows[0] != expected:
        process["failure"] = "inconsistent-verdict"
        return "inconclusive"
    return expected


def reference_verdict(process, output_root):
    if process["failure"] or process["exit_code"] != 0:
        return "inconclusive"
    first = process_text(process, output_root).splitlines()
    first = first[0] if first else ""
    for prefix, verdict in (("accepted", "accepted-prefix"),
                            ("rejected", "protocol-rejected"),
                            ("parse error", "invalid-input")):
        if first.startswith(prefix):
            return verdict
    return "inconclusive"


def location(text):
    match = re.search(r"rejected at index ([0-9]+) \(normalized line ([0-9]+), raw line ([0-9]+)\)", text)
    if match:
        return dict(zip(("event_index", "normalized_line", "raw_line"),
                        map(int, match.groups())))
    return None


class SelectedLines:
    """Retain original coordinates, while isolating one protocol's input errors."""
    def __init__(self, capture, protocol, boundaries):
        self.capture = capture
        self.protocol = protocol
        self.boundaries = boundaries
        self.wire_rows_seen = 0

    def __iter__(self):
        prefix = PREFIXES[self.protocol]
        boundary_prefixes = (("Net.Mux.Remote.",) if self.boundaries == "mux" else (
            "Net.ConnectionManager.Remote.ConnectionHandler.HandshakeSuccess",
            "Net.ConnectionManager.Remote.ConnectionCleanup"))
        with self.capture.open(encoding="utf-8") as stream:
            for number, line in enumerate(stream, 1):
                if prefix not in line and not any(p in line for p in boundary_prefixes):
                    yield "\n"
                    continue
                try:
                    start = line.find("{")
                    if start < 0:
                        raise ValueError("protocol text without JSON")
                    record = json.loads(line[start:])
                    if "ns" not in record:
                        nested = record.get("message")
                        if isinstance(nested, str) and "{" in nested:
                            nested = json.loads(nested[nested.find("{"):])
                        if isinstance(nested, dict):
                            record = nested
                    ns = record.get("ns")
                    if not isinstance(ns, str):
                        raise ValueError('protocol text without a parseable "ns" record')
                except (ValueError, AttributeError, TypeError) as error:
                    raise ValueError("raw line " + str(number) + ": " + str(error)) from error
                if ns.startswith(prefix):
                    if ns.startswith(prefix + "Serialised."):
                        # Match the original observation: these are not wire rows.
                        yield line
                        continue
                    self.wire_rows_seen += 1
                    if self.protocol == "txsubmission2":
                        suffix = ns[len(prefix):]
                        kind = suffix.rsplit(".", 1)[-1]
                        data = record.get("data", {})
                        msg = data.get("msg") if isinstance(data, dict) else None
                        if isinstance(msg, dict) and msg.get("kind", "Msg" + kind) == "Msg" + kind:
                            if suffix in ("Send.RequestTxIds", "Receive.RequestTxIds") and "blocking" not in msg:
                                raise MissingEvidence(number, "RequestTxIds requires logged blocking evidence")
                            if suffix in ("Send.ReplyTxIds", "Receive.ReplyTxIds") and not any(
                                    key in msg for key in ("txIdCount", "txIds")):
                                raise MissingEvidence(number, "ReplyTxIds requires logged reply-emptiness evidence")
                    yield line
                elif any(ns.startswith(p) for p in boundary_prefixes):
                    yield line
                else:
                    yield "\n"


def overall_status(statuses):
    # Coverage gaps remain visible even when a higher-priority failure determines exit.
    if any(s in ("inconclusive", "checker-disagreement") for s in statuses):
        return "inconclusive"
    if "invalid-input" in statuses:
        return "invalid-input"
    if "protocol-rejected" in statuses:
        return "protocol-rejected"
    if any(s in ("missing-protocol", "missing-evidence") for s in statuses):
        return "incomplete"
    return "accepted-prefix"


def check_protocol(args, protocol, adapter, capture, checker, reference, root, results):
    started = time.monotonic()
    directory = root / "protocols" / protocol
    directory.mkdir(parents=True)
    normalized = directory / "normalized"
    selected = SelectedLines(capture, protocol, args.boundaries)
    depth = getattr(args, protocol + "_depth")
    summary = {"protocol": protocol, "model": "bounded-prototype-notify" if protocol == "notify" else protocol,
               "depth": depth, "boundary_mode": args.boundaries, "status": None}
    print(protocol + ": normalizing", flush=True)
    try:
        rows = adapter["split"](
            selected, str(normalized), include_notify=protocol == "notify",
            include_control=protocol in ("chainsync", "blockfetch"),
            include_txsubmission2=protocol == "txsubmission2",
            connection_lifecycle=args.boundaries == "lifecycle")
    except (ValueError, KeyError, TypeError, AttributeError, UnicodeError) as error:
        summary.update(status="missing-evidence" if isinstance(error, MissingEvidence) else "invalid-input",
                       normalization_error=str(error), wire_rows_seen=selected.wire_rows_seen)
        return summary
    rows = [row for row in rows if row[7] == protocol] if protocol != "fetch" else rows
    if not rows:
        summary.update(status="missing-protocol", sessions=0, events=0,
                       wire_rows_seen=selected.wire_rows_seen)
        return summary
    counts = collections.Counter()
    comparisons = collections.Counter()
    for number, row in enumerate(rows, 1):
        suffix = "-" + protocol if protocol != "fetch" else ""
        name = row[0] + suffix + "-" + row[2]
        path = normalized / (name + ".txt")
        mapping = path.with_suffix(".src")
        command = [str(checker)] + ([] if protocol == "fetch" else ["--" + protocol])
        command += [str(path), str(depth), "--source-map", str(mapping),
                    "+RTS", "-M" + args.heap, "-RTS"]
        process = run_process(command, directory / name, root, args.timeout,
                              args.max_output_bytes)
        verdict = checker_verdict(process, root)
        result = {
            "protocol": protocol, "session": row[0], "role": row[2],
            "connection": row[1], "events": row[3], "first_at": row[4],
            "last_at": row[5], "end": row[6], "depth": depth,
            "boundary_mode": args.boundaries, "verdict": verdict,
            "normalized_file": str(path.relative_to(root)),
            "source_map": str(mapping.relative_to(root)),
            "normalized_sha256": fingerprint(path)["sha256"],
            "source_map_sha256": fingerprint(mapping)["sha256"],
            "checker": process,
            "position": location(process_text(process, root)),
        }
        if args.boundaries == "lifecycle":
            # Fetch-only output has generation fields immediately after end.
            offset = 7 if protocol == "fetch" else 8
            result["connection_generation"] = row[offset]
            result["handler_thread"] = row[offset + 1]
            result["handshake_raw_line"] = row[offset + 2]
        if reference is not None:
            command = [str(reference)] + ([] if protocol == "fetch" else ["--" + protocol])
            command += [str(path), str(depth), "+RTS", "-M" + args.heap, "-RTS"]
            compared = run_process(command, directory / (name + "-reference"), root,
                                   args.timeout, args.max_output_bytes)
            old_verdict = reference_verdict(compared, root)
            agrees = None if "inconclusive" in (verdict, old_verdict) else verdict == old_verdict
            if agrees and verdict == "protocol-rejected":
                new_index = re.search(r"rejected at index ([0-9]+)", process_text(process, root))
                old_index = re.search(r"rejected at index ([0-9]+)", process_text(compared, root))
                agrees = bool(new_index and old_index and new_index[1] == old_index[1])
            result["comparison"] = {"reference": compared, "verdict": old_verdict, "agrees": agrees}
            comparisons["agree" if agrees else "inconclusive" if agrees is None else "disagree"] += 1
        counts[verdict] += 1
        results.write(json.dumps(result, ensure_ascii=False) + "\n")
        results.flush()
        if number % 25 == 0:
            print(protocol + ": checked " + str(number) + "/" + str(len(rows)) +
                  " sessions", flush=True)
    statuses = list(counts)
    if comparisons["inconclusive"]:
        statuses.append("inconclusive")
    if comparisons["disagree"]:
        statuses.append("checker-disagreement")
    summary.update(status=overall_status(statuses), sessions=len(rows),
                   events=sum(row[3] for row in rows), verdicts=dict(counts),
                   roles=dict(collections.Counter(row[2] for row in rows)),
                   comparisons=dict(comparisons), seconds=time.monotonic() - started)
    return summary


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("capture", type=Path)
    parser.add_argument("--binary", required=True, type=Path)
    parser.add_argument("--out", required=True, type=Path, help="new output directory; never overwritten")
    parser.add_argument("--reference", type=Path, help="optional original Replay/Main executable")
    parser.add_argument("--normalizer", type=Path, default=NORMALIZER)
    parser.add_argument("--protocol", action="append", choices=tuple(DEFAULTS),
                        help="repeat to select protocols; default: all five")
    parser.add_argument("--boundaries", choices=("mux", "lifecycle"), default="mux")
    parser.add_argument("--copy-capture", action="store_true",
                        help="also retain and check an immutable copy of the raw capture")
    for protocol, depth in DEFAULTS.items():
        parser.add_argument("--" + protocol + "-depth", type=natural, default=depth)
    parser.add_argument("--timeout", type=positive_time, default=60.0)
    parser.add_argument("--heap", type=heap_size, default="1G")
    parser.add_argument("--max-output-bytes", type=positive_integer, default=1024 * 1024)
    args = parser.parse_args(argv)
    args.protocol = list(dict.fromkeys(args.protocol or DEFAULTS))
    root = args.out.resolve()
    try:
        root.mkdir(parents=True, exist_ok=False)
    except OSError as error:
        print("invalid-input: cannot create fresh output directory: " + str(error), file=sys.stderr)
        return 2
    artifacts = root / "artifacts"
    artifacts.mkdir()
    (root / "results.jsonl").touch()
    manifest = {
        "schema_version": SCHEMA_VERSION, "started_at": utc_now(), "state": "running",
        "environment": {"platform": platform.platform(), "python": sys.version},
        "protocols": args.protocol, "bounds": {p: getattr(args, p + "_depth") for p in args.protocol},
        "boundary_mode": args.boundaries,
        "limits": {"timeout_seconds": args.timeout, "heap": args.heap,
                   "max_output_bytes": args.max_output_bytes},
        "runner": {"source_path": str(Path(__file__).resolve()), **fingerprint(Path(__file__))},
    }
    summaries = {}
    integrity = []
    fatal = None
    write_json(root / "manifest.json", manifest)
    try:
        capture = args.capture.resolve()
        identity = fingerprint(capture)
        manifest["capture"] = {"source_path": str(capture), **identity,
                               "copied": args.copy_capture}
        if args.copy_capture:
            copied = artifacts / "capture.log"
            if pinned_copy(capture, copied) != identity:
                raise ChangedArtifact("capture changed before snapshot")
            capture = copied
            manifest["capture"]["artifact_path"] = str(copied.relative_to(root))
        integrity.append((capture, identity))
        stage = "runtime"
        checker = artifacts / "checker"
        identity = pinned_copy(args.binary.resolve(), checker)
        manifest["checker"] = {"source_path": str(args.binary.resolve()),
                               "artifact_path": str(checker.relative_to(root)),
                               "version_kind": "sha256", **identity}
        integrity.append((checker, identity))
        manifest["checker"]["help"] = run_process([str(checker), "--help"],
                                                  artifacts / "checker-help", root,
                                                  args.timeout, args.max_output_bytes)
        reference = None
        if args.reference is not None:
            reference = artifacts / "reference"
            identity = pinned_copy(args.reference.resolve(), reference)
            manifest["reference"] = {"source_path": str(args.reference.resolve()),
                                     "artifact_path": str(reference.relative_to(root)), **identity}
            integrity.append((reference, identity))
        stage = "input"
        normalizer = artifacts / "normalize_logs.py"
        identity = pinned_copy(args.normalizer.resolve(), normalizer)
        manifest["normalizer"] = {"source_path": str(args.normalizer.resolve()),
                                  "artifact_path": str(normalizer.relative_to(root)), **identity}
        integrity.append((normalizer, identity))
        runner_copy = artifacts / "check_capture.py"
        if pinned_copy(Path(__file__), runner_copy) != {
                k: manifest["runner"][k] for k in ("sha256", "size_bytes")}:
            raise ChangedArtifact("runner changed before snapshot")
        manifest["runner"]["artifact_path"] = str(runner_copy.relative_to(root))
        integrity.append((runner_copy, fingerprint(runner_copy)))
        adapter = runpy.run_path(str(normalizer))
        write_json(root / "manifest.json", manifest)
        with (root / "results.jsonl").open("w", encoding="utf-8") as results:
            for protocol in args.protocol:
                summaries[protocol] = check_protocol(args, protocol, adapter, capture,
                                                      checker, reference, root, results)
                write_json(root / "protocols" / protocol / "summary.json", summaries[protocol])
                print(protocol + ": " + summaries[protocol]["status"], flush=True)
    except (OSError, ValueError, KeyError, TypeError, AttributeError) as error:
        fatal = {"status": "inconclusive" if isinstance(error, ChangedArtifact) or
                 locals().get("stage") == "runtime" else "invalid-input",
                 "error": str(error)}
    except KeyboardInterrupt:
        fatal = {"status": "inconclusive", "error": "interrupted"}
    # Rehash the actual checked artifacts, including an unsnapshotted raw input.
    integrity_errors = []
    for path, expected in integrity:
        try:
            if fingerprint(path) != expected:
                integrity_errors.append(str(path) + " changed during batch")
        except OSError as error:
            integrity_errors.append(str(error))
    statuses = [s["status"] for s in summaries.values()]
    if fatal:
        statuses.append(fatal["status"])
    if integrity_errors:
        statuses.append("inconclusive")
    status = overall_status(statuses) if statuses else "inconclusive"
    coverage = len(summaries) == len(args.protocol) and all(
        s["status"] in ("accepted-prefix", "protocol-rejected") for s in summaries.values())
    summary = {"schema_version": SCHEMA_VERSION, "status": status,
               "exit_code": EXIT_CODES[status], "coverage_complete": coverage and not fatal and not integrity_errors,
               "protocols": summaries, "fatal_error": fatal,
               "integrity_errors": integrity_errors, "finished_at": utc_now()}
    write_json(root / "summary.json", summary)
    manifest.update(state="finished", finished_at=summary["finished_at"],
                    summary_file="summary.json", results_file="results.jsonl")
    write_json(root / "manifest.json", manifest)
    print(status + ": " + str(root / "summary.json"))
    return summary["exit_code"]


if __name__ == "__main__":
    sys.exit(main())
