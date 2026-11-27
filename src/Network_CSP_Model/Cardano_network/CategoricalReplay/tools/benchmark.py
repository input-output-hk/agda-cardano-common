#!/usr/bin/env python3
"""Measure synthetic Fetch CLI workloads; these are not deployment captures."""
import argparse
import hashlib
import json
import os
import platform
import signal
import subprocess
import tempfile
import time
from pathlib import Path


def positive(text):
    value = int(text)
    if value <= 0:
        raise argparse.ArgumentTypeError("expected a positive integer")
    return value


def measure(command, expected, metrics, timeout):
    timed = ["/usr/bin/time", "-q", "-f", "%M", "-o", str(metrics)] + command
    started = time.perf_counter()
    process = subprocess.Popen(timed, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                               text=True, start_new_session=True)
    try:
        stdout, stderr = process.communicate(timeout=timeout)
    except subprocess.TimeoutExpired:
        os.killpg(process.pid, signal.SIGKILL)
        process.communicate()
        return {"outcome": "inconclusive", "reason": "timeout",
                "elapsed_seconds": round(time.perf_counter() - started, 6)}
    elapsed = time.perf_counter() - started
    first = stdout.splitlines()
    correct = (process.returncode == expected and first and
               first[0] == {0: "accepted-prefix", 1: "protocol-rejected"}[expected])
    result = {"outcome": "expected" if correct else "inconclusive",
              "elapsed_seconds": round(elapsed, 6), "exit_code": process.returncode,
              "tag": first[0] if first else None, "stdout": stdout, "stderr": stderr}
    try:
        result["max_rss_kib"] = int(metrics.read_text().strip())
    except (OSError, ValueError):
        result["outcome"] = "inconclusive"
        result["reason"] = "missing GNU time RSS measurement"
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", required=True, type=Path)
    parser.add_argument("--cycles", nargs="+", type=positive, default=[100, 500, 1000])
    parser.add_argument("--repeat", type=positive, default=1)
    parser.add_argument("--timeout", type=positive, default=60)
    args = parser.parse_args()
    binary = args.binary.resolve()
    if not binary.is_file() or not Path("/usr/bin/time").is_file():
        parser.error("an existing checker binary and /usr/bin/time are required")
    report = {"synthetic": True, "binary": str(binary),
              "binary_sha256": hashlib.sha256(binary.read_bytes()).hexdigest(),
              "platform": platform.platform(), "heap_cap": "1G", "runs": []}
    with tempfile.TemporaryDirectory(prefix="categorical-profile-") as temporary:
        root = Path(temporary)
        for cycles in args.cycles:
            body = "".join("Send BlockRequest " + format(i + 1, "064x") + " " + str(i) +
                           "\nRecv Block " + format(i + 1, "064x") + " 1\n"
                           for i in range(cycles))
            for label, ending, code in (("accepted", "Send Done\n", 0),
                                        ("late-rejection", "Recv Block 0 1\n", 1)):
                text = "role client\n" + body + ending
                session = root / "session.txt"
                session.write_text(text)
                for repeat in range(args.repeat):
                    result = measure([str(binary), "--fetch", str(session), "150", "+RTS", "-M1G", "-RTS"],
                                     code, root / "metrics", args.timeout)
                    result.update({"workload": label, "cycles": cycles,
                                   "events": 2 * cycles + 1, "repeat": repeat,
                                   "input_sha256": hashlib.sha256(text.encode()).hexdigest()})
                    report["runs"].append(result)
    print(json.dumps(report, indent=2))
    return 0 if all(run["outcome"] == "expected" for run in report["runs"]) else 3


if __name__ == "__main__":
    raise SystemExit(main())
