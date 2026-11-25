#!/usr/bin/env python3
"""Compiled ChainSync regressions and differential control-language checks."""
import argparse
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path


class ChainSyncCliTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory(prefix="categorical-cs-test-")
        self.root = Path(self.temporary.name)
        self.addCleanup(self.temporary.cleanup)

    def invoke(self, text, depth=None, source=None):
        path = self.root / "session.txt"
        path.write_text(text)
        command = [str(self.binary), "--chainsync", str(path)]
        if depth is not None:
            command.append(str(depth))
        if source is not None:
            mapping = self.root / "session.src"
            mapping.write_text(source)
            command += ["--source-map", str(mapping)]
        return subprocess.run(command, capture_output=True, text=True, timeout=30)

    def test_differential_control_cases(self):
        cases = [
            ("client", "role client\nSend RequestNext\nRecv RollForward\nSend Done\n", 2, 0),
            ("server", "role server\nRecv RequestNext\nSend AwaitReply\nSend RollBackward\nRecv Done\n", 0, 0),
            ("pipeline", "role client\nSend RequestNext\nSend RequestNext\nRecv RollForward\nRecv RollBackward\n", 2, 0),
            ("depth", "role client\nSend RequestNext\nSend RequestNext\n", 1, 1),
            ("zero", "role client\nSend RequestNext\n", 0, 1),
            ("empty", "role client\n", 0, 0),
            ("prefix", "role client\nSend RequestNext\nRecv AwaitReply\n", 1, 0),
            ("duplicate-await", "role client\nSend RequestNext\nRecv AwaitReply\nRecv AwaitReply\n", 2, 1),
            ("no-request", "role client\nRecv RollForward\n", 2, 1),
            ("done-pending", "role client\nSend RequestNext\nSend Done\n", 2, 1),
            ("intersect", "role client\nSend FindIntersect\nRecv IntersectFound\nSend Done\n", 0, 0),
            ("not-found", "role client\nSend FindIntersect\nRecv IntersectNotFound\n", 2, 0),
            ("server-intersect", "role server\nRecv FindIntersect\nSend IntersectNotFound\n", 0, 0),
            ("intersect-pending", "role client\nSend RequestNext\nSend FindIntersect\n", 2, 1),
            ("intersect-busy", "role client\nSend FindIntersect\nSend RequestNext\n", 2, 1),
            ("wrong-agency", "role client\nSend RollForward\n", 2, 1),
            ("server-pipeline", "role server\nRecv RequestNext\nRecv RequestNext\n", 100, 1),
            ("closed", "role client\nSend Done\nSend RequestNext\n", 2, 1),
            ("namespaces", "role client\nChainSync.Remote.Send.RequestNext\nChainSync.Remote.Receive.RollForward\n", 2, 0),
            ("extra-payload", "role client\nRecv RollForward deadbeef\n", 2, 2),
            ("fetch-kind", "role client\nSend BlockRequest a 10\n", 2, 2),
            ("bad-header", "role peer\n", 2, 2),
        ]
        tags = {0: "accepted-prefix", 1: "protocol-rejected", 2: "invalid-input"}
        old = {0: "accepted", 1: "rejected", 2: "parse error"}
        for name, text, depth, expected in cases:
            with self.subTest(name=name):
                checked = self.invoke(text, depth)
                self.assertEqual(checked.returncode, expected, checked.stdout + checked.stderr)
                self.assertEqual(checked.stdout.splitlines()[0], tags[expected])
                reference = subprocess.run(
                    [str(self.reference), "--chainsync", str(self.root / "session.txt"), str(depth)],
                    capture_output=True, text=True, timeout=30)
                self.assertEqual(reference.returncode, 0, reference.stderr)
                self.assertTrue(reference.stdout.startswith(old[expected]), reference.stdout)

    def test_visible_coordinates(self):
        checked = self.invoke(
            "role client\nSend RequestNext\nRecv AwaitReply\nRecv AwaitReply\n",
            2, "10 t1\n20 t2\n30 t3\n")
        self.assertEqual(checked.returncode, 1, checked.stdout)
        self.assertIn("index 3 (normalized line 4, raw line 30)", checked.stdout)

    def test_source_map_errors(self):
        for mapping in ("", "0 t\n", "bad\n", "10 t\n20 t\n"):
            checked = self.invoke("role client\nSend Done\n", source=mapping)
            self.assertEqual(checked.returncode, 2, checked.stdout)

    def test_default_bound_and_help(self):
        self.assertEqual(self.invoke("role client\nSend RequestNext\n").returncode, 0)
        for arguments in (["--help"], ["-h"]):
            checked = subprocess.run([str(self.binary)] + arguments,
                                     capture_output=True, text=True, timeout=30)
            self.assertEqual(checked.returncode, 0)
            self.assertIn("default 300", checked.stdout)
        for arguments in ([], ["--unknown"], ["file", "-1"], ["file", "--source-map"]):
            checked = subprocess.run([str(self.binary)] + arguments,
                                     capture_output=True, text=True, timeout=30)
            self.assertEqual(checked.returncode, 2)

    def test_raw_runner(self):
        capture = self.root / "node.jsonl"
        def row(kind):
            return json.dumps({"at": "2026-11-18T00:00:00Z",
                               "ns": "ChainSync.Remote." + kind,
                               "data": {"peer": {"connectionId": "10.0.0.1:3001 10.0.0.2:3001"},
                                        "msg": {}}})
        capture.write_text("\n".join(map(row, ["Send.RequestNext", "Receive.RollForward", "Send.Done"])) + "\n")
        command = [sys.executable, "-I", "-B", str(Path(__file__).with_name("check_log.py")),
                   str(capture), "--protocol", "chainsync", "--binary", str(self.binary)]
        checked = subprocess.run(command, capture_output=True, text=True, timeout=30)
        self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)
        self.assertIn("checked 1 ChainSync session(s)", checked.stdout)
        capture.write_text(row("Receive.RollForward") + "\n")
        checked = subprocess.run(command, capture_output=True, text=True, timeout=30)
        self.assertEqual(checked.returncode, 1, checked.stdout + checked.stderr)
        self.assertIn("raw line 1", checked.stdout)
        capture.write_text("unrelated\n")
        checked = subprocess.run(command, capture_output=True, text=True, timeout=30)
        self.assertEqual(checked.returncode, 2)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", required=True, type=Path)
    parser.add_argument("--reference", required=True, type=Path)
    args = parser.parse_args()
    ChainSyncCliTests.binary = args.binary.resolve()
    ChainSyncCliTests.reference = args.reference.resolve()
    unittest.main(argv=[sys.argv[0]], verbosity=2)
