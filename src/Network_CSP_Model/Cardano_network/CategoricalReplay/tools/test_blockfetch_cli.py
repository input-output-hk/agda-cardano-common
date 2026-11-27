#!/usr/bin/env python3
"""Compiled BlockFetch control checks against the original CSP replay checker."""
import argparse
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path


class BlockFetchCliTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory(prefix="categorical-bf-test-")
        self.root = Path(self.temporary.name)
        self.addCleanup(self.temporary.cleanup)

    def invoke(self, text, depth=None, source=None):
        path = self.root / "session.txt"
        path.write_text(text)
        command = [str(self.binary), "--blockfetch", str(path)]
        if depth is not None:
            command.append(str(depth))
        if source is not None:
            mapping = self.root / "session.src"
            mapping.write_text(source)
            command += ["--source-map", str(mapping)]
        return subprocess.run(command, capture_output=True, text=True, timeout=30)

    def test_differential_control_cases(self):
        cases = [
            ("batch", "role client\nSend RequestRange\nRecv StartBatch\nRecv Block\nRecv BatchDone\nSend ClientDone\n", 2, 0),
            ("server-batch", "role server\nRecv RequestRange\nSend StartBatch\nSend Block\nSend BatchDone\nRecv ClientDone\n", 0, 0),
            ("no-blocks", "role client\nSend RequestRange\nRecv NoBlocks\nSend ClientDone\n", 1, 0),
            ("server-none", "role server\nRecv RequestRange\nSend NoBlocks\nRecv ClientDone\n", 0, 0),
            ("pipeline", "role client\nSend RequestRange\nSend RequestRange\nRecv StartBatch\nRecv BatchDone\nRecv NoBlocks\nSend ClientDone\n", 2, 0),
            ("request-during-stream", "role client\nSend RequestRange\nRecv StartBatch\nSend RequestRange\nRecv Block\nRecv BatchDone\nRecv NoBlocks\n", 2, 0),
            ("depth", "role client\nSend RequestRange\nSend RequestRange\n", 1, 1),
            ("zero", "role client\nSend RequestRange\n", 0, 1),
            ("zero-done", "role client\nSend ClientDone\n", 0, 0),
            ("empty-client", "role client\n", 0, 0),
            ("empty-server", "role server\n", 0, 0),
            ("batch-prefix", "role client\nSend RequestRange\nRecv StartBatch\n", 1, 0),
            ("empty-batch", "role client\nSend RequestRange\nRecv StartBatch\nRecv BatchDone\n", 1, 0),
            ("many-blocks", "role client\nSend RequestRange\nRecv StartBatch\n" + "Recv Block\n" * 8 + "Recv BatchDone\n", 1, 0),
            ("block-before-start", "role client\nSend RequestRange\nRecv Block\n", 1, 1),
            ("end-before-start", "role client\nSend RequestRange\nRecv BatchDone\n", 1, 1),
            ("unsolicited-start", "role client\nRecv StartBatch\n", 2, 1),
            ("unsolicited-block", "role client\nRecv Block\n", 2, 1),
            ("duplicate-start", "role client\nSend RequestRange\nRecv StartBatch\nRecv StartBatch\n", 2, 1),
            ("none-in-batch", "role client\nSend RequestRange\nRecv StartBatch\nRecv NoBlocks\n", 2, 1),
            ("done-pending", "role client\nSend RequestRange\nSend ClientDone\n", 2, 1),
            ("server-pipeline", "role server\nRecv RequestRange\nRecv RequestRange\n", 100, 1),
            ("server-done-busy", "role server\nRecv RequestRange\nRecv ClientDone\n", 0, 1),
            ("wrong-agency", "role client\nSend StartBatch\n", 2, 1),
            ("closed-client", "role client\nSend ClientDone\nSend RequestRange\n", 2, 1),
            ("closed-server", "role server\nRecv ClientDone\nRecv RequestRange\n", 0, 1),
            ("namespaces", "role client\nBlockFetch.Remote.Send.RequestRange\nBlockFetch.Remote.Receive.NoBlocks\n", 2, 0),
            ("extra-payload", "role client\nSend RequestRange deadbeef\n", 2, 2),
            ("cs-kind", "role client\nSend RequestNext\n", 2, 2),
            ("fetch-kind", "role client\nSend BlockRequest a 1\n", 2, 2),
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
                    [str(self.reference), "--blockfetch", str(self.root / "session.txt"), str(depth)],
                    capture_output=True, text=True, timeout=30)
                self.assertEqual(reference.returncode, 0, reference.stderr)
                self.assertTrue(reference.stdout.startswith(old[expected]), reference.stdout)

    def test_visible_coordinates(self):
        checked = self.invoke(
            "role client\nSend RequestRange\nRecv StartBatch\nRecv NoBlocks\n",
            2, "10 t1\n20 t2\n30 t3\n")
        self.assertEqual(checked.returncode, 1, checked.stdout)
        self.assertIn("index 3 (normalized line 4, raw line 30)", checked.stdout)
        self.assertIn("outstanding 1, streaming", checked.stdout)
        checked = self.invoke("role server\nRecv RequestRange\nRecv RequestRange\n",
                              0, "100 t1\n200 t2\n")
        self.assertEqual(checked.returncode, 1, checked.stdout)
        self.assertIn("index 2 (normalized line 3, raw line 200)", checked.stdout)

    def test_source_map_errors(self):
        for mapping in ("", "0 t\n", "bad\n", "10 t\n20 t\n"):
            checked = self.invoke("role client\nSend ClientDone\n", source=mapping)
            self.assertEqual(checked.returncode, 2, checked.stdout)
        checked = self.invoke("role client\nSend RequestRange\nRecv NoBlocks\n",
                              source="10 t1\n10 t2\n")
        self.assertEqual(checked.returncode, 2, checked.stdout)

    def test_default_bound_and_override(self):
        text = "role client\n" + "Send RequestRange\n" * 101
        self.assertEqual(self.invoke(text).returncode, 1)
        self.assertEqual(self.invoke(text, 101).returncode, 0)
        self.assertEqual(self.invoke("role server\nRecv RequestRange\nSend NoBlocks\n", 0).returncode, 0)

    def test_raw_runner(self):
        capture = self.root / "node.jsonl"

        def row(kind, protocol="BlockFetch"):
            return json.dumps({"at": "2026-11-19T00:00:00Z",
                               "ns": protocol + ".Remote." + kind,
                               "data": {"peer": {"connectionId": "10.0.0.1:3001 10.0.0.2:3001"},
                                        "msg": {}}})

        command = [sys.executable, "-I", "-B", str(Path(__file__).with_name("check_log.py")),
                   str(capture), "--protocol", "blockfetch", "--binary", str(self.binary)]
        capture.write_text("\n".join([
            row("Send.RequestNext", "ChainSync"),
            row("Send.RequestRange"), row("Receive.StartBatch"), row("Receive.Block"),
            row("Receive.BatchDone"), row("Send.ClientDone"),
            row("Receive.RequestRange"), row("Send.NoBlocks"), row("Receive.ClientDone")]) + "\n")
        checked = subprocess.run(command, capture_output=True, text=True, timeout=30)
        self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)
        self.assertIn("checked 2 BlockFetch session(s)", checked.stdout)
        self.assertNotIn("-chainsync-", checked.stdout)
        capture.write_text(row("Receive.Block") + "\n")
        checked = subprocess.run(command, capture_output=True, text=True, timeout=30)
        self.assertEqual(checked.returncode, 1, checked.stdout + checked.stderr)
        self.assertIn("raw line 1", checked.stdout)
        capture.write_text(row("Send.RequestNext", "ChainSync") + "\n")
        checked = subprocess.run(command, capture_output=True, text=True, timeout=30)
        self.assertEqual(checked.returncode, 2, checked.stdout + checked.stderr)
        self.assertIn("no BlockFetch sessions", checked.stderr)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", required=True, type=Path)
    parser.add_argument("--reference", required=True, type=Path)
    args = parser.parse_args()
    BlockFetchCliTests.binary = args.binary.resolve()
    BlockFetchCliTests.reference = args.reference.resolve()
    unittest.main(argv=[sys.argv[0]], verbosity=2)
