#!/usr/bin/env python3
"""TxSubmission2 generic-verifier comparisons and strict enriched-log checks."""
import argparse
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path


class TxSubmission2CliTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory(prefix="categorical-ts-test-")
        self.root = Path(self.temporary.name)
        self.addCleanup(self.temporary.cleanup)

    def invoke(self, text, depth=None, source=None):
        path = self.root / "session.txt"
        path.write_text(text)
        command = [str(self.binary), "--txsubmission2", str(path)]
        if depth is not None:
            command.append(str(depth))
        if source is not None:
            mapping = self.root / "session.src"
            mapping.write_text(source)
            command += ["--source-map", str(mapping)]
        return subprocess.run(command, capture_output=True, text=True, timeout=30)

    def test_differential_control_cases(self):
        cases = [
            ("requester", "role server\nRecv Init\nSend RequestTxIds NonBlocking\nSend RequestTxs\nRecv ReplyTxIds Empty\nRecv ReplyTxs\nSend RequestTxIds Blocking\nRecv Done\n", 2, 0),
            ("submitter", "role client\nSend Init\nRecv RequestTxIds Blocking\nSend ReplyTxIds NonEmpty\nRecv RequestTxs\nSend ReplyTxs\nRecv RequestTxIds Blocking\nSend Done\n", 0, 0),
            ("nonempty-async", "role server\nRecv Init\nSend RequestTxIds NonBlocking\nRecv ReplyTxIds NonEmpty\n", 1, 0),
            ("empty-async-submitter", "role client\nSend Init\nRecv RequestTxIds NonBlocking\nSend ReplyTxIds Empty\n", 0, 0),
            ("blocking-nonempty", "role server\nRecv Init\nSend RequestTxIds Blocking\nRecv ReplyTxIds NonEmpty\n", 0, 0),
            ("mixed-depth", "role server\nRecv Init\nSend RequestTxIds NonBlocking\nSend RequestTxs\n", 1, 1),
            ("depth-zero-async", "role server\nRecv Init\nSend RequestTxs\n", 0, 1),
            ("depth-zero-ids", "role server\nRecv Init\nSend RequestTxIds NonBlocking\n", 0, 1),
            ("depth-zero-blocking", "role server\nRecv Init\nSend RequestTxIds Blocking\nRecv Done\n", 0, 0),
            ("empty-requester", "role server\n", 0, 0),
            ("empty-submitter", "role client\n", 0, 0),
            ("init-prefix", "role client\nSend Init\n", 0, 0),
            ("blocking-prefix", "role server\nRecv Init\nSend RequestTxIds Blocking\n", 0, 0),
            ("async-prefix", "role server\nRecv Init\nSend RequestTxs\n", 1, 0),
            ("missing-init", "role server\nSend RequestTxIds Blocking\n", 2, 1),
            ("repeated-init", "role server\nRecv Init\nRecv Init\n", 2, 1),
            ("wrong-init-agency", "role server\nSend Init\n", 2, 1),
            ("fifo-ids-first", "role server\nRecv Init\nSend RequestTxIds NonBlocking\nSend RequestTxs\nRecv ReplyTxs\n", 2, 1),
            ("fifo-txs-first", "role server\nRecv Init\nSend RequestTxs\nSend RequestTxIds NonBlocking\nRecv ReplyTxIds Empty\n", 2, 1),
            ("blocking-not-drained", "role server\nRecv Init\nSend RequestTxs\nSend RequestTxIds Blocking\n", 2, 1),
            ("blocking-exclusive", "role server\nRecv Init\nSend RequestTxIds Blocking\nSend RequestTxs\n", 2, 1),
            ("blocking-empty", "role server\nRecv Init\nSend RequestTxIds Blocking\nRecv ReplyTxIds Empty\n", 2, 1),
            ("blocking-wrong-family", "role server\nRecv Init\nSend RequestTxIds Blocking\nRecv ReplyTxs\n", 2, 1),
            ("async-done", "role server\nRecv Init\nSend RequestTxIds NonBlocking\nRecv Done\n", 2, 1),
            ("done-idle", "role client\nSend Init\nSend Done\n", 2, 1),
            ("done-wrong-agency", "role server\nRecv Init\nSend RequestTxIds Blocking\nSend Done\n", 2, 1),
            ("submitter-sequential", "role client\nSend Init\nRecv RequestTxIds NonBlocking\nRecv RequestTxs\n", 100, 1),
            ("unsolicited", "role server\nRecv Init\nRecv ReplyTxs\n", 2, 1),
            ("closed", "role server\nRecv Init\nSend RequestTxIds Blocking\nRecv Done\nSend RequestTxs\n", 2, 1),
            ("namespaces", "role client\nTxSubmission.Remote.Send.MsgInit\nTxSubmission.Remote.Receive.RequestTxIds Blocking\nTxSubmission.Remote.Send.Done\n", 0, 0),
            ("missing-blocking", "role server\nRecv Init\nSend RequestTxIds\n", 2, 2),
            ("missing-emptiness", "role server\nRecv Init\nRecv ReplyTxIds\n", 2, 2),
            ("wrong-boolean-token", "role server\nSend RequestTxIds true\n", 2, 2),
            ("extra-payload", "role server\nSend RequestTxs deadbeef\n", 2, 2),
            ("wrong-namespace", "role client\nTxSubmission2.Remote.Send.MsgInit\n", 2, 2),
            ("foreign-kind", "role client\nSend RequestRange\n", 2, 2),
            ("bad-header", "role requester\n", 2, 2),
        ]
        tags = {0: "accepted-prefix", 1: "protocol-rejected", 2: "invalid-input"}
        old = {0: "accepted", 1: "rejected", 2: "parse error"}
        for name, text, depth, expected in cases:
            with self.subTest(name=name):
                checked = self.invoke(text, depth)
                self.assertEqual(checked.returncode, expected, checked.stdout + checked.stderr)
                self.assertEqual(checked.stdout.splitlines()[0], tags[expected])
                reference = subprocess.run(
                    [str(self.reference), "--txsubmission2", str(self.root / "session.txt"), str(depth)],
                    capture_output=True, text=True, timeout=30)
                self.assertEqual(reference.returncode, 0, reference.stderr)
                self.assertTrue(reference.stdout.startswith(old[expected]), reference.stdout)

    def test_visible_coordinates_and_fifo_state(self):
        checked = self.invoke(
            "role server\nRecv Init\nSend RequestTxIds NonBlocking\nSend RequestTxs\nRecv ReplyTxs\n",
            2, "10 t1\n20 t2\n30 t3\n40 t4\n")
        self.assertEqual(checked.returncode, 1, checked.stdout)
        self.assertIn("index 4 (normalized line 5, raw line 40)", checked.stdout)
        self.assertIn("pending [ids, txs]", checked.stdout)

    def test_source_map_errors(self):
        for mapping in ("", "0 t\n", "bad\n", "10 t\n20 t\n"):
            checked = self.invoke("role client\nSend Init\n", source=mapping)
            self.assertEqual(checked.returncode, 2, checked.stdout)
        checked = self.invoke("role client\nSend Init\nRecv RequestTxs\n",
                              source="10 t1\n10 t2\n")
        self.assertEqual(checked.returncode, 2, checked.stdout)

    def test_default_bound_override_and_submitter(self):
        text = "role server\nRecv Init\n" + "Send RequestTxs\n" * 5
        self.assertEqual(self.invoke(text).returncode, 1)
        self.assertEqual(self.invoke(text, 5).returncode, 0)
        self.assertEqual(self.invoke("role server\nRecv Init\n" + "Send RequestTxs\n" * 4).returncode, 0)
        self.assertEqual(self.invoke("role client\nSend Init\nRecv RequestTxs\nSend ReplyTxs\n", 0).returncode, 0)

    @staticmethod
    def row(kind, msg=None, protocol="TxSubmission"):
        return json.dumps({"at": "2026-11-19T00:00:00Z",
                           "ns": protocol + ".Remote." + kind,
                           "data": {"peer": {"connectionId": "10.0.0.1:3001 10.0.0.2:3001"},
                                    "msg": {} if msg is None else msg}})

    def raw(self, rows, *options):
        capture = self.root / "node.jsonl"
        capture.write_text("\n".join(rows) + "\n")
        return subprocess.run(
            [sys.executable, "-I", "-B", str(Path(__file__).with_name("check_log.py")),
             str(capture), "--protocol", "txsubmission2", "--binary", str(self.binary)] + list(options),
            capture_output=True, text=True, timeout=30)

    def test_raw_runner_both_roles_and_filtering(self):
        checked = self.raw([
            self.row("Send.RequestNext", protocol="ChainSync"),
            self.row("Receive.MsgInit"),
            self.row("Send.RequestTxIds", {"blocking": True}),
            self.row("Receive.Done"),
            self.row("Send.MsgInit"),
            self.row("Receive.RequestTxIds", {"blocking": False}),
            self.row("Send.ReplyTxIds", {"txIds": []}),
            self.row("Receive.RequestTxIds", {"blocking": True}),
            self.row("Send.ReplyTxIds", {"txIdCount": 1, "txIds": ["a"]}),
            self.row("Receive.RequestTxIds", {"blocking": True}),
            self.row("Send.Done")])
        self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)
        self.assertIn("checked 2 TxSubmission2 session(s)", checked.stdout)
        self.assertNotIn("-chainsync-", checked.stdout)
        checked = self.raw([self.row("Receive.MsgInit"),
                            self.row("Send.RequestTxIds", {"blocking": True}),
                            self.row("Receive.ReplyTxIds", {"txIdCount": 0})])
        self.assertEqual(checked.returncode, 1, checked.stdout + checked.stderr)
        self.assertIn("raw line 3", checked.stdout)
        checked = self.raw([self.row("Send.RequestNext", protocol="ChainSync")])
        self.assertEqual(checked.returncode, 2)
        self.assertIn("no TxSubmission2 sessions", checked.stderr)

    def test_raw_evidence_is_required_and_validated(self):
        for kind, msg in (
                ("Send.RequestTxIds", {}), ("Send.RequestTxIds", {"blocking": "Blocking"}),
                ("Send.RequestTxIds", {"blocking": 0}),
                ("Receive.ReplyTxIds", {}), ("Receive.ReplyTxIds", {"txIdCount": -1}),
                ("Receive.ReplyTxIds", {"txIdCount": True}),
                ("Receive.ReplyTxIds", {"txIds": "a"}),
                ("Receive.ReplyTxIds", {"txIdCount": 0, "txIds": ["a"]}),
                ("Receive.MsgInit", {"kind": "MsgDone"})):
            with self.subTest(kind=kind, msg=msg):
                checked = self.raw([self.row("Receive.MsgInit"), self.row(kind, msg)])
                self.assertEqual(checked.returncode, 2, checked.stdout + checked.stderr)
                self.assertIn("invalid-input:", checked.stderr)
                self.assertIn("line 2", checked.stderr)
                self.assertNotIn("accepted-prefix", checked.stdout)
        # Unselected TxSubmission2 evidence must not break the existing Fetch mode.
        capture = self.root / "node.jsonl"
        capture.write_text(self.row("Send.RequestTxIds") + "\n")
        checked = subprocess.run(
            [sys.executable, "-I", "-B", str(Path(__file__).with_name("check_log.py")),
             str(capture), "--protocol", "fetch", "--binary", str(self.binary)],
            capture_output=True, text=True, timeout=30)
        self.assertEqual(checked.returncode, 2)
        self.assertIn("no Fetch sessions", checked.stderr)

    def test_raw_default_bound_and_override(self):
        rows = [self.row("Receive.MsgInit")] + [self.row("Send.RequestTxs")] * 5
        checked = self.raw(rows)
        self.assertEqual(checked.returncode, 1, checked.stdout + checked.stderr)
        checked = self.raw(rows, "--depth", "5")
        self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)
        checked = self.raw([self.row("Receive.MsgInit"),
                            self.row("Send.RequestTxIds", {"blocking": True}),
                            self.row("Receive.Done")], "--depth", "0")
        self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", required=True, type=Path)
    parser.add_argument("--reference", required=True, type=Path)
    args = parser.parse_args()
    TxSubmission2CliTests.binary = args.binary.resolve()
    TxSubmission2CliTests.reference = args.reference.resolve()
    unittest.main(argv=[sys.argv[0]], verbosity=2)
