#!/usr/bin/env python3
"""Bounded prototype Notify regressions against the original Main --notify."""
import argparse
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path


class NotifyCliTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory(prefix="categorical-notify-test-")
        self.root = Path(self.temporary.name)
        self.addCleanup(self.temporary.cleanup)

    def invoke(self, text, depth=None, source=None):
        path = self.root / "session.txt"
        path.write_text(text)
        command = [str(self.binary), "--notify", str(path)]
        if depth is not None:
            command.append(str(depth))
        if source is not None:
            mapping = self.root / "session.src"
            mapping.write_text(source)
            command += ["--source-map", str(mapping)]
        return subprocess.run(command, capture_output=True, text=True, timeout=30)

    def test_differential_cases(self):
        cases = [
            ("client", "role client\nSend RequestNext\nRecv BlockAnnouncement a 10 30\nSend Quit\nRecv Done\n", 1, 0),
            ("server", "role server\nRecv RequestNext\nSend BlockOffer a 10 30\nRecv Quit\nSend Done\n", 1, 0),
            ("pipeline", "role client\nSend RequestNext\nSend RequestNext\nRecv Votes a:1,a:1\nRecv BlockTxsOffer b 20\n", 2, 0),
            ("depth", "role client\nSend RequestNext\nSend RequestNext\n", 1, 1),
            ("server-depth", "role server\nRecv RequestNext\nRecv RequestNext\n", 1, 1),
            ("zero-request", "role client\nSend RequestNext\n", 0, 1),
            ("zero-shutdown", "role client\nSend Quit\nRecv Done\n", 0, 0),
            ("empty", "role server\n", 0, 0),
            ("pending-prefix", "role client\nSend RequestNext\n", 1, 0),
            ("quitting-prefix", "role client\nSend RequestNext\nSend Quit\n", 1, 0),
            ("client-drain", "role client\nSend RequestNext\nSend Quit\nRecv Votes -\nRecv Done\n", 1, 0),
            ("server-drain", "role server\nRecv RequestNext\nRecv Quit\nSend Canceled\nSend Done\n", 1, 0),
            ("server-normal-after-quit", "role server\nRecv RequestNext\nRecv Quit\nSend Votes -\n", 1, 1),
            ("done-not-drained", "role client\nSend RequestNext\nSend Quit\nRecv Done\n", 1, 1),
            ("done-no-quit", "role client\nRecv Done\n", 1, 1),
            ("unsolicited", "role client\nRecv BlockAnnouncement -\n", 1, 1),
            ("normal-canceled", "role client\nSend RequestNext\nRecv Canceled\n", 1, 0),
            ("no-credit-canceled", "role client\nRecv Canceled\n", 1, 1),
            ("after-quit", "role client\nSend Quit\nSend RequestNext\n", 2, 1),
            ("duplicate-quit", "role client\nSend Quit\nSend Quit\n", 1, 1),
            ("after-done", "role server\nRecv Quit\nSend Done\nRecv RequestNext\n", 1, 1),
            ("wrong-direction", "role client\nRecv RequestNext\n", 1, 1),
            ("missing-metadata", "role client\nSend RequestNext\nRecv BlockAnnouncement -\n", 1, 0),
            ("namespaces", "role client\nLeiosNotify.Remote.Send.NotificationRequestNext\nLeiosNotify.Remote.Receive.Votes -\n", 1, 0),
            ("offer", "role client\nSend RequestNext\nRecv BlockOffer a 1 2\n", 1, 0),
            ("txs-offer", "role client\nSend RequestNext\nRecv BlockTxsOffer a 1\n", 1, 0),
            ("missing-size", "role client\nRecv BlockOffer a 1\n", 1, 2),
            ("bad-votes", "role client\nRecv Votes a:x\n", 1, 2),
            ("bad-hash", "role client\nRecv BlockTxsOffer zz 1\n", 1, 2),
            ("extra-payload", "role client\nSend RequestNext extra\n", 1, 2),
            ("foreign-kind", "role client\nSend BlockRequest a 1\n", 1, 2),
            ("bad-header", "role peer\n", 1, 2),
        ]
        tags = {0: "accepted-prefix", 1: "protocol-rejected", 2: "invalid-input"}
        old = {0: "accepted", 1: "rejected", 2: "parse error"}
        for name, text, depth, expected in cases:
            with self.subTest(name=name):
                checked = self.invoke(text, depth)
                self.assertEqual(checked.returncode, expected, checked.stdout + checked.stderr)
                self.assertEqual(checked.stdout.splitlines()[0], tags[expected])
                reference = subprocess.run(
                    [str(self.reference), "--notify", str(self.root / "session.txt"), str(depth)],
                    capture_output=True, text=True, timeout=30)
                self.assertEqual(reference.returncode, 0, reference.stderr)
                self.assertTrue(reference.stdout.startswith(old[expected]), reference.stdout)

    def test_visible_coordinates(self):
        checked = self.invoke("role client\nSend RequestNext\nSend Quit\nRecv Done\n",
                              1, "10 t1\n20 t2\n30 t3\n")
        self.assertEqual(checked.returncode, 1, checked.stdout)
        self.assertIn("index 3 (normalized line 4, raw line 30)", checked.stdout)
        self.assertIn("quitting, outstanding 1", checked.stdout)

    def test_source_map_errors(self):
        for mapping in ("", "0 t\n", "bad\n", "10 t\n20 t\n"):
            checked = self.invoke("role client\nSend Quit\n", source=mapping)
            self.assertEqual(checked.returncode, 2, checked.stdout)
        checked = self.invoke("role client\nSend Quit\nRecv Done\n",
                              source="10 t1\n10 t2\n")
        self.assertEqual(checked.returncode, 2, checked.stdout)

    def test_default_bound_and_override(self):
        text = "role client\nSend RequestNext\nSend RequestNext\n"
        self.assertEqual(self.invoke(text).returncode, 1)
        self.assertEqual(self.invoke(text, 2).returncode, 0)
        self.assertEqual(self.invoke("role server\nRecv RequestNext\nRecv RequestNext\n", 2).returncode, 0)

    @staticmethod
    def row(kind, msg=None, protocol="LeiosNotify"):
        return json.dumps({"at": "2026-11-19T00:00:00Z",
                           "ns": protocol + ".Remote." + kind,
                           "data": {"peer": {"connectionId": "10.0.0.1:3001 10.0.0.2:3001"},
                                    "msg": {} if msg is None else msg}})

    def raw(self, rows, *options):
        capture = self.root / "node.jsonl"
        capture.write_text("\n".join(rows) + "\n")
        return subprocess.run(
            [sys.executable, "-I", "-B", str(Path(__file__).with_name("check_log.py")),
             str(capture), "--protocol", "notify", "--binary", str(self.binary)] + list(options),
            capture_output=True, text=True, timeout=30)

    def test_raw_both_roles_and_filtering(self):
        checked = self.raw([
            self.row("Send.RequestNext", protocol="ChainSync"),
            self.row("Send.NotificationRequestNext"),
            self.row("Receive.BlockAnnouncement", {"ebHash": "a", "ebSlot": 1, "ebBodySize": 2}),
            self.row("Send.Quit"), self.row("Receive.Done"),
            self.row("Receive.RequestNext"), self.row("Send.Votes", {"votes": []}),
            self.row("Receive.Quit"), self.row("Send.Done")])
        self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)
        self.assertIn("checked 2 Notify session(s)", checked.stdout)
        self.assertNotIn("-chainsync-", checked.stdout)
        checked = self.raw([self.row("Receive.Votes", {"votes": []})])
        self.assertEqual(checked.returncode, 1, checked.stdout + checked.stderr)
        self.assertIn("raw line 1", checked.stdout)
        checked = self.raw([self.row("Send.RequestNext", protocol="ChainSync")])
        self.assertEqual(checked.returncode, 2)
        self.assertIn("no Notify sessions", checked.stderr)

    def test_raw_depth_and_malformed_metadata(self):
        rows = [self.row("Send.RequestNext")] * 2
        self.assertEqual(self.raw(rows).returncode, 1)
        self.assertEqual(self.raw(rows, "--depth", "2").returncode, 0)
        self.assertEqual(self.raw([self.row("Send.Quit"), self.row("Receive.Done")],
                                 "--depth", "0").returncode, 0)
        for msg in ({"ebHash": "a"}, {"ebHash": "zz", "ebSlot": 1, "ebBodySize": 2}):
            checked = self.raw([self.row("Receive.BlockAnnouncement", msg)])
            self.assertEqual(checked.returncode, 2, checked.stdout + checked.stderr)
            self.assertIn("invalid-input:", checked.stderr)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", required=True, type=Path)
    parser.add_argument("--reference", required=True, type=Path)
    args = parser.parse_args()
    NotifyCliTests.binary = args.binary.resolve()
    NotifyCliTests.reference = args.reference.resolve()
    unittest.main(argv=[sys.argv[0]], verbosity=2)
