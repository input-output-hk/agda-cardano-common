#!/usr/bin/env python3
"""Compiled CLI regressions and differential checks against Replay/Main."""
import argparse
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent


class FetchCliTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory(prefix="categorical-cli-test-")
        self.root = Path(self.temporary.name)
        self.addCleanup(self.temporary.cleanup)

    def invoke(self, text, depth=None, source=None):
        path = self.root / "session.txt"
        path.write_text(text)
        command = [str(self.binary), "--fetch", str(path)]
        if depth is not None:
            command.append(str(depth))
        if source is not None:
            mapping = self.root / "session.src"
            mapping.write_text(source)
            command += ["--source-map", str(mapping)]
        return subprocess.run(command, capture_output=True, text=True, timeout=30)

    def test_differential_verdicts(self):
        cases = [
            ("client", "role client\nSend BlockRequest a 10\nRecv Block a 1\nSend Done\n", 2, 0),
            ("server", "role server\nRecv BlockRequest a 10\nSend Block a 1\nRecv Done\n", 2, 0),
            ("drain", "role client\nSend BlockRequest a 10\nRecv Block b 1\nSend Done\n", 2, 0),
            ("unfinished", "role client\nSend BlockRequest a 10\n", 2, 0),
            ("empty", "role client\n", 0, 0),
            ("pipeline", "role client\nSend BlockRequest a 10\nSend BlockRequest b 11\nRecv Block a 1\nRecv Block b 1\n", 2, 0),
            ("depth", "role client\nSend BlockRequest a 10\nSend BlockRequest b 11\n", 1, 1),
            ("zero", "role client\nSend BlockRequest a 10\n", 0, 1),
            ("role", "role server\nSend BlockRequest a 10\n", 2, 1),
            ("wrong-kind", "role client\nSend BlockRequest a 10\nRecv BlockTxs 1 1\n", 2, 1),
            ("after-drain", "role client\nSend BlockRequest a 10\nRecv Block b 1\nSend BlockRequest c 11\n", 2, 1),
            ("txs", "role client\nSend BlockTxsRequest a 10 1 0:1\nRecv BlockTxs 1 1\nSend Done\n", 2, 0),
            ("bad-bitmap-count", "role client\nSend BlockTxsRequest a 10 1 -\n", 2, 1),
            ("count-drain", "role client\nSend BlockTxsRequest a 10 1 0:1\nRecv BlockTxs 2 1\nSend Done\n", 2, 0),
            ("count-new-request", "role client\nSend BlockTxsRequest a 10 1 0:1\nRecv BlockTxs 2 1\nSend BlockRequest b 11\n", 2, 1),
            ("client-byte-cap", "role client\nSend BlockRequest a 10\nRecv Block a 660001\n", 2, 1),
            ("server-byte-cap", "role server\nRecv BlockRequest a 10\nSend Block a 660001\n", 2, 0),
            ("bad-header", "role peer\n", 2, 2),
            ("bad-number", "role client\nSend BlockRequest a -1\n", 2, 2),
            ("old-schema", "role client\nRecv BlockTxs a 10 1 1 -\n", 2, 2),
        ]
        labels = {0: "accepted-prefix", 1: "protocol-rejected", 2: "invalid-input"}
        old_prefixes = {0: "accepted", 1: "rejected", 2: "parse error"}
        for name, text, depth, expected in cases:
            with self.subTest(name=name):
                result = self.invoke(text, depth)
                self.assertEqual(result.returncode, expected, result.stdout + result.stderr)
                self.assertEqual(result.stdout.splitlines()[0], labels[expected])
                reference = subprocess.run(
                    [str(self.reference), str(self.root / "session.txt"), str(depth)],
                    capture_output=True, text=True, timeout=30)
                self.assertEqual(reference.returncode, 0, reference.stderr)
                self.assertTrue(reference.stdout.startswith(old_prefixes[expected]), reference.stdout)

    def niten_fixture(self):
        return HERE.parent / "examples/regressions/leiosfetch-empty-reply"

    def test_niten_empty_reply_continuation(self):
        fixture = self.niten_fixture()
        checked = self.invoke((fixture / "client.txt").read_text(), 150,
                              (fixture / "client.src").read_text())
        self.assertEqual(checked.returncode, 1, checked.stdout + checked.stderr)
        self.assertTrue(checked.stdout.startswith("protocol-rejected\n"))
        self.assertIn("index 3 (normalized line 4, raw line 27079)", checked.stdout)
        self.assertIn("reply count mismatch at index 2", checked.stdout)
        self.assertIn("draining", checked.stdout)
        reference = subprocess.run(
            [str(self.reference), str(self.root / "session.txt"), "150"],
            capture_output=True, text=True, timeout=30)
        self.assertEqual(reference.returncode, 0, reference.stderr)
        self.assertTrue(reference.stdout.startswith("rejected at index 3:"), reference.stdout)

    def test_niten_empty_reply_prefix_is_only_draining(self):
        fixture = self.niten_fixture()
        rows = (fixture / "client.txt").read_text().splitlines()
        source = (fixture / "client.src").read_text().splitlines()
        checked = self.invoke("\n".join(rows[:3]) + "\n", 150,
                              "\n".join(source[:2]) + "\n")
        self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)
        self.assertIn("accepted only as a draining client", checked.stdout)
        self.assertIn("raw line 26701", checked.stdout)
        self.assertIn("reply count mismatch", checked.stdout)
        reference = subprocess.run(
            [str(self.reference), str(self.root / "session.txt"), "150"],
            capture_output=True, text=True, timeout=30)
        self.assertEqual(reference.returncode, 0, reference.stderr)
        self.assertTrue(reference.stdout.startswith("accepted"), reference.stdout)

    def test_niten_empty_reply_raw_roundtrip(self):
        fixture = self.niten_fixture()
        # These are the six original wire rows, not the surrounding 2.4 GB capture.
        checked = self.run_raw((fixture / "capture.jsonl").read_text().splitlines())
        self.assertEqual(checked.returncode, 1, checked.stdout + checked.stderr)
        # The excerpt has its own raw coordinates; client.src retains the originals.
        self.assertIn("index 3 (normalized line 4, raw line 3)", checked.stdout)
        self.assertIn("reply count mismatch at index 2", checked.stdout)
        self.assertIn("checked 1 Fetch session(s)", checked.stdout)

    def test_source_coordinates_ignore_inserted_steps(self):
        # Service is inferred between the first two visible rows. It must not shift line 4.
        text = "role server\nRecv BlockRequest a 10\nSend Block a 1\nSend Block a 1\n"
        result = self.invoke(text, 2, "10 t1\n20 t2\n30 t3\n")
        self.assertEqual(result.returncode, 1, result.stdout)
        self.assertIn("rejected at index 3 (normalized line 4, raw line 30)", result.stdout)

    def test_first_rejected_prefix_boundaries(self):
        for cycles in (0, 1, 2, 5, 32, 128):
            with self.subTest(cycles=cycles):
                rows = ["Send BlockRequest a 10", "Recv Block a 1"] * cycles
                rows += ["Recv Block a 1"]  # Impossible from an empty client queue.
                rows += ["Send BlockRequest b 11", "Recv Block b 1"] * 9
                mapping = "".join(str(100 + 7*i) + " t\n" for i in range(len(rows)))
                checked = self.invoke("role client\n" + "\n".join(rows) + "\n", 2, mapping)
                index = 2 * cycles + 1
                self.assertEqual(checked.returncode, 1, checked.stdout)
                self.assertIn("rejected at index " + str(index) +
                              " (normalized line " + str(index + 1) +
                              ", raw line " + str(100 + 7*(index - 1)) + ")", checked.stdout)

    def test_boundary_after_an_accepted_draining_prefix(self):
        checked = self.invoke(
            "role client\nSend BlockRequest a 10\nRecv Block b 1\nSend BlockRequest c 11\n",
            2, "10 t1\n20 t2\n30 t3\n")
        self.assertEqual(checked.returncode, 1, checked.stdout)
        self.assertIn("rejected at index 3 (normalized line 4, raw line 30)", checked.stdout)

    def test_source_map_validation(self):
        text = "role client\nSend Done\n"
        for mapping in ("", "0 t\n", "x t\n", "10 t\n10 t\n", "10 t\n20 t\n"):
            with self.subTest(mapping=mapping):
                result = self.invoke(text, 2, mapping)
                self.assertEqual(result.returncode, 2, result.stdout)
                self.assertTrue(result.stdout.startswith("invalid-input\n"))

    def test_drain_note_has_source_coordinate(self):
        result = self.invoke(
            "role client\nSend BlockRequest a 10\nRecv Block b 1\nSend Done\n",
            2, "100 t1\n200 t2\n300 t3\n")
        self.assertEqual(result.returncode, 0, result.stdout)
        self.assertIn("accepted only as a draining client", result.stdout)
        self.assertIn("normalized line 3, raw line 200", result.stdout)

    def test_arguments_and_help(self):
        for args in ([], ["--unknown"], ["file", "-1"], ["file", "--source-map"],
                     ["file", "2", "extra"], ["file", "2", "--source-map", "x", "--source-map", "y"]):
            with self.subTest(args=args):
                result = subprocess.run([str(self.binary), "--fetch"] + args,
                                        capture_output=True, text=True, timeout=30)
                self.assertEqual(result.returncode, 2, result.stdout + result.stderr)
                self.assertTrue(result.stdout.startswith("invalid-input\nusage:"))
        for flag in ("--help", "-h"):
            result = subprocess.run([str(self.binary), flag],
                                    capture_output=True, text=True, timeout=30)
            self.assertEqual(result.returncode, 0)
            self.assertTrue(result.stdout.startswith("usage:"))

    def test_default_bound(self):
        result = self.invoke("role client\nSend BlockRequest a 10\n")
        self.assertEqual(result.returncode, 0, result.stdout)

    def test_io_failure_has_no_protocol_verdict(self):
        result = subprocess.run([str(self.binary), "--fetch", str(self.root / "absent")],
                                capture_output=True, text=True, timeout=30)
        self.assertNotEqual(result.returncode, 0)
        self.assertFalse(result.stdout.startswith("protocol-rejected"))

    def raw(self, direction, kind, msg, cid="10.0.0.1:3001 10.0.0.2:3001"):
        return json.dumps({"at": "2026-11-18T00:00:00Z",
                           "ns": "LeiosFetch.Remote." + direction + "." + kind,
                           "data": {"peer": {"connectionId": cid}, "msg": msg}})

    def run_raw(self, rows, binary=None):
        capture = self.root / "raw.log"
        capture.write_text("\n".join(rows) + "\n")
        return subprocess.run(
            [sys.executable, "-I", "-B", str(HERE / "check_log.py"), str(capture),
             "--protocol", "fetch", "--binary", str(binary or self.binary), "--depth", "2"],
            capture_output=True, text=True, timeout=45)

    def test_raw_capture_all_sessions_and_source_lines(self):
        h = "ab" * 32
        rows = ["unrelated prefix",
                self.raw("Send", "BlockRequest", {"ebHash": h, "ebSlot": 10}),
                self.raw("Receive", "Block", {"ebHash": h, "ebBytesSize": 1}),
                self.raw("Send", "Done", {}),
                # New session after Done, with an impossible receive from empty.
                self.raw("Receive", "Block", {"ebHash": h, "ebBytesSize": 1})]
        result = self.run_raw(rows)
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn("accepted-prefix", result.stdout)
        self.assertIn("protocol-rejected", result.stdout)
        self.assertIn("raw line 5", result.stdout)
        self.assertIn("checked 2 Fetch session(s)", result.stdout)

    def test_raw_capture_accepted(self):
        h = "ab" * 32
        result = self.run_raw([
            self.raw("Send", "BlockRequest", {"ebHash": h, "ebSlot": 10}),
            self.raw("Receive", "Block", {"ebHash": h, "ebBytesSize": 1}),
            self.raw("Send", "Done", {})])
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_raw_capture_empty_or_malformed(self):
        for rows in (["unrelated"], ['{"ns":"LeiosFetch.Remote.Send.BlockRequest"']):
            result = self.run_raw(rows)
            self.assertEqual(result.returncode, 2, result.stdout + result.stderr)

    def test_runner_rejects_missing_verdict_and_code_mismatch(self):
        # A process exiting 1 without a tag must not become a protocol rejection.
        for body in ("raise SystemExit(1)", "print('accepted-prefix'); raise SystemExit(1)"):
            fake = self.root / "fake-checker"
            fake.write_text("#!/usr/bin/python3\n" + body + "\n")
            fake.chmod(0o700)
            result = self.run_raw([self.raw("Send", "Done", {})], fake)
            self.assertEqual(result.returncode, 3, result.stdout + result.stderr)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", required=True, type=Path)
    parser.add_argument("--reference", required=True, type=Path)
    args = parser.parse_args()
    FetchCliTests.binary = args.binary.resolve()
    FetchCliTests.reference = args.reference.resolve()
    unittest.main(argv=[sys.argv[0]], verbosity=2)
