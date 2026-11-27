#!/usr/bin/env python3
"""Protocol selection and defaults of the unified categorical replay executable."""
import argparse
import subprocess
import tempfile
import unittest
from pathlib import Path


class UnifiedCliTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory(prefix="categorical-unified-")
        self.root = Path(self.temporary.name)
        self.addCleanup(self.temporary.cleanup)

    def invoke(self, args):
        return subprocess.run([str(self.binary)] + list(map(str, args)),
                              capture_output=True, text=True, timeout=30)

    def session(self, name, text):
        path = self.root / name
        path.write_text(text)
        return path

    def test_default_fetch_and_explicit_alias(self):
        path = self.session("fetch.txt", "role client\nSend BlockRequest a 1\nRecv Block a 1\n")
        default = self.invoke([path])
        explicit = self.invoke(["--fetch", path])
        self.assertEqual(default.returncode, 0, default.stdout)
        self.assertEqual((explicit.returncode, explicit.stdout), (default.returncode, default.stdout))

    def test_protocol_grammar_is_selected_explicitly(self):
        path = self.session("cs.txt", "role client\nSend RequestNext\nRecv RollForward\n")
        self.assertEqual(self.invoke(["--chainsync", path]).returncode, 0)
        self.assertEqual(self.invoke([path]).returncode, 2)
        bf = self.session("bf.txt", "role client\nSend RequestRange\nRecv NoBlocks\n")
        self.assertEqual(self.invoke(["--blockfetch", bf]).returncode, 0)
        self.assertEqual(self.invoke([bf]).returncode, 2)
        self.assertEqual(self.invoke(["--chainsync", bf]).returncode, 2)
        self.assertEqual(self.invoke(["--blockfetch", path]).returncode, 2)
        ts = self.session("ts.txt", "role server\nRecv Init\nSend RequestTxIds Blocking\nRecv Done\n")
        self.assertEqual(self.invoke(["--txsubmission2", ts]).returncode, 0)
        for mode in ([], ["--chainsync"], ["--blockfetch"]):
            self.assertEqual(self.invoke(mode + [ts]).returncode, 2)
        for foreign in (path, bf):
            self.assertEqual(self.invoke(["--txsubmission2", foreign]).returncode, 2)
        notify = self.session("notify.txt", "role client\nSend RequestNext\nRecv Votes -\n")
        self.assertEqual(self.invoke(["--notify", notify]).returncode, 0)
        for mode in ([], ["--chainsync"], ["--blockfetch"], ["--txsubmission2"]):
            self.assertEqual(self.invoke(mode + [notify]).returncode, 2)
        for foreign in (path, bf, ts):
            self.assertEqual(self.invoke(["--notify", foreign]).returncode, 2)
        fetch = self.session("fetch.txt", "role client\nSend BlockRequest a 1\n")
        self.assertEqual(self.invoke(["--chainsync", fetch]).returncode, 2)
        self.assertEqual(self.invoke(["--blockfetch", fetch]).returncode, 2)

    def test_each_default_and_depth_override(self):
        fetch = self.session("fetch.txt", "role client\n" + "Send BlockRequest a 1\n" * 151)
        self.assertEqual(self.invoke([fetch]).returncode, 1)
        self.assertEqual(self.invoke([fetch, "151"]).returncode, 0)
        cs = self.session("cs.txt", "role client\n" + "Send RequestNext\n" * 151)
        self.assertEqual(self.invoke(["--chainsync", cs]).returncode, 0)
        self.assertEqual(self.invoke(["--chainsync", cs, "150"]).returncode, 1)
        cs.write_text("role client\n" + "Send RequestNext\n" * 301)
        self.assertEqual(self.invoke(["--chainsync", cs]).returncode, 1)
        self.assertEqual(self.invoke(["--chainsync", cs, "301"]).returncode, 0)

    def test_source_map_after_protocol_flag(self):
        path = self.session("cs.txt", "role client\nRecv RollForward\n")
        source = self.session("cs.src", "42 timestamp\n")
        checked = self.invoke(["--chainsync", path, "0", "--source-map", source])
        self.assertEqual(checked.returncode, 1, checked.stdout)
        self.assertIn("normalized line 2, raw line 42", checked.stdout)

    def test_help_and_malformed_protocol_arguments(self):
        for arguments in (["--help"], ["-h"], ["--fetch", "--help"], ["--chainsync", "--help"], ["--blockfetch", "--help"], ["--txsubmission2", "--help"], ["--notify", "--help"]):
            checked = self.invoke(arguments)
            self.assertEqual(checked.returncode, 0)
            self.assertIn("--chainsync", checked.stdout)
            self.assertIn("Fetch default 150", checked.stdout)
            self.assertIn("ChainSync default 300", checked.stdout)
            self.assertIn("BlockFetch default 100", checked.stdout)
            self.assertIn("TxSubmission2 default 4", checked.stdout)
            self.assertIn("Notify default 1", checked.stdout)
            self.assertIn("bounded prototype", checked.stdout)
        for arguments in ([], ["--chainsync"], ["--fetch"], ["--unknown"],
                          ["--fetch", "--chainsync", "file"],
                          ["--chainsync", "--fetch", "file"],
                          ["--chainsync", "file", "-1"],
                          ["--chainsync", "file", "--source-map"],
                          ["file", "--chainsync"], ["--blockfetch"],
                          ["--blockfetch", "--fetch", "file"],
                          ["--fetch", "--blockfetch", "file"],
                          ["--blockfetch", "--chainsync", "file"],
                          ["file", "--blockfetch"], ["--txsubmission2"],
                          ["--txsubmission2", "--fetch", "file"],
                          ["--fetch", "--txsubmission2", "file"],
                          ["--txsubmission2", "--chainsync", "file"],
                          ["--txsubmission2", "--blockfetch", "file"],
                          ["file", "--txsubmission2"],
                          ["--txsubmission2", "file", "-1"],
                          ["--txsubmission2", "file", "--source-map"],
                          ["--notify"], ["file", "--notify"],
                          ["--notify", "--fetch", "file"],
                          ["--fetch", "--notify", "file"],
                          ["--notify", "file", "-1"]):
            checked = self.invoke(arguments)
            self.assertEqual(checked.returncode, 2, checked.stdout + checked.stderr)
            self.assertTrue(checked.stdout.startswith("invalid-input\nusage:"))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", required=True, type=Path)
    args = parser.parse_args()
    UnifiedCliTests.binary = args.binary.resolve()
    unittest.main(argv=[__file__], verbosity=2)
