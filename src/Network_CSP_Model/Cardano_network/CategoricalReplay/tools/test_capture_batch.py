#!/usr/bin/env python3
"""End-to-end tests of capture bundles and trustworthy batch outcomes."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

RUNNER = Path(__file__).with_name("check_capture.py")
CID = "10.0.0.1:3001 10.0.0.2:3001"


def row(protocol, kind, msg=None, thread="2"):
    return json.dumps({"at": "2026-11-20T00:00:00Z", "thread": thread,
                       "ns": protocol + ".Remote." + kind,
                       "data": {"peer": {"connectionId": CID},
                                "msg": {} if msg is None else msg}})


class CaptureBatchTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory(prefix="categorical-batch-test-")
        self.root = Path(self.temporary.name)
        self.addCleanup(self.temporary.cleanup)
        self.serial = 0

    def invoke(self, rows, options=(), binary=None, reference=False):
        self.serial += 1
        capture = self.root / ("capture-" + str(self.serial) + ".log")
        capture.write_text("\n".join(rows) + "\n")
        output = self.root / ("bundle-" + str(self.serial))
        command = [sys.executable, "-I", "-B", str(RUNNER), str(capture),
                   "--binary", str(binary or self.binary), "--out", str(output)]
        if reference:
            command += ["--reference", str(self.reference)]
        command += list(options)
        checked = subprocess.run(command, capture_output=True, text=True, timeout=45)
        summary = json.loads((output / "summary.json").read_text())
        manifest = json.loads((output / "manifest.json").read_text())
        results_file = output / "results.jsonl"
        results = [json.loads(line) for line in results_file.read_text().splitlines()] if results_file.exists() else []
        self.assertEqual(checked.returncode, summary["exit_code"], checked.stdout + checked.stderr)
        return checked, output, summary, manifest, results, capture

    def fake_checker(self, body):
        self.serial += 1
        binary = self.root / ("checker-" + str(self.serial))
        binary.write_text("#!/usr/bin/env python3\nimport sys\n"
                          "if '--help' in sys.argv:\n"
                          "    print('usage: test checker'); raise SystemExit(0)\n" + body + "\n")
        binary.chmod(0o700)
        return binary

    def test_all_protocols_and_pinned_bundle(self):
        rows = [
            "unrelated startup line",
            row("LeiosFetch", "Send.BlockRequest", {"ebHash": "a", "ebSlot": 1}),
            row("LeiosFetch", "Receive.Block", {"ebHash": "a", "ebBytesSize": 1}),
            row("ChainSync", "Send.RequestNext"),
            row("ChainSync", "Receive.RollForward"),
            row("BlockFetch", "Send.RequestRange"),
            row("BlockFetch", "Receive.NoBlocks"),
            row("TxSubmission", "Receive.MsgInit"),
            row("TxSubmission", "Send.RequestTxIds", {"blocking": True}),
            row("TxSubmission", "Receive.Done"),
            row("LeiosNotify", "Send.RequestNext"),
            row("LeiosNotify", "Receive.Votes", {"votes": []}),
        ]
        checked, out, summary, manifest, results, capture = self.invoke(
            rows, ["--protocol", "fetch", "--protocol", "chainsync", "--protocol", "blockfetch",
                 "--protocol", "txsubmission2", "--protocol", "notify"] + ["--copy-capture"], reference=True)
        self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)
        self.assertTrue(summary["coverage_complete"])
        self.assertEqual(len(results), 5)
        self.assertEqual(manifest["capture"]["sha256"],
                         hashlib.sha256(capture.read_bytes()).hexdigest())
        self.assertEqual(manifest["checker"]["version_kind"], "sha256")
        self.assertEqual(manifest["state"], "finished")
        for kind in ("checker", "normalizer", "reference"):
            artifact = out / manifest[kind]["artifact_path"]
            self.assertEqual(hashlib.sha256(artifact.read_bytes()).hexdigest(),
                             manifest[kind]["sha256"])
        self.assertEqual((out / manifest["capture"]["artifact_path"]).read_bytes(),
                         capture.read_bytes())
        for result in results:
            self.assertEqual(result["verdict"], "accepted-prefix")
            self.assertTrue(result["comparison"]["agrees"])
            self.assertTrue((out / result["normalized_file"]).is_file())
            self.assertTrue((out / result["source_map"]).is_file())
            self.assertTrue((out / result["checker"]["stdout_file"]).is_file())
        cs = next(r for r in results if r["protocol"] == "chainsync")
        self.assertTrue((out / cs["source_map"]).read_text().startswith("4 "))

    def test_missing_evidence_does_not_poison_other_protocols(self):
        checked, out, summary, manifest, results, capture = self.invoke([
            row("LeiosFetch", "Send.BlockRequest", {"ebHash": "a", "ebSlot": 1}),
            row("TxSubmission", "Send.RequestTxIds")],
            ["--protocol", "fetch", "--protocol", "chainsync", "--protocol", "blockfetch",
                 "--protocol", "txsubmission2", "--protocol", "notify"])
        self.assertEqual(checked.returncode, 4, checked.stdout + checked.stderr)
        self.assertEqual(summary["status"], "incomplete")
        self.assertFalse(summary["coverage_complete"])
        self.assertEqual(summary["protocols"]["fetch"]["status"], "accepted-prefix")
        self.assertEqual(summary["protocols"]["txsubmission2"]["status"], "missing-evidence")
        self.assertIn("raw line 2", summary["protocols"]["txsubmission2"]["normalization_error"])
        self.assertEqual(summary["protocols"]["chainsync"]["status"], "missing-protocol")
        self.assertEqual(len(results), 1)
        self.assertEqual(capture.read_text().count("\n"), 2)

    def test_rejection_coordinates_and_reference_comparison(self):
        fixture = RUNNER.parent.parent / "examples/regressions/leiosfetch-empty-reply/capture.jsonl"
        rows = ["unrelated"] + fixture.read_text().splitlines()
        checked, out, summary, manifest, results, capture = self.invoke(
            rows, ["--protocol", "fetch"], reference=True)
        self.assertEqual(checked.returncode, 1)
        self.assertEqual(summary["status"], "protocol-rejected")
        self.assertTrue(summary["coverage_complete"])
        self.assertEqual(results[0]["position"],
                         {"event_index": 3, "normalized_line": 4, "raw_line": 4})
        self.assertTrue(results[0]["comparison"]["agrees"])

    def test_malformed_evidence_is_invalid_input(self):
        checked, out, summary, manifest, results, capture = self.invoke(
            [row("TxSubmission", "Send.RequestTxIds", {"blocking": "yes"})],
            ["--protocol", "txsubmission2"])
        self.assertEqual(checked.returncode, 2)
        self.assertEqual(summary["protocols"]["txsubmission2"]["status"], "invalid-input")
        self.assertEqual(results, [])
        self.assertFalse(summary["coverage_complete"])

    def test_protocol_isolation_with_malformed_unselected_record(self):
        checked, out, summary, manifest, results, capture = self.invoke([
            '{"ns":"LeiosNotify.Remote.Send.RequestNext"',
            row("ChainSync", "Send.RequestNext"),
            row("ChainSync", "Receive.RollForward")], ["--protocol", "chainsync"])
        self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)
        self.assertEqual(summary["protocols"]["chainsync"]["events"], 2)
        self.assertEqual(len(results), 1)

    def test_ignored_serialised_and_unknown_tx_namespaces(self):
        checked, out, summary, manifest, results, capture = self.invoke(
            [row("TxSubmission", "Serialised.Send.RequestTxIds")],
            ["--protocol", "txsubmission2"])
        self.assertEqual(checked.returncode, 4)
        self.assertEqual(summary["protocols"]["txsubmission2"]["status"], "missing-protocol")
        self.assertEqual(summary["protocols"]["txsubmission2"]["wire_rows_seen"], 0)
        checked, out, summary, manifest, results, capture = self.invoke(
            [row("TxSubmission", "Unknown.RequestTxIds")],
            ["--protocol", "txsubmission2"])
        self.assertEqual(checked.returncode, 2)
        self.assertEqual(summary["protocols"]["txsubmission2"]["status"], "invalid-input")

    def test_runtime_failures_remain_inconclusive(self):
        cases = [
            ("tag-mismatch", "print('accepted-prefix'); raise SystemExit(1)", []),
            ("no-tag", "raise SystemExit(1)", []),
            ("timeout", "import time; time.sleep(2)", ["--timeout", "0.1"]),
            ("overflow", "print('accepted-prefix'); print('x' * 20000)",
             ["--max-output-bytes", "1000"]),
        ]
        for name, body, limits in cases:
            with self.subTest(name=name):
                fake = self.fake_checker(body)
                checked, out, summary, manifest, results, capture = self.invoke(
                    [row("LeiosFetch", "Send.Done")],
                    ["--protocol", "fetch"] + limits, binary=fake)
                self.assertEqual(checked.returncode, 3, checked.stdout + checked.stderr)
                self.assertEqual(results[0]["verdict"], "inconclusive")
                self.assertFalse(summary["coverage_complete"])
                if name == "overflow":
                    process = results[0]["checker"]
                    size = sum((out / process[key]).stat().st_size
                               for key in ("stdout_file", "stderr_file"))
                    self.assertLessEqual(size, 1000)

    def test_missing_binary_has_saved_inconclusive_report(self):
        checked, out, summary, manifest, results, capture = self.invoke(
            [row("LeiosFetch", "Send.Done")], ["--protocol", "fetch"],
            binary=self.root / "missing")
        self.assertEqual(checked.returncode, 3)
        self.assertEqual(summary["status"], "inconclusive")
        self.assertIsNotNone(summary["fatal_error"])

    def test_reference_disagreement_remains_visible(self):
        fake = self.fake_checker("print('accepted-prefix')")
        self.serial += 1
        ref = self.root / ("reference-" + str(self.serial))
        ref.write_text("#!/usr/bin/env python3\nprint('rejected at index 1: test')\n")
        ref.chmod(0o700)
        saved = self.reference
        self.reference = ref
        try:
            checked, out, summary, manifest, results, capture = self.invoke(
                [row("LeiosFetch", "Send.Done")], ["--protocol", "fetch"],
                binary=fake, reference=True)
        finally:
            self.reference = saved
        self.assertEqual(checked.returncode, 3)
        self.assertEqual(results[0]["verdict"], "accepted-prefix")
        self.assertFalse(results[0]["comparison"]["agrees"])
        self.assertEqual(summary["protocols"]["fetch"]["comparisons"]["disagree"], 1)

    def test_lifecycle_has_no_automatic_mux_fallback(self):
        def handshake(thread):
            return json.dumps({"at": "2026-11-20T00:00:00Z", "thread": thread,
                               "ns": "Net.ConnectionManager.Remote.ConnectionHandler.HandshakeSuccess",
                               "data": {"connectionId": CID}})
        def mux(thread):
            return json.dumps({"at": "2026-11-20T00:00:00Z", "thread": thread,
                               "ns": "Net.Mux.Remote.NewMux",
                               "data": {"bearer": {"connectionId": CID}}})
        rows = [handshake("1"), mux("1"),
                row("LeiosFetch", "Send.BlockRequest", {"ebHash": "a", "ebSlot": 1}),
                handshake("3"), mux("3"),
                row("LeiosFetch", "Send.BlockRequest", {"ebHash": "b", "ebSlot": 2}, thread="4")]
        checked, out, summary, manifest, results, capture = self.invoke(
            rows, ["--protocol", "fetch", "--boundaries", "lifecycle"])
        self.assertEqual(checked.returncode, 2)
        self.assertIn("line 4", summary["protocols"]["fetch"]["normalization_error"])
        self.assertEqual(manifest["boundary_mode"], "lifecycle")
        self.assertEqual(results, [])
        checked, out, summary, manifest, results, capture = self.invoke(
            rows, ["--protocol", "fetch", "--boundaries", "mux"])
        self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)
        self.assertEqual(len(results), 2)

    def test_lifecycle_metadata_and_source_coordinates(self):
        handshake = json.dumps({"at": "2026-11-20T00:00:00Z", "thread": "1",
                                "ns": "Net.ConnectionManager.Remote.ConnectionHandler.HandshakeSuccess",
                                "data": {"connectionId": CID}})
        checked, out, summary, manifest, results, capture = self.invoke(
            [handshake, row("LeiosFetch", "Send.Done")],
            ["--protocol", "fetch", "--boundaries", "lifecycle"])
        self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)
        self.assertEqual(results[0]["connection_generation"], 0)
        self.assertEqual(results[0]["handler_thread"], "1")
        self.assertEqual(results[0]["handshake_raw_line"], 1)
        self.assertTrue((out / results[0]["source_map"]).read_text().startswith("2 "))

    def test_changed_capture_is_inconclusive(self):
        capture_path = self.root / ("capture-" + str(self.serial + 2) + ".log")
        body = "from pathlib import Path\nPath(" + repr(str(capture_path)) + ").write_text('changed\\n')\nprint('accepted-prefix')"
        fake = self.fake_checker(body)
        checked, out, summary, manifest, results, capture = self.invoke(
            [row("LeiosFetch", "Send.Done")], ["--protocol", "fetch"], binary=fake)
        self.assertEqual(capture, capture_path)
        self.assertEqual(checked.returncode, 3)
        self.assertTrue(summary["integrity_errors"])

    def test_existing_output_is_never_overwritten(self):
        checked, out, summary, manifest, results, capture = self.invoke(
            [row("LeiosFetch", "Send.Done")], ["--protocol", "fetch"])
        previous = (out / "summary.json").read_bytes()
        again = subprocess.run(
            [sys.executable, "-I", "-B", str(RUNNER), str(capture),
             "--binary", str(self.binary), "--out", str(out), "--protocol", "fetch"],
            capture_output=True, text=True, timeout=30)
        self.assertEqual(again.returncode, 2)
        self.assertEqual((out / "summary.json").read_bytes(), previous)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", required=True, type=Path)
    parser.add_argument("--reference", required=True, type=Path)
    args = parser.parse_args()
    CaptureBatchTests.binary = args.binary.resolve()
    CaptureBatchTests.reference = args.reference.resolve()
    unittest.main(argv=[sys.argv[0]], verbosity=2)
