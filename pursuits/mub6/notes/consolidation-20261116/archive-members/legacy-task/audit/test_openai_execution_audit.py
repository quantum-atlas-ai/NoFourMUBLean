"""Synthetic corruption/regression tests; none is an original global computation archive."""
from __future__ import annotations
import os
import struct
import tempfile
import unittest
from pathlib import Path
import openai_execution_audit as audit


def record(tag: int = 0, k: int = 2, radius: float = 0.005) -> bytes:
    phases = [tag / 10000.0] + [0.0] * 35
    values = phases + [0.0] * (36 * k) + [1.0, 0.0, 0.0, 0.0, 0.0, 1.0, 0.0, radius]
    return struct.pack("<i", k) + struct.pack(f"<{len(values)}d", *values)


class EvidenceTests(unittest.TestCase):
    def setUp(self) -> None:
        root = Path(os.environ["QATLAS_MUB6_AUDIT_TMP"]).resolve()
        self.assertTrue(root.is_dir())
        self.assertFalse(str(root).startswith(("/tmp/", "/var/tmp/")))
        self.work = Path(tempfile.mkdtemp(prefix="g29-fixture-", dir=root))
        # Preserve fixtures for diagnosis; do not silently delete user files.

    def dump(self, name: str, rows: list[bytes], count: int | None = None) -> Path:
        path = self.work / name
        path.write_bytes(struct.pack("<Q", len(rows) if count is None else count) + b"".join(rows))
        return path

    def test_exact_layout_all_dimensions_and_empty(self) -> None:
        for k in range(11):
            raw = record(k=k)
            self.assertEqual(len(raw), 356 + 288 * k)
            parsed = list(audit.records(self.dump(f"k{k}.bin", [raw])))
            self.assertEqual(parsed[0].raw, raw)
            self.assertEqual(parsed[0].k, k)
        self.assertEqual(audit.record_count(self.dump("empty.bin", [])), 0)

    def test_reject_truncated_header_and_body(self) -> None:
        for index, data in enumerate((b"1234", struct.pack("<Q", 1) + record()[:-1])):
            path = self.work / f"truncated{index}.bin"
            path.write_bytes(data)
            with self.assertRaises(audit.AuditError):
                list(audit.records(path))

    def test_reject_wrong_count_trailing_and_cap(self) -> None:
        bad = [self.dump("count.bin", [record()], 2), self.dump("trailing.bin", [record(), record()], 1),
               self.dump("cap.bin", [], audit.MAX_RECORDS + 1)]
        for path in bad:
            with self.assertRaises(audit.AuditError):
                list(audit.records(path))

    def test_reject_invalid_k(self) -> None:
        for k in (-1, 11, 2**31 - 1):
            raw = struct.pack("<i", k) + record()[4:]
            with self.assertRaises(audit.AuditError):
                list(audit.records(self.dump(f"bad-k{k}.bin", [raw])))

    def test_reject_nonfinite_negative_and_phase_guard(self) -> None:
        invalid = [record(radius=-0.001)]
        for value in (float("nan"), float("inf"), -float("inf"), 4.01):
            invalid.append(record()[:4] + struct.pack("<d", value) + record()[12:])
        for index, raw in enumerate(invalid):
            with self.assertRaises(audit.AuditError):
                list(audit.records(self.dump(f"invalid{index}.bin", [raw])))

    def test_reject_in_place_mutation(self) -> None:
        path = self.dump("moving.bin", [record(0), record(1)])
        rows = audit.records(path)
        next(rows)
        with path.open("ab") as f:
            f.write(b"extra")
        with self.assertRaises(audit.AuditError):
            list(rows)

    def test_failure_subsequence_multiplicity(self) -> None:
        a, b = record(0), record(1)
        parent = self.dump("parent.bin", [a, b, a])
        self.assertEqual(audit.failure_subsequence(parent, self.dump("ok.bin", [a, a])), (3, 2))
        with self.assertRaises(audit.AuditError):
            audit.failure_subsequence(parent, self.dump("duplicated.bin", [a, a, a]))

    def test_failure_reorder_and_forgery(self) -> None:
        parent = self.dump("parent.bin", [record(0), record(1)])
        for name, rows in (("reorder.bin", [record(1), record(0)]), ("forged.bin", [record(2)])):
            with self.assertRaises(audit.AuditError):
                audit.failure_subsequence(parent, self.dump(name, rows))

    def test_modulo_assignment(self) -> None:
        parent = self.dump("parent.bin", [record(i) for i in range(7)])
        good = self.dump("good.bin", [record(1), record(5)])
        self.assertEqual(audit.failure_subsequence(parent, good, 1, 4), (2, 2))
        with self.assertRaises(audit.AuditError):
            audit.failure_subsequence(parent, self.dump("wrong.bin", [record(2)]), 1, 4)

    def test_initial_cap_is_unresolved_not_success(self) -> None:
        parent = self.dump("parent.bin", [record()])
        bad = self.dump("bad.bin", [record()])
        unresolved = audit.CRun(bad, 1, 1, (0, 1, 0, 0))
        self.assertEqual(audit.check_c_run(parent, unresolved), 1)
        with self.assertRaises(audit.AuditError):
            audit.check_c_run(parent, unresolved, final=True)
        with self.assertRaises(audit.AuditError):
            audit.check_c_run(parent, audit.CRun(bad, 0, 1, (0, 1, 0, 0)))

    def test_reject_done_categories_and_missing_file(self) -> None:
        parent = self.dump("parent.bin", [record()])
        bad = self.dump("bad.bin", [record()])
        for run in (audit.CRun(bad, 1, 0, (0, 1, 0, 0)), audit.CRun(bad, 1, 1, (0, 0, 0, 0)),
                    audit.CRun(bad, 1, 1, (False, 1, 0, 0)), audit.CRun(bad, -9, 1, (0, 1, 0, 0))):
            with self.assertRaises(audit.AuditError):
                audit.check_c_run(parent, run)
        with self.assertRaises(FileNotFoundError):
            audit.check_c_run(parent, audit.CRun(self.work / "missing.bin", 0, 1, (0, 0, 0, 0)))

    def test_final_all_shards_required(self) -> None:
        parent = self.dump("parent.bin", [record(i) for i in range(7)])
        runs = {i: audit.CRun(self.dump(f"final{i}.bin", []), 0, 2 if i < 3 else 1, (0, 0, 0, 0))
                for i in range(4)}
        self.assertEqual(audit.check_final_shards(parent, runs), 7)
        with self.assertRaises(audit.AuditError):
            audit.check_final_shards(parent, {i: runs[i] for i in range(3)})
        with self.assertRaises(audit.AuditError):
            audit.check_final_shards(parent, {**runs, 3: runs[0]})

    def test_batch_concatenation_and_marker(self) -> None:
        rows = [record(i) for i in range(257)]
        fine = self.dump("fine.bin", rows)
        changed = [r[:-8] + struct.pack("<d", 0.016) for r in rows]
        batches = [self.dump("f0.bin", changed[:256]), self.dump("f1.bin", changed[256:])]
        self.assertEqual(audit.check_batches(fine, batches, 2, 257), 257)
        with self.assertRaises(audit.AuditError):
            audit.check_batches(fine, batches, 1, 257)
        with self.assertRaises(audit.AuditError):
            audit.check_batches(fine, batches, 2, 256)
        with self.assertRaises(audit.AuditError):
            audit.check_batches(fine, batches[:1], 1, 256)

    def test_batch_rejects_unapproved_change_or_shrink(self) -> None:
        fine = self.dump("fine.bin", [record(0)])
        for row in (record(1, radius=0.016), record(0, radius=0.015)):
            with self.assertRaises(audit.AuditError):
                audit.check_batches(fine, [self.dump("f0.bin", [row])], 1, 1)
        too_wide = self.dump("wide.bin", [record(radius=0.02)])
        with self.assertRaises(audit.AuditError):
            audit.check_batches(too_wide, [self.dump("f0.bin", [record(radius=0.016)])], 1, 1)

    def test_empty_or_nonconsecutive_batches_rejected(self) -> None:
        fine = self.dump("fine.bin", [record()])
        with self.assertRaises(audit.AuditError):
            audit.check_batches(fine, [self.dump("f0.bin", [])], 1, 0)
        with self.assertRaises(audit.AuditError):
            audit.check_batches(fine, [self.dump("f1.bin", [record(radius=0.016)])], 1, 1)

    def test_fallback_lexical_order_and_multiplicity(self) -> None:
        files = [self.dump(f"bad{i}.bin", [record()] if i in (2, 10) else []) for i in range(12)]
        self.assertEqual(audit.check_fallback_inputs(files, [files[10], files[2]], 12), 2)
        for wrong in ([files[2], files[10]], [files[10]], [files[10], files[2], files[2]], files):
            with self.assertRaises(audit.AuditError):
                audit.check_fallback_inputs(files, wrong, 12)
        with self.assertRaises(audit.AuditError):
            audit.check_fallback_inputs(files[:-1], [files[10], files[2]], 12)

    def test_initial_chain_cannot_drop_a_success_or_failure(self) -> None:
        batches = [self.dump("f0.bin", [record(0), record(1)]), self.dump("f1.bin", [record(2)])]
        b0, b1 = self.dump("bad0.bin", [record(1)]), self.dump("bad1.bin", [])
        runs = {0: audit.CRun(b0, 1, 2, (0, 1, 0, 0)), 1: audit.CRun(b1, 0, 1, (0, 0, 0, 0))}
        self.assertEqual(audit.check_initial_chain(batches, runs, [b0]), (3, 1))
        with self.assertRaises(audit.AuditError):
            audit.check_initial_chain(batches, {0: runs[0]}, [b0])
        with self.assertRaises(audit.AuditError):
            audit.check_initial_chain(batches, runs, [])

    def test_paths_present_does_not_claim_proof(self) -> None:
        for relative in audit.REQUIRED:
            path = self.work / relative
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(b"synthetic unverified placeholder")
        result = audit.preflight(self.work)
        self.assertEqual(result["status"], "PATHS_PRESENT_ONLY")
        self.assertFalse(result["global_proof_verified"])

    def test_original_runner_cannot_be_omitted(self) -> None:
        runner = "verification/code/proof_run.py"
        self.assertIn(runner, audit.REQUIRED)
        self.assertEqual(len(audit.REQUIRED), 11)
        for relative in audit.REQUIRED:
            if relative != runner:
                path = self.work / relative
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(b"synthetic unverified placeholder")
        result = audit.preflight(self.work)
        self.assertEqual(result["missing"], [runner])
        self.assertEqual(result["status"], "BLOCKED_MISSING_ORIGINAL_ASSETS")
        self.assertFalse(result["global_proof_verified"])

    def test_missing_original_assets_never_pass(self) -> None:
        result = audit.preflight(self.work)
        self.assertEqual(result["status"], "BLOCKED_MISSING_ORIGINAL_ASSETS")
        self.assertIn("verification/code/stageC.cpp", result["missing"])
        self.assertFalse(result["global_proof_verified"])


if __name__ == "__main__":
    unittest.main(verbosity=2)
