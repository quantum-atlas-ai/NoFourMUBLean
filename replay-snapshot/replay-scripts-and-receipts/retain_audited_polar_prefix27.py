"""Retain the consecutive audited prefix of polar sphere batch 27."""

from hashlib import sha256
import gzip
import json
from pathlib import Path
import re
import sys

from continue_proofs_dec03 import t, r, w

PURSUIT = t.parent / "mub6-fourier-sc175-20261204/pursuits/mub6"
RELATIVE = Path("QatlibOpenQuestions/OpenQuestions/MUB6/PolarAtlasBatch")
sys.path.insert(0, str(w / "pursuits/mub6/experiments"))
from assemble_phase_atlas_polar import inspect

ALLOW = {"propext", "Classical.choice", "Quot.sound"}


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def retain():
    path = PURSUIT / "notes/phase-atlas-polar-local-continuation.json"
    receipt = json.loads(path.read_bytes())
    inventory = PURSUIT / "notes/phase-atlas-polar-lean-inputs.json.gz"
    assert digest(inventory) == receipt["inventory_sha256"]
    with gzip.open(inventory, "rt") as archive:
        published = json.load(archive)["records"]
    manifest = json.loads((r / "lake-manifest.json").read_bytes())
    lock, = [dep["rev"] for dep in manifest["packages"] if dep["name"] == "Qatlib"]
    assert lock == receipt["qatlib_revision"]
    assert (r / "lean-toolchain").read_text().strip() == receipt["lean_toolchain"]

    batches = receipt["batches"]
    existing = batches[-1].get("batch") == 27
    if not existing:
        assert batches[-1]["source_interval"][1] == 1353
    records = dict(batches[-1]["records"]) if existing else {}
    count_before = len(records)
    completed = t / "polar-local-batch27-receipt.json"
    stop = 1408
    if completed.exists():
        verified = json.loads(completed.read_bytes())
        assert set(verified)=={f"Seed{i:04d}" for i in range(1353,stop)}
        for tag, evidence in verified.items():
            assert evidence["input"]==published[tag]
    for k in range(1353 + count_before, stop):
        tag = f"Seed{k:04d}"
        source = r / RELATIVE / tag / "Result.lean"
        obj = r / ".lake/build/lib/lean" / RELATIVE / tag / "Result.olean"
        trace_file = obj.with_suffix(".trace")
        if not trace_file.is_file() or not obj.is_file():
            break
        trace = json.loads(trace_file.read_bytes())
        assert not trace["synthetic"]
        assert any(Path(name) == source for name, _ in trace["inputs"]), tag
        assert inspect(source.parent) == published[tag], tag
        theorem = receipt["theorem_pattern"].format(record=tag)
        stream = " ".join(line["message"] for line in trace["log"])
        match = re.search(rf"'{re.escape(theorem)}' depends on axioms: \[([^\]]*)\]", stream)
        assert match and {name.strip() for name in match[1].split(",")} <= ALLOW, tag
        records[tag] = {"source_sha256": digest(source), "olean_sha256": digest(obj)}
    additional = len(records) - count_before
    assert additional > 0
    update = {"batch": 27, "source_interval": [1353, 1353 + len(records)], "records": records}
    if existing:
        batches[-1] = update
    else:
        batches.append(update)
    receipt["new_distinct_spheres"] += additional
    receipt["all_distinct_spheres"] += additional
    assert sum(len(b["records"]) for b in batches) == receipt["new_distinct_spheres"]
    path.write_text(json.dumps(receipt, indent=2) + "\n")
    print(update["source_interval"], additional, receipt["all_distinct_spheres"], flush=True)


if __name__ == "__main__":
    retain()
