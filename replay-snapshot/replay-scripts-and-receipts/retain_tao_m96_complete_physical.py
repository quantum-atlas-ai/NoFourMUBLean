"""Retain the entire M96 physical classification while its terminal consumer builds."""

import hashlib
import json
from pathlib import Path
import re
import sys

from continue_proofs_dec03 import t, r

delivery = Path(sys.argv[1])
notes = delivery / "pursuits/mub6/notes/tao-original-refinements"
log = (t / "tao-independent-055.log").read_text()
job = json.loads((t / "tao-local055-inputs.json").read_bytes())
assert job["batch"] == 55 and job["job"]["level"] == 96
assert (job["job"]["start"], job["job"]["stop"]) == (245760, 261120)
prior = json.loads((notes / "named-local-continuation.json").read_bytes())
assert prior["batches"][-1]["batch"] in (54, 55)
assert job["pins"] == prior["pins"]
assert job["source_commit"] == prior["source_commit"]
assert job["source_archive_sha256"] == prior["source_archive_sha256"]


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


for f, digest in job["inputs"].items():
    assert sha(r / f) == digest, f
manifest = json.loads((r / "lake-manifest.json").read_bytes())
assert {entry["name"]: entry["rev"] for entry in manifest["packages"]} == job["pins"]

prefix = "QatlibOpenQuestions.OpenQuestions.MUB6.TaoRefinedSuite."
whole = prefix + "All96"
base = r / ".lake/build"
stored = {
    row["module"]: row for batch in prior["batches"] if 49 <= batch["batch"] <= 54
    for row in batch["outputs"]
}


def paths(module):
    rel = Path(*module.split("."))
    return (r / rel.with_suffix(".lean"), base / "lib/lean" / rel.with_suffix(".olean"),
            base / "ir" / rel.with_suffix(".setup.json"))


def checked_module(module):
    source, obj, setup = paths(module)
    if module in stored:
        prior_row = stored[module]
        assert sha(source) == prior_row["source_sha256"]
        return {k: prior_row[k] for k in ("source_sha256", "olean_sha256")}, setup
    trace = json.loads(obj.with_suffix(".trace").read_bytes())
    assert not trace["synthetic"]
    assert trace["inputs"] and any(name == str(source) for name, _ in trace["inputs"])
    cached = [p for p in trace["outputs"]["o"] if p.endswith(".olean")]
    assert len(cached) == 1
    cache_root = Path.home() / ".elan/toolchains/leanprover--lean4---v4.35.0/lake/cache/artifacts"
    cache = cache_root / cached[0]
    assert cache.samefile(obj) or sha(cache) == sha(obj)
    assert module in job["job"]["modules"]
    assert re.search(r"(?:Built|Replayed) " + re.escape(module) + r"(?:\s|$)", log)
    return {"source_sha256": sha(source), "olean_sha256": sha(obj)}, setup


whole_receipt, setup_path = checked_module(whole)
whole_src = paths(whole)[0].read_text()
assert "theorem physical : PhysicalClassification level96 :=" in whole_src
assert "physical_classification (s := level96) (by decide) templates inputs" in whole_src
assert "← Lean.collectAxioms ``physical do" in whole_src
assert "unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError" in whole_src
source_imports = re.findall(r"^public import (\S+)$", whole_src, re.M)
expected = [prefix + "Range96From" + str(a) for a in range(0, 261120, 20480)] + [
    prefix + "Adapter96From" + str(a) for a in range(0, 5631, 384)]
assert source_imports == expected and len(expected) == 28
last = paths(prefix + "Range96From245760")[0].read_text()
assert "theorem all_originals (n : Nat) (hlo : 245760 ≤ n) (hhi : n < 261120) : Classified level96 n" in last
assert "← Lean.collectAxioms ``all_originals do" in last
table = "QatlibOpenQuestions.OpenQuestions.MUB6.TaoRefinedTables"
table_src, table_obj, _ = paths(table)
assert "def level96 : Level :=\n  ⟨96, 8160, 6270, 5631," in table_src.read_text()
assert 8160 * 32 == 261120

setup = json.loads(setup_path.read_bytes())["importArts"]


def imported(module):
    found, = [r / p for group in setup[module] for p in group if p.endswith(".olean")]
    obj = paths(module)[1]
    if obj.exists():
        assert found.samefile(obj) or sha(found) == sha(obj), module
    else:
        trace = json.loads(obj.with_suffix(".trace").read_bytes())
        assert found.name in trace["outputs"]["o"], module
    return found


receipt = {
    "source_commit": job["source_commit"],
    "source_archive_sha256": job["source_archive_sha256"],
    "toolchain": (r / "lean-toolchain").read_text().strip(),
    "pins": job["pins"],
    "theorem": "QatlibOpenQuestions.MUB6.TaoRefined.All96.physical",
    "statement": "PhysicalClassification level96",
    "candidates": [0, 261120],
    "templates": [0, 5631],
    "axiom_whitelist_enforced_by_module": ["propext", "Classical.choice", "Quot.sound"],
    "module": whole_receipt,
    "physical_table": {"source_sha256": sha(table_src), "olean_sha256": sha(imported(table)),
                       "imported_from_lake_cache": not table_obj.exists()},
    "actual_direct_imports": {},
}
for module in source_imports:
    proof, _ = checked_module(module)
    assert sha(imported(module)) == proof["olean_sha256"]
    receipt["actual_direct_imports"][module] = proof

out = notes / "m96-complete-physical.json"
payload = json.dumps(receipt, indent=2) + "\n"
if out.exists():
    assert out.read_text() == payload
else:
    out.write_text(payload)
print(receipt["theorem"], receipt["module"]["olean_sha256"], len(receipt["actual_direct_imports"]))
