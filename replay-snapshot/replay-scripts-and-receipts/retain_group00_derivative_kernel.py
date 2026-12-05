"""Retain the verified, standalone derivative estimates and their exact Lean artifacts."""
from hashlib import sha256
import json
from pathlib import Path
import re
import sys

n = Path(sys.argv[1])
t = Path(__file__).resolve().parent
work = t/"group00-geometry-qa"
joint = n/"pursuits/mub6/formalization/joint"
notes = n/"pursuits/mub6/notes"
package = Path("MUB6Joint/PilotBox")
lean = work/".lake/build/lib/lean"
expected = {
    "JacobianTaylor": ("ray_bound",),
    "SmallTaylor": ("bound",),
    "QuadraticJetMajorant": ("fifth",),
    "QuadraticRayJacobian": ("third_formula", "third_bound", "ray_defect"),
    "SpectralFactor": ("certified_norm",),
}
runs = ["group00-direct-quad-ray-analytic-bounds", "group00-projected-spectral-factor-kernel"]
whitelist = ["propext", "Classical.choice", "Quot.sound"]

def digest(path):
    return sha256(path.read_bytes()).hexdigest()

for key in runs:
    log = t/(key+".log")
    mark = t/(key+".exit")
    assert mark.stat().st_mtime >= log.stat().st_mtime and mark.read_text().strip()=="0", key
    assert re.search(r"Build completed successfully \(\d+ jobs?\)", log.read_text()), key

modules = {}
for mod, names in expected.items():
    rel = package/(mod+".lean")
    source = work/rel
    trace = json.loads((lean/rel.with_suffix(".trace")).read_bytes())
    obj = lean/rel.with_suffix(".olean")
    assert not trace["synthetic"] and any(Path(path) == source for path, _ in trace["inputs"]), mod
    outputs = trace["outputs"]["o"]
    item = next(path for path in outputs if path.endswith(".olean"))
    cache = Path.home()/".elan/toolchains/leanprover--lean4---v4.35.0/lake/cache/artifacts"/item
    assert digest(cache) == digest(obj), mod
    deps = {}
    for imp in re.findall(r"^import (QatlibOpenQuestions\.[\w.]+|MUB6Joint\.[\w.]+)$", source.read_text(), re.M):
        dep = Path(*imp.split(".")).with_suffix(".lean")
        canonical = (joint if imp.startswith("MUB6Joint.") else n)/dep
        if dep.parent==package and dep.stem in expected:
            canonical = work/dep
        assert (work/dep).read_bytes() == canonical.read_bytes(), imp
        deps[imp] = digest(work/dep)
    qualified = f"MUB6Joint.PilotBox.{mod}"
    audits = {}
    full_log = "\n".join(m["message"] for m in trace["log"])
    for label in names:
        target = f"{qualified}.{label}"
        if result := re.search(re.escape(f"'{target}' depends on axioms:")+r"\s*\[([^\]]+)\]", full_log):
            assert set(re.findall(r"[\w.]+", result[1])) == set(whitelist), target
            audits[target] = whitelist
        else:
            assert mod == "QuadraticRayJacobian" and label in ("third_formula", "third_bound"), target
            assert f"``{label}" in source.read_text() and "Lean.collectAxioms" in source.read_text()
            audits[target] = {"upper_bound": whitelist, "method": "in-module Lean.collectAxioms"}
    modules[qualified] = {
        "source_sha256": digest(source),
        "olean_sha256": digest(obj),
        "source_imports": deps,
        "axiom_checks": audits,
    }

for mod in expected:
    path = package/(mod+".lean")
    new = joint/path
    payload = (work/path).read_bytes()
    if new.exists():
        assert new.read_bytes()==payload,path
    else:
        with new.open("xb") as out:
            out.write(payload)

record = {
    "scope": "Generic analytic estimates for projected Gram derivatives along a quadratic predictor, and the exact positive-semidefinite complement bound used for midpoint operator norms. The per-seed whole-ball bounds require separate physical tensor inputs.",
    "toolchain": (work/"lean-toolchain").read_text().strip(),
    "modules": modules,
}
with (notes/"fourier-group00-derivative-kernel.json").open("x") as out:
    json.dump(record, out, ensure_ascii=False, indent=2)
    out.write("\n")
print("\n".join(modules))
