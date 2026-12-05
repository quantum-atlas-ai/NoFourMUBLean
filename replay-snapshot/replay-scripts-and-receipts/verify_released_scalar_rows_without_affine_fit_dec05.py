"""Audit completed source scalar groups without waiting for the independent affine fits."""
from hashlib import sha256
import json
from pathlib import Path
import re
from time import sleep

from assemble_actual_sc175_upper_join import JOINT, NEW, put
from continue_97_after_exact_roots_dec05 import pending
from continue_proofs_dec03 import build, t

prefix = "MUB6Joint.Mixed.ScalarRows"
source_prefix = "QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures"
allowed = {"propext", "Classical.choice", "Quot.sound"}

def read(path):
    return json.loads(path.read_bytes())

def digest(path):
    return sha256(path.read_bytes()).hexdigest()

def artifact_name(trace):
    assert trace["outputs"]["o"]
    return trace["outputs"]["o"][0]

def module_path(module):
    return Path(*module.split("."))

def path_at(project, module, kind, ext):
    return (project / ".lake/build" / kind / module_path(module)).with_suffix(ext)

def verify(group, indices):
    name = f"Group{group:02}"
    mod = f"{prefix}.{name}"
    dependency = f"{source_prefix}.{name}"
    source = JOINT / module_path(mod).with_suffix(".lean")
    while not source.is_file():
        sleep(30)
    build(f"published-fourier-source-scalar-group-{group:02}",JOINT,[mod],4)
    obj = path_at(JOINT, mod, "lib/lean", ".olean")
    trace = read(obj.with_suffix(".trace"))
    assert not trace["synthetic"]
    assert any(Path(a) == source for a, _ in trace["inputs"])
    setup = read(path_at(JOINT, mod, "ir", ".setup.json"))["importArts"]
    imported = Path(setup[dependency][0][0])
    dep_trace = read(path_at(NEW, dependency, "lib/lean", ".trace"))
    assert imported.name == artifact_name(dep_trace)
    src_dep = NEW / module_path(dependency).with_suffix(".lean")
    report = {"source_sha256":digest(source),"olean_sha256":digest(obj),
              "enclosure_source_sha256":digest(src_dep),"enclosure_actual_import_olean_sha256":digest(imported),
              "enclosures_restored_from_cache":dep_trace["synthetic"],"theorems":{}}
    lines = " ".join(m["message"] for m in trace["log"])
    for seed in indices:
        theorem = f"MUB6Joint.MixedFourier.Scalars.{name}.checked{seed}"
        m = re.search(rf"'{re.escape(theorem)}' depends on axioms:\s*\[([^\]]*)\]", lines)
        if m:
            axioms = [a.strip() for a in m[1].split(",") if a.strip()]
        else:
            assert f"'{theorem}' does not depend on any axioms" in lines
            axioms = []
        assert set(axioms) <= allowed
        report["theorems"][theorem] = axioms
    out = t/"fourier-97-original-scalar-replay"/f"verified-{name}.json"
    put(out,(json.dumps(report,indent=2)+"\n").encode())
    print(name,indices,"recognized published radius and budget",flush=True)

if __name__=="__main__":
    ids = read(pending/"source-bindings.json")["original_indices"]
    assert len(ids)==len(set(ids))==97
    for n in range(25):
        verify(n,ids[n*4:n*4+4])
