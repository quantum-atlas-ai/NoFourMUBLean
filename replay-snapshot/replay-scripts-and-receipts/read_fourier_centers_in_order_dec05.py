"""Continue the 97 exact physical centers only after the first new group passes."""
from hashlib import sha256
import json
from pathlib import Path
import re
from time import sleep

from continue_proofs_dec03 import t, build

project=t/"oq-mub6-70cd56c9"
data=t/"all-97-original-fourier-center-inputs-dec05.json"
base=Path("QatlibOpenQuestions/OpenQuestions/MUB6")
prefix=".".join(base.parts)+".FourierPhysicalCenters"
auditdir=t/"verified-97-physical-center-groups"
auditdir.mkdir(exist_ok=True)

def awaited(job):
    log,mark=(t/(job+ext) for ext in (".log",".exit"))
    while not (log.is_file() and mark.is_file() and mark.stat().st_mtime_ns>=log.stat().st_mtime_ns):
        sleep(25)
    if mark.read_text().strip()!="0":
        raise RuntimeError(f"{job} requires repair, see {log}")

def json_file(p):
    return json.loads(p.read_bytes())

def digest(p):
    return sha256(p.read_bytes()).hexdigest()

def audit(group, all_input, ids):
    name=f"Group{group:02}"
    rel=base/"FourierPhysicalCenters"/name
    out=project/".lake/build/lib/lean"/rel.with_suffix(".olean")
    source=project/rel.with_suffix(".lean")
    trace=json_file(out.with_suffix(".trace"))
    assert not trace["synthetic"] and any(Path(a)==source for a,_ in trace["inputs"])
    setup=json_file(project/".lake/build/ir"/rel.with_suffix(".setup.json"))["importArts"]
    axioms=" ".join(m["message"] for m in trace["log"])
    scope=f"QatlibOpenQuestions.MUB6.SeedAtlas.FourierCenters.{name}"
    checked={}
    for index in ids:
        record=base/"CenterAtlasBatch"/f"Record{index:04}"
        theorem=f"{scope}.center{index}"
        m=re.search(rf"'{re.escape(theorem)}' depends on axioms:\s*\[([^\]]*)\]",axioms)
        assert m,theorem
        used=[x.strip() for x in m[1].split(",") if x.strip()]
        assert set(used)<={"propext","Classical.choice","Quot.sound"}
        assert digest(project/record.with_suffix(".lean"))==all_input[str(index)]["lean_sha256"]
        record_obj=Path(setup[".".join(record.parts)][0][0])
        record_trace=json_file(project/".lake/build/lib/lean"/record.with_suffix(".trace"))
        assert record_trace["outputs"]["o"][0]==record_obj.name
        checked[str(index)]={"theorem":theorem,"axioms":used,
                            **all_input[str(index)],"imported_olean_sha256":digest(record_obj)}
    manifest=json_file(project/"lake-manifest.json")
    lib,=[d["rev"] for d in manifest["packages"] if d["name"]=="Qatlib"]
    assert lib=="70cd56c9acc34b252bae8bc44fa8ed7329d655c2"
    result={"qatlib_revision":lib,"lean_toolchain":(project/"lean-toolchain").read_text().strip(),
            "physical_centers":checked,"source_sha256":digest(source),"olean_sha256":digest(out)}
    (auditdir/(name+".json")).write_text(json.dumps(result,indent=2)+"\n")
    print(name,ids,flush=True)

awaited("published-fourier-center-completions-01")
records=json_file(data)
ids=list(map(int,records))
assert len(set(ids))==97
audit(1,records,ids[4:8])
for group in [0,*range(2,25)]:
    build(f"published-fourier-center-completions-{group:02}",project,[f"{prefix}.Group{group:02}"],6)
    audit(group,records,ids[group*4:group*4+4])
