"""Read back the ordinary source enclosures for the first sixteen rows beyond Group00."""
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess

from continue_proofs_dec03 import t

project=t.parent/"mub6-fourier-sc175-20261204"
proof=project/"pursuits/mub6/notes"
stage=t/"mub6-current-97-after-original-roots"
data=json.loads((stage/"source-bindings.json").read_bytes())
family=Path("QatlibOpenQuestions/OpenQuestions/MUB6/FourierSeedEnclosures")
provider=Path("QatlibOpenQuestions/OpenQuestions/MUB6/FourierSeedReuse")
objects=project/".lake/build/lib/lean"
setup=project/".lake/build/ir"
log=(t/"published-fourier-fit-originals-01-04.log").read_text()
report={}

def digest(path):
    return sha256(path.read_bytes()).hexdigest()

def read(path):
    return json.loads(path.read_bytes())

for g in range(1,5):
    name=f"Group{g:02}"
    rel=family/name
    mod=".".join(rel.parts)
    assert f"Built {mod} " in log
    source=rel.with_suffix(".lean")
    assert digest(project/source)==data["sources"][source.as_posix()]
    oat=objects/rel.with_suffix(".olean")
    trace=read(oat.with_suffix(".trace"))
    assert not trace["synthetic"] and any(Path(a)==project/source for a,_ in trace["inputs"])
    msg=" ".join(row["message"] for row in trace["log"])
    centers=f"QatlibOpenQuestions.MUB6.FourierSeedReuse.{name}.centers"
    match=re.search(rf"'{re.escape(centers)}' depends on axioms:\s*\[([^\]]*)\]",msg)
    assert match
    axioms=[i.strip() for i in match[1].split(",")]
    assert set(axioms)=={"propext","Classical.choice","Quot.sound"}
    ids=data["original_indices"][g*4:g*4+4]
    for i in ids:
        assert f"``seed{i}_checked" in (project/source).read_text()
    imported=read(setup/rel.with_suffix(".setup.json"))["importArts"][".".join(provider.parts)]
    dep=Path(imported[0][0])
    assert dep.name==read(objects/provider.with_suffix(".trace"))["outputs"]["o"][0]
    report[name]={"indices":ids,"theorem":centers,"axioms":axioms,
           "source_sha256":digest(project/source),"olean_sha256":digest(oat),"trace_sha256":digest(oat.with_suffix(".trace")),
           "actual_enclosure_checker_olean_sha256":digest(dep)}
version,=[p["rev"] for p in read(project/"lake-manifest.json")["packages"] if p["name"]=="Qatlib"]
assert subprocess.check_output(["git","-C",project/".lake/packages/Qatlib","rev-parse","HEAD"],text=True).strip()==version
docs={"qatlib_revision":version,"lean_toolchain":(project/"lean-toolchain").read_text().strip(),
      "scope":"The next sixteen original rational phase enclosures pass the Gram and both rational pi endpoint tests. The real projected center bounds and each checked entry are axiom audited.",
      "groups":report}
(proof/"fourier-original-enclosures-01-04-kernel.json").write_text(json.dumps(docs,indent=2)+"\n")
print(sum(len(g["indices"]) for g in report.values()),"original non-pilot Fourier enclosures")
