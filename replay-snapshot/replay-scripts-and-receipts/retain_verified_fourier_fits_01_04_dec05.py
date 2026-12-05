"""Record audited whole-tube coefficient checks at the original Fourier indices."""
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys

from continue_proofs_dec03 import t

project=t.parent/"mub6-fourier-sc175-20261204"
source=t/"mub6-current-97-after-original-roots/source-bindings.json"
stage=json.loads(source.read_bytes())
notes=project/"pursuits/mub6/notes"
base=Path("QatlibOpenQuestions/OpenQuestions/MUB6")
fixed="70cd56c9acc34b252bae8bc44fa8ed7329d655c2"
obj=project/".lake/build/lib/lean"
ir=project/".lake/build/ir"
logs=(t/"published-fourier-fit-originals-01-04.log").read_text()

def digest(path): return sha256(path.read_bytes()).hexdigest()
def get(path): return json.loads(path.read_bytes())

revision,=[p["rev"] for p in get(project/"lake-manifest.json")["packages"] if p["name"]=="Qatlib"]
assert revision==fixed==subprocess.check_output(
    ["git","-C",project/".lake/packages/Qatlib","rev-parse","HEAD"],text=True).strip()
receipt=notes/"fourier-tube-01-04-kernel.json"
evidence={"qatlib_revision":fixed,"lean_toolchain":(project/"lean-toolchain").read_text().strip(),
          "scope":"Original rational Fourier fits. The checked total includes the published normal error and implies the uniform real residual bound via whole_tube.",
          "groups":{}}
if receipt.is_file():
    assert get(receipt)["qatlib_revision"]==fixed
    evidence["groups"]=get(receipt)["groups"]
enclosures=get(notes/"fourier-original-enclosures-01-04-kernel.json")["groups"]
for g in sys.argv[1:]:
    name=f"Group{int(g):02}"
    rel=base/"FourierTube"/name
    stem=rel.with_suffix(".lean")
    assert "Built "+".".join(rel.parts)+" " in logs
    assert digest(project/stem)==stage["sources"][stem.as_posix()]
    artifact=obj/rel.with_suffix(".olean")
    trace=artifact.with_suffix(".trace")
    audit=get(trace)
    assert not audit["synthetic"] and any(a==str(project/stem) for a,_ in audit["inputs"])
    setup=get(ir/rel.with_suffix(".setup.json"))["importArts"]
    enclosure_module=base/"FourierSeedEnclosures"/name
    dep=Path(setup[".".join(enclosure_module.parts)][0][0])
    assert dep.name==get(obj/enclosure_module.with_suffix(".trace"))["outputs"]["o"][0]
    assert digest(dep)==enclosures[name]["olean_sha256"]
    checks={}
    for i in enclosures[name]["indices"]:
        decl=f"QatlibOpenQuestions.MUB6.FourierTube.{name}.valid{i}"
        match=re.search(rf"'{re.escape(decl)}' depends on axioms:\s*\[([^\]]*)\]",
                        " ".join(x["message"] for x in audit["log"]))
        assert match,decl
        axioms=[s.strip() for s in match[1].split(",")]
        assert set(axioms)=={"propext","Classical.choice","Quot.sound"}
        checks[str(i)]={"declaration":decl,"axioms":axioms}
    evidence["groups"][name]={"source_sha256":digest(project/stem),"olean_sha256":digest(artifact),
                              "trace_sha256":digest(trace),"actual_enclosure_olean_sha256":digest(dep),
                              "checks":checks}
receipt.write_text(json.dumps(evidence,indent=2)+"\n")
print([(name,len(v["checks"])) for name,v in sorted(evidence["groups"].items())])
