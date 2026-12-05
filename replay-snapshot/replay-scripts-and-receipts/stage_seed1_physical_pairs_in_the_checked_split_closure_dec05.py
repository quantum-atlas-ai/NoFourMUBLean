"""Use the original arithmetic graph modules without loading continuous geometry for each pair."""
from hashlib import sha256
import json
from pathlib import Path
import re
from shutil import copy2

from continue_proofs_dec03 import build,t

original=t/"sc175-factored-release"/"kernel_atlas/lean"
arithmetic=t/"sc175-pure-edge-arithmetic"
geometry=t/"sc175-upper-shared-geometry"
source=Path("KernelAtlas/Seed1Check")
stem="KernelAtlas.Seed1Check"
prefix=stem+".PhysicalPairs"
rank=stem+".PhysicalColor"
imports={}
def copy(from_path,to_path):
    to_path.parent.mkdir(exist_ok=True,parents=True)
    if to_path.exists():
        assert to_path.read_bytes()==from_path.read_bytes(),to_path
    else:
        copy2(from_path,to_path)
    imports[str(to_path.relative_to(t))]=sha256(from_path.read_bytes()).hexdigest()
part=Path("KernelAtlas/X/SC175/UpperPairs/Decision.lean")
decision=(original/part).read_text().replace(
    "open Hadamard6 NoFourMUBs NoFourMUBs.StageC NoFourMUBs.KernelAtlas","open NoFourMUBs.KernelAtlas")
assert decision==(arithmetic/part).read_text()
for folder in ("PhysicalPairs","PhysicalColor"):
    for file in sorted((original/source/folder).rglob("*.lean")):
        if file.name!="Stage.lean":
            copy(file,arithmetic/file.relative_to(original))
copy(original/source/"PhysicalPairs/Stage.lean",geometry/"kernel_atlas/lean"/source/"PhysicalPairs/Stage.lean")

def extend(project,roots,globs):
    cfg=project/"lakefile.toml"
    text=cfg.read_text()
    for property,entries in (("roots",roots),("globs",globs)):
        match=re.search(rf'^{property} = (\[[^\n]*\])$',text,re.M)
        assert match,project
        values=json.loads(match[1])
        expanded=list(dict.fromkeys(values+entries))
        text=text[:match.start(1)]+json.dumps(expanded)+text[match.end(1):]
    if cfg.read_text()!=text:
        cfg.write_text(text)

extend(arithmetic,[prefix+".Input",prefix+".OrderedRows",
                    prefix+".Rows",rank],
                   [prefix+".Input",prefix+".OrderedRows",prefix+".Rows.*",rank+".*"])
extend(geometry,[prefix+".Stage"],[prefix+".Stage"])
snapshot={"scope":"Identical published labelled-pair, rank, and consumer sources, staged in the existing disjoint arithmetic and geometry package owners.",
          "pure_decision_sha256":sha256((arithmetic/part).read_bytes()).hexdigest(),
          "source_sha256":imports}
(t/"seed1-graph-disjoint-physical-source-bindings.json").write_text(json.dumps(snapshot,indent=2)+"\n")
print("Staged",len(imports),"unchanged source modules in their split checkers.",flush=True)
build("seed1-physical-pairs-light-row782",arithmetic,[prefix+".Rows.Row782"],4)
build("seed1-physical-pairs-light-row000",arithmetic,[prefix+".Rows.Row000"],4)
build("seed1-ranked-physical-graph-light-six",arithmetic,[rank+".Six"],4)
for lo in reversed(range(0,783,24)):
    build(f"seed1-physical-pairs-light-block{lo:03}",arithmetic,[prefix+f".Rows.Block{lo:03}"],4)
build("seed1-stagec-consumes-the-split-physical-graph",geometry,[prefix+".Stage"],8)
