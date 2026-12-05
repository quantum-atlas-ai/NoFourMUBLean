"""Construct a bounded kernel replay at the original SC175 hint-list statement."""
from pathlib import Path
import ast
import itertools
import json
import re
import sys

from compose_seed_children import transform

here=Path(__file__).resolve().parent
record=json.loads(Path(sys.argv[1]).read_bytes())
a,b=record["cell"]
source=(here/"snapshot/generators/export_seed0_native_hints_recursive.py").read_text()
tree=ast.parse(source)
function=next(n for n in tree.body if isinstance(n,ast.FunctionDef) and n.name=="lean_slab_parts")
# The bundled generator is pinned by the already verified handover manifest.
lib={"itertools":itertools}
exec(compile(ast.Module(body=[function],type_ignores=[]),"<pinned handover generator>","exec"),lib)
parts={tuple(map(int,k.split(","))):v for k,v in record["children"].items()}
body=lib["lean_slab_parts"](a,b,record["words"],record["cuts"],parts)
body=transform(body)
ns="NoFourMUBs.KernelAtlas.X.SC175"
proofns=f"Replay{a:02}_{b:02}"
body=body.replace(f"MUB6Joint.Seed0Native.Slab{a:02}_{b:02}",ns+"."+proofns)
body=body.replace("import MUB6Joint.HintOwners\nimport MUB6Joint.HintTangentData",
                  "import KernelAtlas.X.SC175.L2Data\nimport KernelAtlas.Pack")
body=body.replace("MUB6Joint.HintSteps","KernelAtlas.X.SC175.ReplaySteps")
body=body.replace("NoFourMUBs.KernelAtlas.Seed0Check",ns)
body=body.replace("MUB6Joint.HintOwners.hinted","(leafLH labs2 labT2 408)")
assert "MUB6Joint" not in body and "Seed0" not in body
cell=(here/f"sc175-split/Subslabs/Cell{a:02}_{b:02}.lean").read_text()
original=next(line for line in cell.splitlines() if line.startswith(f"noncomputable def hs_{a}_{b} "))
statement=next(line for line in cell.splitlines() if line.startswith(f"theorem sub2_{a}_{b} "))
header,oldproof=statement.split(" := by ")
assert oldproof=="decide +kernel"
body+=f"""
namespace {ns}
open NoFourMUBs.KernelAtlas

{original}

/-- The explicit suffixes concatenate to the exact original packed hint stream. -/
private theorem original_{a}_{b} : hs_{a}_{b} = {proofns}.hints := by decide +kernel

{header} := by
  rw [original_{a}_{b}]
  exact {proofns}.checked

#print axioms sub2_{a}_{b}
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_{a}_{b} do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {{ax}}"
end {ns}
"""
dest=Path(sys.argv[2]);dest.parent.mkdir(parents=True,exist_ok=True);dest.write_text(body)
