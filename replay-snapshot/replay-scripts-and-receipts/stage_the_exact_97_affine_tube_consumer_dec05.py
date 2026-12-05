"""Assemble the verified original Fourier fits into their common real tube theorem."""
import json
from pathlib import Path
import re
from time import sleep

from continue_proofs_dec03 import t,build

repo=t.parent/"mub6-fourier-sc175-20261204"
joint=t/"sc175-upper-four-source-joint-70cd56c9"
root=Path("QatlibOpenQuestions/OpenQuestions/MUB6")
pkg=".".join(root.parts)
result=root/"FourierTube/ReleasedAffine.lean"
generated=joint/"MUB6Joint/Mixed/Placed97FromRootChecks.lean"
source=generated.read_text()
begin=source.index("/-- Each explicit source proof")
end=source.index("/-- Actual SC175 placement",begin)
definitions=source[begin:end]
ids=[int(i) for i in re.findall(r'^  ⟨\((\d+),⟨FourierSeedReuse',definitions,re.M)]
manifest=json.loads((t/"mub6-current-97-after-original-roots/source-bindings.json").read_bytes())
assert ids==manifest["original_indices"] and len(ids)==97
imports=[f"public import {pkg}.FourierTube.Affine",f"public import {pkg}.FourierSeedEnclosures.Whole",
         *[f"public import {pkg}.FourierTube.Group{i:02}" for i in range(1,25)],
         "import Lean.Util.CollectAxioms"]
lean=f"""module

{chr(10).join(imports)}

/-!
# The released affine Fourier fits on their original atlas entries
oq_supports: mub6
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000

namespace QatlibOpenQuestions.MUB6.FourierTube.Released
open FourierSeedReuse

{definitions}
/-- The actual stored error, with the released normal budget, is bounded uniformly on every original Fourier affine ball. -/
theorem tube_at (i : Fin original.length) :
    let row := original.get i
    let s := row.entry.2.val
    ∀ (w : Fin 4 → ℝ), Real.sqrt (∑ k, w k^2) ≤ s.radius →
      ∀ (e : EuclideanSpace ℝ Index), ‖e‖ ≤ s.normal →
      ‖centerError s row.fit + (∑ k, w k • directionError s row.fit k) + e‖ ≤ 1/50 := by
  dsimp only
  intro w hw e he
  exact whole_tube _ _ (original.get i).accepted w hw e he

#print axioms same_entries
#print axioms tube_at
run_cmd do
  for decl in #[``same_entries, ``tube_at] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{{decl}} uses {{ax}}"

end QatlibOpenQuestions.MUB6.FourierTube.Released
"""
staged=t/"mub6-current-97-after-original-roots/AffineTubeConsumer.lean"
staged.write_text(lean)
required="published-fourier-fit-originals-21-24"
log,mark=(t/(required+ext) for ext in (".log",".exit"))
while not (log.is_file() and mark.is_file() and mark.stat().st_mtime_ns>=log.stat().st_mtime_ns):
    sleep(30)
assert mark.read_text().strip()=="0",log
p=repo/result
if p.is_file():
    assert p.read_text()==lean
else:
    p.write_text(lean)
mod=".".join(result.with_suffix("").parts)
build("published-fourier-97-source-affine-tubes-in-the-original-order",repo,[mod],6)
