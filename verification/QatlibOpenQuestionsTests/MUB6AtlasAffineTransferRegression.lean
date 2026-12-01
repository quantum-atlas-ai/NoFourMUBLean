module

import QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer
import Lean.Util.CollectAxioms

/-! # Kernel regression for the cap from seed 0 to seed 11. -/

open QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer

example (z : Fin 5 → ℝ) (hunit : ∑ i, (z i)^2 = 2) (h1 : z 4 = 1)
    (hcap : 0 ≤ ∑ i, (FirstCap.normal i : ℝ) * z i) :
    (∑ r, (∑ i, (FirstCap.targetMap r i : ℝ) * z i)^2) < 1 :=
  FirstCap.maps_inside z hunit h1 hcap

run_cmd do
  let permitted := [``propext, ``Classical.choice, ``Quot.sound]
  for theoremName in [``FirstCap.check, ``FirstCap.frame_eq, ``FirstCap.maps_inside, ``FirstCap.maps_unit_cap,
      ``interpolate_inside] do
    for axiomName in (← Lean.collectAxioms theoremName) do
      unless axiomName ∈ permitted do
        throwError "{theoremName} uses {axiomName}"
