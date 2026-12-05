module

import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasProjectedVariation
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

open Matrix Metric QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center.Seed0 ExactCenterGram

example (h v : Space) (hh : h∈closedBall (rationalPoint horizontalCenter) horizontal.ε)
    (hv : v∈closedBall (rationalPoint verticalCenter) vertical.ε) (y : NormalGram.K→ℝ) :
    NormalGram.Seed0.length (NormalGram.Seed0.canonicalLeft (normalJac (ForcedCompletion.Seed0.actualH h v))*ᵥy) ≤
      (8/5)*NormalGram.Seed0.length y := physical_inverse_norm h v hh hv y

run_cmd
  for n in #[``NormalGram.Seed0.reference_ldl,``NormalGram.Seed0.reference_pos,``NormalGram.Seed0.inverse_norm,
      ``in_source_jacobian_box,``physical_inverse_norm,``pack_length,``projected_second,``projected_third,
      ``relaxed_wholeball_passes] do
    for ax in (← Lean.collectAxioms n) do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in the physical Gram derivative {n}"
#print axioms projected_third
