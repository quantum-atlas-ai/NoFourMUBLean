module

import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFirstTangent
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

open Metric QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center.Seed0 FirstTangent

example (h v : Space) (hh : h∈closedBall (rationalPoint horizontalCenter) horizontal.ε)
    (hv : v∈closedBall (rationalPoint verticalCenter) vertical.ε) :
    magnitude (tangent (ForcedCompletion.Seed0.actualH h v)-sourceFrame)≤1/4000 :=
  true_tangent_error h v hh hv

run_cmd
  for n in #[``source_tangent_binding,``source_tangent_gap,``source_residual_bound,``jac_frame,
      ``proposal_binding,``true_tangent_error] do
    for ax in (← Lean.collectAxioms n) do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom in the physical tangent frame {n}: {ax}"
#print axioms true_tangent_error
