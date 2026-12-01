module

import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasExactCenterGram
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasCompletionGram
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

open Metric Matrix QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center.Seed0 ExactCenterGram

example : ∃ h v : Space, h ∈ closedBall (rationalPoint horizontalCenter) horizontal.ε ∧
    v ∈ closedBall (rationalPoint verticalCenter) vertical.ε ∧
    equations (rationalPoint horizontalTheta) h=0 ∧ equations (rationalPoint verticalTheta) v=0 ∧
    (let a := normalJac (ForcedCompletion.Seed0.actualH h v); ((aᵀ*a)⁻¹*aᵀ)*a=1) := by
  obtain ⟨h,v,hh,hv,e,f,full⟩ := exact_two_roots_normal_gram
  exact ⟨h,v,hh,hv,e,f,full.2.2⟩

run_cmd
  for n in #[``ForcedCompletion.solution_near,``ForcedCompletion.Seed0.actualD_near,
      ``ForcedCompletion.Seed0.all_entries,``ForcedCompletion.joined_gram,``ForcedCompletion.physical_orthogonal_completion,``physical_derivative,``exact_center_gram,``exact_two_roots_normal_gram] do
    for ax in (← Lean.collectAxioms n) do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in the exact first completion's Gram {n}"
#print axioms exact_two_roots_normal_gram
