module

import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasCenterOrientation
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

open QatlibOpenQuestions.MUB6.SeedSide
open QatlibOpenQuestions.MUB6.SeedAtlas.Center.Seed0
open QatlibOpenQuestions.MUB6.SeedAtlas.Orientation
open QatlibOpenQuestions.MUB6.SeedAtlas.Orientation.Seed0
open Metric

/-- Feed both original roots into the horizontal and transposed vertical completion blocks. -/
example : ∃ h v, (h ∈ closedBall (rationalPoint horizontalCenter) horizontal.ε ∧
    equations (rationalPoint horizontalTheta) h = 0 ∧
    (sideMatrix (phase h)).det ≠ 0 ∧ 0 < (signature (sideMatrix (phase h))).im) ∧
    (v ∈ closedBall (rationalPoint verticalCenter) vertical.ε ∧
    equations (rationalPoint verticalTheta) v = 0 ∧
    ((sideMatrix (phase v)).transpose).det ≠ 0 ∧ (signature (sideMatrix (phase v))).im < 0) := by
  obtain ⟨⟨h,hh,_⟩,⟨v,hv,_⟩⟩ := oriented_center_roots
  exact ⟨h,v,hh,hv.1,hv.2.1,vertical_completion_block_nonsingular _ hv.1,hv.2.2.2⟩

run_cmd
  for n in #[``indicator_mem, ``permanent_formula, ``signature_im, ``signature_interval, ``horizontal_signature_range, ``vertical_signature_range, ``horizontal_orientation,
      ``vertical_orientation, ``vertical_completion_block_nonsingular, ``oriented_center_roots] do
    for ax in (← Lean.collectAxioms n) do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in the original center orientation proof {n}"

#print axioms oriented_center_roots
