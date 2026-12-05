module

import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFullStrictSeed
import Lean.Util.CollectAxioms
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true

open QatlibOpenQuestions.MUB6.SeedAtlas.Affine
open QatlibOpenQuestions.MUB6.SeedAtlas.Affine.Seed0
open QatlibOpenQuestions.MUB6.SeedAtlas.Neighborhood.Seed0

/-- The original radius and all four free source coordinates feed the strictness
part of the per-seed enclosure contract. -/
example (w : Fin 4 → ℝ) (hw : Real.sqrt (∑ j, w j^2) ≤ (originalRadius:ℝ)) :
    0 < strictR (sourcePhase w) :=
  lt_trans (by norm_num : (0:ℝ)<19) (full_source_ellipsoid w hw)

run_cmd
  for n in #[``Form.mul_mem,``phase_forms_mem,``strictExpr_real,``full_source_cube,``full_source_ellipsoid] do
    for ax in (← Lean.collectAxioms n) do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in the full first seed strictness proof {n}"

#print axioms full_source_ellipsoid
