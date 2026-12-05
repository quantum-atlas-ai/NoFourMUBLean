import MUB6Joint.PilotBox.CapGramInput
import QatlibOpenQuestions.OpenQuestions.MUB6.Group00CornerBounds.Seed2346.Part00
import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2346.Tables
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FinCases
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.FirstOriginalCorner2346
open QatlibOpenQuestions.MUB6.SeedAtlas
open QatlibOpenQuestions.OpenQuestions.MUB6.Group00CornerBounds.Seed2346.Cap001.Target
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed2346

private def cap : Cap := caps 1

private theorem normal_eq :
    normal = ![(cap.a : ℚ), (cap.b : ℚ), (cap.c : ℚ), (cap.d : ℚ), -(cap.num : ℚ) / cap.den] := by
  funext j
  fin_cases j <;> decide +kernel

private theorem cap_den : 0 < cap.den := by decide +kernel

/-- The first T1 cap of seed 2346 takes any target coordinates with the certified
quadratic residual bound into the open target ball, in normalized target coordinates. -/
theorem target_inside {r : ℝ} (hr : 0 < r) {w : Fin 4 → ℝ}
    (hsphere : ∑ i, (w i) ^ 2 = r ^ 2) (hit : (caps 1).Hits r w)
    (actual : Fin 4 → ℝ)
    (hres : let z : Fin 5 → ℝ := Fin.snoc (fun i : Fin 4 => w i / r) 1
      ∑ j, (actual j - ∑ i, (predictor j i : ℝ) * z i) ^ 2 < (budget : ℝ) ^ 2) :
    ∑ j, actual j ^ 2 < 1 :=
  CapGramInput.inside cap normal normal_eq predictor budget (by decide +kernel) perturbed_inside
    hr cap_den hsphere hit actual hres

#print axioms target_inside
run_cmd do
  for ax in ← Lean.collectAxioms ``target_inside do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.FirstOriginalCorner2346
