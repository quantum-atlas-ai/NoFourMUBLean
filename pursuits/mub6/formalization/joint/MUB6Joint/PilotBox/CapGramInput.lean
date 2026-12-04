import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasCapBounds
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Abel
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.CapGramInput
open QatlibOpenQuestions.MUB6.SeedAtlas

/-- A published Gram estimate sends the true normalized output into the open
unit ball whenever the difference from its affine predictor fits the budget.
The output dimension can be four target coordinates or all phase entries. -/
theorem inside {m : ℕ} (cap : Cap) (normal : Fin 5 → ℚ)
    (same : normal =
      ![(cap.a : ℚ), (cap.b : ℚ), (cap.c : ℚ), (cap.d : ℚ), -(cap.num : ℚ) / cap.den])
    (predictor : Fin m → Fin 5 → ℚ) (budget : ℚ) (positive : 0 < budget)
    (checked : ∀ (z : Fin 5 → ℝ), ∑ i, (z i)^2 = 2 → z 4 = 1 →
      0 ≤ ∑ i, (normal i : ℝ) * z i → ∀ δ : Fin m → ℝ,
      ∑ j, (δ j)^2 < 1 →
      ∑ j, ((∑ i, (predictor j i : ℝ) * z i) + (budget : ℝ) * δ j)^2 < 1)
    {r : ℝ} (hr : 0 < r) (hd : 0 < cap.den) {w : Fin 4 → ℝ}
    (hsphere : ∑ i, (w i)^2 = r^2) (hit : cap.Hits r w)
    (actual : Fin m → ℝ)
    (residual : let z : Fin 5 → ℝ := Fin.snoc (fun i : Fin 4 => w i / r) 1
      ∑ j, (actual j - ∑ i, (predictor j i : ℝ) * z i)^2 < (budget : ℝ)^2) :
    ∑ j, (actual j)^2 < 1 := by
  let z : Fin 5 → ℝ := Fin.snoc (fun i : Fin 4 => w i / r) 1
  obtain ⟨unit, last, side⟩ := cap.normalized_hit hr hd hsphere hit
  have hcap : 0 ≤ ∑ i, (normal i : ℝ) * z i := by
    rw [same]
    exact side
  have hb : (0 : ℝ) < budget := (Rat.cast_pos (K := ℝ)).mpr positive
  let delta (j : Fin m) := (actual j - ∑ i, (predictor j i : ℝ) * z i) / (budget : ℝ)
  have small : ∑ j, (delta j)^2 < 1 := by
    simp only [delta, div_pow, ← Finset.sum_div]
    rw [div_lt_one (sq_pos_of_pos hb)]
    exact residual
  have physical (j : Fin m) :
      (∑ i, (predictor j i : ℝ) * z i) + (budget : ℝ) * delta j = actual j := by
    simp only [delta]
    rw [mul_comm (budget : ℝ), div_mul_cancel₀ _ hb.ne']
    abel
  simpa only [physical] using checked z unit last hcap delta small

#print axioms inside
run_cmd do
  for ax in ← Lean.collectAxioms ``inside do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.CapGramInput
