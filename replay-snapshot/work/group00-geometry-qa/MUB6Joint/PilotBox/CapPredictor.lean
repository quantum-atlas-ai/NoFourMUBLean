import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.CapPredictor

open scoped RealInnerProductSpace

/-- A cap hit bounds the displacement from every nonnegative multiple of its unit normal. -/
theorem cap_dist_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u w : E} {r height a : ℝ} (unit : ‖u‖ = 1) (sphere : ‖w‖ = r)
    (ha : 0 ≤ a) (hit : height ≤ ⟪u, w⟫_ℝ) :
    ‖w - a • u‖ ^ 2 ≤ r ^ 2 + a ^ 2 - 2 * a * height := by
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha,
    unit, mul_one, sphere, real_inner_smul_right, real_inner_comm u w]
  linarith only [mul_le_mul_of_nonneg_left hit ha]

section Normed

variable {E F Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The affine part of a projected quadratic chart expanded at a cap anchor. -/
noncomputable def affine (q : F) (L : E →L[ℝ] F) (H : E →L[ℝ] E →L[ℝ] F)
    (anchor p : E) : F :=
  q + L p + H anchor p - (1 / 2 : ℝ) • H anchor anchor

/-- The difference at a cap anchor is exactly the quadratic increment plus the
normal correction after its projection into the target frame. -/
theorem shift_error (q : F) (L : E →L[ℝ] F) (H : E →L[ℝ] E →L[ℝ] F)
    (C : Z →L[ℝ] F) (symm : ∀ x y, H x y = H y x) (p anchor : E) (z : Z) :
    q + L p + (1 / 2 : ℝ) • H p p + C z - affine q L H anchor p =
      (1 / 2 : ℝ) • H (p - anchor) (p - anchor) + C z := by
  unfold affine
  simp only [map_sub, ContinuousLinearMap.sub_apply]
  rw [symm p anchor]
  module

/-- Bound the error of the shifted affine predictor using the actual output-weighted
normal correction and the squared cap displacement. -/
theorem shift_bound (q : F) (L : E →L[ℝ] F) (H : E →L[ℝ] E →L[ℝ] F)
    (C : Z →L[ℝ] F) (symm : ∀ x y, H x y = H y x) (p anchor : E) (z : Z)
    {delta2 op normal : ℝ} (hdelta : ‖p - anchor‖ ^ 2 ≤ delta2) (hop : ‖H‖ ≤ op)
    (hnormal : ‖C z‖ ≤ normal) :
    ‖q + L p + (1 / 2 : ℝ) • H p p + C z - affine q L H anchor p‖ ≤
      op * delta2 / 2 + normal := by
  rw [shift_error q L H C symm]
  apply (norm_add_le _ _).trans
  have op0 : 0 ≤ op := (norm_nonneg H).trans hop
  have hquad : ‖H (p - anchor) (p - anchor)‖ ≤ op * delta2 := by
    calc
      _ ≤ ‖H‖ * ‖p - anchor‖ * ‖p - anchor‖ := H.le_opNorm₂ _ _
      _ = ‖H‖ * ‖p - anchor‖ ^ 2 := by rw [pow_two, mul_assoc]
      _ ≤ op * delta2 := by
        exact (mul_le_mul_of_nonneg_right hop (sq_nonneg _)).trans
          (mul_le_mul_of_nonneg_left hdelta op0)
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  linarith only [hquad, hnormal]

end Normed

#print axioms cap_dist_sq
#print axioms shift_bound
run_cmd do
  for decl in [``cap_dist_sq, ``shift_error, ``shift_bound] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.CapPredictor
