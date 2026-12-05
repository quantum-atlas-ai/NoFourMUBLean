import KernelAtlas.Seed1Check.Precision96
import Lean.Util.CollectAxioms

/-! Exact comparison of all four published seed 1 radii with the checker bounds. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.Seed1Physical96
open NoFourMUBs.KernelAtlas

def rPublished : ℚ := (3602879701896397 : ℚ) / 36028797018963968
def nPublished : ℚ := (4991031574980313 : ℚ) / 576460752303423488
def colPublished : ℚ := (20907627861556472673165784105263 : ℚ) / 324518553658426726783156020576256
def fullPublished : ℚ := (4407694544816827839667643193979 : ℚ) / 40564819207303340847894502572032

private theorem castPiLo : (piLo : ℝ) ≤ Real.pi := by
  have := Real.pi_gt_d20
  unfold piLo
  push_cast
  norm_num at this ⊢
  linarith

private theorem cycleRadius_le (a B : ℚ) (nonneg : 0 ≤ B) (h : a ≤ B * (2 * piLo)) :
    (a : ℝ) / (2 * Real.pi) ≤ (B : ℝ) := by
  have lo : (a : ℝ) ≤ (B : ℝ) * (2 * (piLo : ℝ)) := by exact_mod_cast h
  apply (div_le_iff₀ (show (0 : ℝ) < 2 * Real.pi by positivity)).mpr
  exact lo.trans (mul_le_mul_of_nonneg_left (by linarith [castPiLo]) (Rat.cast_nonneg.mpr nonneg))

/-- The full-frame and column radii and both chart radii lie within their checked bounds. -/
theorem bounds :
    (rPublished : ℝ) / (2 * Real.pi) ≤ (tq2.rHbar : ℝ) ∧
    (nPublished : ℝ) / (2 * Real.pi) ≤ (tq2.nbar : ℝ) ∧
    (colPublished : ℝ) / (2 * Real.pi) ≤ (pq.rbar : ℝ) ∧
    (fullPublished : ℝ) / (2 * Real.pi) ≤ (pq.rFbar : ℝ) := by
  refine ⟨cycleRadius_le _ _ ?_ ?_, cycleRadius_le _ _ ?_ ?_,
    cycleRadius_le _ _ ?_ ?_, cycleRadius_le _ _ ?_ ?_⟩ <;> decide +kernel

#print axioms bounds
run_cmd do
  for ax in ← Lean.collectAxioms ``bounds do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.Seed1Physical96
