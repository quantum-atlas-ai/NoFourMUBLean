import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2346.Tables
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.Cap2346AffineResidual
open QatlibOpenQuestions.MUB6.SeedAtlas
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed2346 (caps)

/-- Integer normal of the published cap of seed 2346 pointing to seed 2711. -/
def normal : Fin 4 → ℤ := ![-241826720, 86670096, -590541934, 859179761]

/-- The positive numerator of the original cap height. -/
def numerator : ℤ := 5934328539502025

/-- The original dyadic cap denominator. -/
def denominator : ℤ := 8388608

private theorem cap_eq : caps 1 =
    ⟨normal 0, normal 1, normal 2, normal 3, numerator, denominator.toNat⟩ := by
  decide +kernel

/-- The published homogeneous cap check gives the unit and half-space conditions
used by the exact residual subdivision. -/
theorem normalized_direction {r : ℝ} (hr : 0 < r) (w : Fin 4 → ℝ)
    (sphere : ∑ j, (w j)^2 = r^2) (hit : (caps 1).Hits r w) :
    (∑ j, (w j / r)^2 = 1) ∧
      (numerator : ℝ) ≤ (∑ j, (normal j : ℝ) * (w j / r)) * (denominator : ℝ) := by
  have den_pos : 0 < (caps 1).den := by decide +kernel
  obtain ⟨unit, _, side⟩ := (caps 1).normalized_hit hr den_pos sphere hit
  rw [Fin.sum_univ_castSucc] at unit
  simp only [Fin.snoc_castSucc, Fin.snoc_last, one_pow] at unit
  refine ⟨by linarith only [unit], ?_⟩
  rw [cap_eq, Fin.sum_univ_castSucc, Fin.sum_univ_four] at side
  change 0 ≤ ((normal 0 : ℚ) : ℝ) * (w 0 / r) +
    ((normal 1 : ℚ) : ℝ) * (w 1 / r) + ((normal 2 : ℚ) : ℝ) * (w 2 / r) +
    ((normal 3 : ℚ) : ℝ) * (w 3 / r) + ((-(numerator : ℚ) / denominator.toNat : ℚ) : ℝ) * 1 at side
  have cast_den : (denominator.toNat : ℝ) = (denominator : ℝ) := by
    norm_num [denominator]
  simp only [Rat.cast_neg, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast,
    cast_den, mul_one, neg_div, ← sub_eq_add_neg] at side
  rw [Fin.sum_univ_four]
  exact (div_le_iff₀ (by norm_num [denominator])).mp (sub_nonneg.mp side)

#print axioms normalized_direction
run_cmd do
  for ax in ← Lean.collectAxioms ``normalized_direction do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.Cap2346AffineResidual
