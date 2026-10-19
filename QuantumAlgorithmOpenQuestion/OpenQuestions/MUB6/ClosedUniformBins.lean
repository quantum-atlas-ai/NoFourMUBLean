import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Real.Archimedean
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace QuantumAlgorithm.OpenQuestions.MUB6

/-- Closed uniform scalar bins cover both endpoints. At the rightmost
endpoint the last bin is selected instead of the out-of-range floor index. -/
theorem closed_uniform_bin_cover (N k : ℕ) (x : ℝ)
    (hN : 0 < N) (hk : 0 < k) (hx0 : 0 ≤ x)
    (hxTop : x ≤ (k : ℝ) / (N : ℝ)) :
    ∃ j : Fin k,
      (j.val : ℝ) / (N : ℝ) ≤ x ∧
        x ≤ ((j.val : ℝ) + 1) / (N : ℝ) ∧
        |2 * Real.pi * (x - ((j.val : ℝ) + 1 / 2) / (N : ℝ))| ≤
          Real.pi / (N : ℝ) := by
  have hNReal : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNx0 : 0 ≤ (N : ℝ) * x := mul_nonneg hNReal.le hx0
  have hBins : ∃ j : Fin k,
      (j.val : ℝ) ≤ (N : ℝ) * x ∧
        (N : ℝ) * x ≤ (j.val : ℝ) + 1 := by
    by_cases hEnd : x = (k : ℝ) / (N : ℝ)
    · have hkLast : k - 1 < k := by omega
      have hkSum : k - 1 + 1 = k := by omega
      have hkCast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
        exact_mod_cast hkSum
      have hNxEnd : (N : ℝ) * x = (k : ℝ) := by
        rw [hEnd]
        field_simp [ne_of_gt hNReal]
      refine ⟨⟨k - 1, hkLast⟩, ?_, ?_⟩
      · change ((k - 1 : ℕ) : ℝ) ≤ (N : ℝ) * x
        rw [hNxEnd]
        linarith [hkCast]
      · change (N : ℝ) * x ≤ ((k - 1 : ℕ) : ℝ) + 1
        rw [hNxEnd, hkCast]
    · have hxStrict : x < (k : ℝ) / (N : ℝ) :=
        lt_of_le_of_ne hxTop hEnd
      have hNxStrict : (N : ℝ) * x < (k : ℝ) := by
        simpa only [mul_comm] using (lt_div_iff₀ hNReal).mp hxStrict
      refine ⟨⟨Nat.floor ((N : ℝ) * x),
        (Nat.floor_lt hNx0).mpr hNxStrict⟩, ?_, ?_⟩
      · exact Nat.floor_le hNx0
      · exact (Nat.lt_floor_add_one ((N : ℝ) * x)).le
  obtain ⟨j, hLower, hUpper⟩ := hBins
  refine ⟨j, ?_, ?_, ?_⟩
  · apply (div_le_iff₀ hNReal).mpr
    simpa only [mul_comm] using hLower
  · apply (le_div_iff₀ hNReal).mpr
    simpa only [mul_comm] using hUpper
  · have hCentered :
        |(N : ℝ) * x - ((j.val : ℝ) + 1 / 2)| ≤ (1 : ℝ) / 2 := by
      apply abs_le.mpr
      constructor <;> linarith
    have hScalePositive : 0 < 2 * Real.pi / (N : ℝ) :=
      div_pos (mul_pos (by norm_num) Real.pi_pos) hNReal
    have hIdentity :
        2 * Real.pi * (x - ((j.val : ℝ) + 1 / 2) / (N : ℝ)) =
          (2 * Real.pi / (N : ℝ)) *
            ((N : ℝ) * x - ((j.val : ℝ) + 1 / 2)) := by
      field_simp [ne_of_gt hNReal]
    rw [hIdentity, abs_mul, abs_of_pos hScalePositive]
    calc
      _ ≤ (2 * Real.pi / (N : ℝ)) * (1 / 2) :=
        mul_le_mul_of_nonneg_left hCentered hScalePositive.le
      _ = Real.pi / (N : ℝ) := by ring

end QuantumAlgorithm.OpenQuestions.MUB6
