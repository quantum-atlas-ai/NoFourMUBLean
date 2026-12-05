module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
oq_supports: mub6

Squared midpoint numerators for the clusters in the published Tao record.
Coordinates are measured in cycles; all 155 labels use the final grid of size 96.
-/

@[expose] public section
namespace Qatlib.MUB.TaoGraph

/-- The projected midpoint spread plus the radius of a final five-phase bin, in cycles. -/
noncomputable def labelRadius (m : ℕ) : ℝ :=
  Real.sqrt ((m : ℝ) / (6 * 96 ^ 2)) + Real.sqrt (29 / 6) / (2 * 96)

/-- The exact radius is small enough for the analytic distinct-label theorem. -/
theorem radius_lt_tenth_of_cutoff {m : ℕ} (h : m * 10000 ≤ 9 * 6 * 96 ^ 2) :
    labelRadius m < 1 / 10 := by
  have hm : (m : ℝ) * 10000 ≤ 9 * 6 * 96 ^ 2 := by exact_mod_cast h
  have hmid : Real.sqrt ((m : ℝ) / (6 * 96 ^ 2)) ≤ 3 / 100 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · norm_num
    · linarith
  have hbin : Real.sqrt (29 / 6 : ℝ) ≤ 3 := Real.sqrt_le_iff.mpr (by norm_num)
  unfold labelRadius
  linarith

/-- Integer maxima reconstructed in the same label order as the orthogonality graph. -/
def maximumNumerators : Array ℕ := #[45, 45, 0, 44, 48, 45, 45, 36, 48, 45, 0, 45, 44, 48, 24, 0, 44, 36, 44, 36, 45, 48, 45, 36, 45, 48, 48, 24, 48, 24, 0, 48, 24, 45, 48, 36, 45, 45, 36, 36, 36, 44, 36, 48, 24, 45, 48, 44, 41, 36, 48, 24, 48, 36, 48, 45, 24, 48, 41, 36, 48, 24, 45, 45, 24, 44, 48, 0, 0, 44, 48, 0, 48, 48, 48, 24, 0, 24, 45, 0, 48, 24, 45, 0, 0, 0, 44, 44, 36, 36, 45, 48, 45, 36, 36, 36, 48, 48, 48, 24, 45, 24, 48, 48, 48, 41, 41, 45, 41, 45, 48, 36, 41, 45, 48, 48, 45, 48, 24, 45, 24, 45, 48, 24, 0, 0, 0, 48, 45, 48, 24, 24, 0, 24, 0, 0, 0, 0, 48, 24, 45, 0, 48, 36, 48, 24, 41, 0, 45, 36, 0, 0, 0, 48, 24]

/-- The cycle radius of one of the 155 finite Tao labels. -/
noncomputable def actualLabelRadius (l : Fin 155) : ℝ := labelRadius (maximumNumerators[l.val]?.getD 0)

/-- The upper bound holds for every actual label and the table contains every label. -/
theorem numerators_fit :
    maximumNumerators.size = 155 ∧
    ∀ l : Fin 155, (maximumNumerators[l.val]?.getD 0) * 10000 ≤ 9 * 6 * 96 ^ 2 := by
  decide +kernel

/-- Every actual Tao label lies below the threshold of the Stage C same-label theorem. -/
theorem actualLabelRadius_lt_tenth (l : Fin 155) : actualLabelRadius l < 1 / 10 :=
  radius_lt_tenth_of_cutoff (numerators_fit.2 l)

end Qatlib.MUB.TaoGraph
