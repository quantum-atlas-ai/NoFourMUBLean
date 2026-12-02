module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFirstActualEnclosure
public import QatlibOpenQuestions.OpenQuestions.MUB6.TangentGramBounds
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The exact matrix and tangent bounds consumed by the released first seed ball
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace QatlibOpenQuestions.MUB6.SeedAtlas.FirstRecordFrame
open QatlibOpenQuestions.MUB6.TangentGram
open Matrix Neighborhood.Seed0 FirstActualEnclosure

/-- Integer normalization of the stored row-major tangent and its published dyadic norm bounds. -/
def frame : Frame where
  den := 4611686018427387904
  t := 2578381601436915200
  lam := 4611686018432001024
  u i j a := ((FirstTangent.storedU (i,j) a) * 4611686018427387904).num

/-- The column and total four-dimensional Gram gaps have positive pivots. -/
theorem verified : frame.check = true := by decide +kernel

/-- The integer rescaling is lossless at every stored coefficient. -/
theorem exact_entries : ∀ (i j : Fin 6) (a : Fin 4),
    (frame.u i j a : ℚ) / frame.den = FirstTangent.storedU (i,j) a := by decide +kernel

/-- The normalized integer tangent is the published phase tangent in each physical matrix cell. -/
theorem tangent_entry (w : Fin 4 → ℝ) (i j : Fin 6) :
    frame.tangent w i j = ∑ a, w a * storedDirections a i j := by
  unfold Frame.tangent
  apply Finset.sum_congr rfl
  intro a _
  rw [mul_comm]
  have rat := exact_entries i j a
  have real : (frame.u i j a : ℝ) / (frame.den : ℝ) = (FirstTangent.storedU (i,j) a : ℝ) := by
    exact_mod_cast rat
  rw [real]
  rfl

/-- The real matrix used in the physical parameter map has invertible determinant. -/
theorem invertible : IsUnit (NormalGram.lift originalFrame).det := by
  have h : originalFrame.det ≠ 0 := by
    rw [Matrix.det_succ_row_zero]
    simp only [Fin.sum_univ_four, Matrix.det_fin_three]
    decide +kernel
  rw [isUnit_iff_ne_zero]
  change ((Rat.castHom ℝ).mapMatrix originalFrame).det ≠ 0
  rw [← (Rat.castHom ℝ).map_det originalFrame]
  change (originalFrame.det : ℝ) ≠ 0
  exact_mod_cast h

/-- The recorded parameter radius in turns. -/
def gridH : ℚ := 286708056961133 / 18014398509481984
/-- The recorded residual radius in turns, including center rounding. -/
def gridN : ℚ := 1770024207444127 / 1152921504606846976
/-- The recorded column displacement radius in turns. -/
def gridCol : ℚ := 751817414599449 / 72057594037927936
/-- The recorded full-matrix displacement radius in turns. -/
def gridF : ℚ := 1257458740810937 / 72057594037927936

/-- Reserve in turns for recentering at the binary64 Stage C input. -/
def shiftBudget : ℚ := 895 / 10000000000000000000

private theorem turns_le (x b : ℚ) (pos : 0 ≤ b)
    (h : x ≤ b * (2 * (314159265358979323846 / 100000000000000000000))) : (x : ℝ) / (2 * Real.pi) ≤ (b : ℝ) := by
  apply (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).2
  have q := (Rat.cast_le (K := ℝ)).2 h
  push_cast at q
  have floor_le : (314159265358979323846 : ℝ) / 100000000000000000000 ≤ Real.pi := by
    convert Real.pi_gt_d20.le using 1
    norm_num
  exact q.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left floor_le
    (by norm_num)) (by exact_mod_cast pos))

/-- The recorded radii enclose the exact normalized radii and a common reserve for center rounding. -/
theorem radii :
    let r : ℝ := originalRadius
    let n : ℝ := WholeBall.Seed0.calibrated.budget
    r / (2 * Real.pi) ≤ (gridH : ℝ) ∧ n / (2 * Real.pi) + shiftBudget ≤ (gridN : ℝ) ∧
    (((frame.t : ℝ) / frame.den) * r + n) / (2 * Real.pi) + shiftBudget ≤ (gridCol : ℝ) ∧
    (((frame.lam : ℝ) / frame.den) * r + n) / (2 * Real.pi) + shiftBudget ≤ (gridF : ℝ) := by
  let r := originalRadius
  let n := WholeBall.Seed0.calibrated.budget
  refine ⟨turns_le r gridH (by decide +kernel) (by decide +kernel), ?_, ?_, ?_⟩
  · have h := turns_le n (gridN - shiftBudget) (by decide +kernel) (by decide +kernel)
    rw [Rat.cast_sub] at h
    exact (le_sub_iff_add_le).mp h
  · have h := turns_le (((frame.t : ℚ) / frame.den) * r + n) (gridCol - shiftBudget)
      (by decide +kernel) (by decide +kernel)
    push_cast at h
    exact (le_sub_iff_add_le).mp h
  · have h := turns_le (((frame.lam : ℚ) / frame.den) * r + n) (gridF - shiftBudget)
      (by decide +kernel) (by decide +kernel)
    push_cast at h
    exact (le_sub_iff_add_le).mp h

end QatlibOpenQuestions.MUB6.SeedAtlas.FirstRecordFrame
