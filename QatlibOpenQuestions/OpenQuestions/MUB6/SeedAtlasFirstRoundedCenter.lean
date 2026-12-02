module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFirstRecordFrame

/-!
# The rounded center used by the first Stage C computation
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace QatlibOpenQuestions.MUB6.SeedAtlas.FirstRoundedCenter
open FirstRecordFrame

/-- The row-major binary64 values computed by dividing the released phases by binary64 two-pi. -/
def stored : Matrix (Fin 6) (Fin 6) ℚ := Matrix.of ![
  ![(-8207967825373297 / 2305843009213693952 : ℚ), (1191048986530515 / 36028797018963968 : ℚ), (3823037234557217 / 288230376151711744 : ℚ), (5571085388384835 / 72057594037927936 : ℚ), (-8375692640337233 / 144115188075855872 : ℚ), (-8929194710747277 / 144115188075855872 : ℚ)],
  ![(-2066779830062833 / 18014398509481984 : ℚ), (-5491772771610009 / 36028797018963968 : ℚ), (-1955683333747565 / 4503599627370496 : ℚ), (8721529461465579 / 72057594037927936 : ℚ), (1281928060545177 / 4503599627370496 : ℚ), (2663652471655497 / 9007199254740992 : ℚ)],
  ![(209527864242393 / 18014398509481984 : ℚ), (-2668524468380919 / 9007199254740992 : ℚ), (5760344995128655 / 18014398509481984 : ℚ), (7869626094586485 / 18014398509481984 : ℚ), (-319056484236853 / 4503599627370496 : ℚ), (-7226224080248281 / 18014398509481984 : ℚ)],
  ![(7672263590103451 / 288230376151711744 : ℚ), (6167517090774089 / 18014398509481984 : ℚ), (-1449620090717243 / 4503599627370496 : ℚ), (-4556680395110729 / 18014398509481984 : ℚ), (-6229430435636311 / 72057594037927936 : ℚ), (5265484801733225 / 18014398509481984 : ℚ)],
  ![(1989133664411903 / 72057594037927936 : ℚ), (6764738780434959 / 18014398509481984 : ℚ), (434555540664879 / 1125899906842624 : ℚ), (-597274252908509 / 18014398509481984 : ℚ), (-587612350255415 / 1125899906842624 : ℚ), (-8431677980361697 / 36028797018963968 : ℚ)],
  ![(7556614591773815 / 144115188075855872 : ℚ), (-5444845041907463 / 18014398509481984 : ℚ), (1338080449865379 / 36028797018963968 : ℚ), (-786103144878731 / 2251799813685248 : ℚ), (8154630487804575 / 18014398509481984 : ℚ), (1965422664228321 / 18014398509481984 : ℚ)]]

private def lo : ℚ := 314159265358979323846 / 100000000000000000000
private def hi : ℚ := 314159265358979323847 / 100000000000000000000
private def scaleLo : ℚ := 1 / (2 * hi)
private def scaleHi : ℚ := 1 / (2 * lo)

/-- Maximum absolute discrepancy at the two endpoints of the reciprocal two-pi interval. -/
private def cellBound (i j : Fin 6) : ℚ :=
  let p := StoredJacobian.Seed0.stored i j
  max |scaleLo * p - stored i j| |scaleHi * p - stored i j|

private theorem squared_check :
    (∑ i, ∑ j, (cellBound i j)^2) ≤ shiftBudget ^ 2 := by decide +kernel

private theorem scale_bounds :
    (scaleLo : ℝ) ≤ 1 / (2 * Real.pi) ∧ 1 / (2 * Real.pi) ≤ (scaleHi : ℝ) := by
  have lh : (lo : ℝ) ≤ Real.pi := by
    convert Real.pi_gt_d20.le using 1
    norm_num [lo]
  have hh : Real.pi ≤ (hi : ℝ) := by
    convert Real.pi_lt_d20.le using 1
    norm_num [hi]
  have lp : (0 : ℝ) < lo := by norm_num [lo]
  unfold scaleLo scaleHi
  push_cast
  exact ⟨one_div_le_one_div_of_le (by positivity) (by linarith only [hh]),
    one_div_le_one_div_of_le (by positivity) (by linarith only [lh])⟩

private theorem abs_between {l u s : ℝ} (hs : l ≤ s) (hu : s ≤ u) (p c : ℝ) :
    |s*p-c| ≤ max |l*p-c| |u*p-c| := by
  obtain ⟨la,lb⟩ := abs_le.mp (le_max_left |l*p-c| |u*p-c|)
  obtain ⟨ua,ub⟩ := abs_le.mp (le_max_right |l*p-c| |u*p-c|)
  apply abs_le.mpr
  by_cases hp : 0 ≤ p
  · exact ⟨la.trans (sub_le_sub_right (mul_le_mul_of_nonneg_right hs hp) _),
      (sub_le_sub_right (mul_le_mul_of_nonneg_right hu hp) _).trans ub⟩
  · have neg := le_of_not_ge hp
    exact ⟨ua.trans (sub_le_sub_right (mul_le_mul_of_nonpos_right hu neg) _),
      (sub_le_sub_right (mul_le_mul_of_nonpos_right hs neg) _).trans lb⟩

/-- The error from moving the exact normalized center to the actual binary64 center fits the reserve. -/
theorem shift_norm :
    Real.sqrt (∑ i, ∑ j, ((1 / (2 * Real.pi)) * (StoredJacobian.Seed0.stored i j : ℝ) -
      (stored i j : ℝ))^2) ≤ (shiftBudget : ℝ) := by
  apply (Real.sqrt_le_iff).2
  refine ⟨by norm_num [shiftBudget], ?_⟩
  calc
    _ ≤ ∑ i, ∑ j, ((cellBound i j : ℝ))^2 := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      have h := abs_between scale_bounds.1 scale_bounds.2 (StoredJacobian.Seed0.stored i j : ℝ)
        (stored i j : ℝ)
      have b : |(1/(2*Real.pi)) * (StoredJacobian.Seed0.stored i j : ℝ) - (stored i j : ℝ)| ≤
          (cellBound i j : ℝ) := by
        simpa only [cellBound, Rat.cast_max, Rat.cast_abs, Rat.cast_sub, Rat.cast_mul] using h
      have mono := mul_self_le_mul_self (abs_nonneg _) b
      simpa only [← sq, sq_abs] using mono
    _ ≤ _ := by
      have h := (Rat.cast_le (K := ℝ)).2 squared_check
      push_cast at h
      exact h

end QatlibOpenQuestions.MUB6.SeedAtlas.FirstRoundedCenter
