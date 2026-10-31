import QuantumAlgorithm.OpenQuestions.OrderedSearch.TiSdpBridge.ComplexBoxExclusion.ComplexBoxExclusion
open QuantumAlgorithm.OpenQuestions.OrderedSearch.TiSdpBridge

/-! Research-only 1/6 specializations of the generic complex rectangle bounds. -/
namespace QuantumAlgorithm.ComplexBox

/-- A decidable rational test; equality at the threshold never accepts. -/
def rejectsUnbiased6 (a b : ℚ) : Bool := decide (a ^ 2 + b ^ 2 < (1 : ℚ) / 6)

/-- G3: accepting the rational box excludes the exact unbiased squared overlap. -/
theorem rejectsUnbiased6_sound {a b : ℚ}
    (hcheck : rejectsUnbiased6 a b = true) (z : ℂ)
    (hre : |z.re| ≤ (a : ℝ)) (him : |z.im| ≤ (b : ℝ)) :
    Complex.normSq z ≠ (1 : ℝ) / 6 := by
  have hq : a ^ 2 + b ^ 2 < (1 : ℚ) / 6 := by
    exact of_decide_eq_true hcheck
  have hr : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 < (1 : ℝ) / 6 := by
    have hcast := (Rat.cast_lt (K := ℝ) (p := a ^ 2 + b ^ 2)
      (q := (1 : ℚ) / 6)).mpr hq
    simpa only [Rat.cast_add, Rat.cast_pow, Rat.cast_div, Rat.cast_one,
      Rat.cast_ofNat] using hcast
  exact ne_of_lt ((normSq_le_of_abs_le z (a : ℝ) (b : ℝ) hre him).trans_lt hr)

/-- Exact rational upper-envelope test for a translated closed rectangle.
    Radii must be nonnegative; a box touching the target circle never passes
    the strict upper-bound test. No floating-point approximations are used. -/
def rejectsUnbiased6Translated (cx cy a b : ℚ) : Bool :=
  decide (0 ≤ a ∧ 0 ≤ b ∧
    (|cx| + a) ^ 2 + (|cy| + b) ^ 2 < (1 : ℚ) / 6)

/-- A successful translated-box test excludes exact squared overlap 1/6,
    including every boundary point of the closed rectangle. -/
theorem rejectsUnbiased6Translated_sound {cx cy a b : ℚ}
    (hcheck : rejectsUnbiased6Translated cx cy a b = true) (z : ℂ)
    (hre : |z.re - (cx : ℝ)| ≤ (a : ℝ))
    (him : |z.im - (cy : ℝ)| ≤ (b : ℝ)) :
    Complex.normSq z ≠ (1 : ℝ) / 6 := by
  have hq : (|cx| + a) ^ 2 + (|cy| + b) ^ 2 < (1 : ℚ) / 6 := by
    exact (of_decide_eq_true hcheck).2.2
  have hr : (|(cx : ℝ)| + (a : ℝ)) ^ 2 +
      (|(cy : ℝ)| + (b : ℝ)) ^ 2 < (1 : ℝ) / 6 := by
    have hcast := (Rat.cast_lt (K := ℝ)
      (p := (|cx| + a) ^ 2 + (|cy| + b) ^ 2)
      (q := (1 : ℚ) / 6)).mpr hq
    simpa only [Rat.cast_add, Rat.cast_pow, Rat.cast_abs, Rat.cast_div,
      Rat.cast_one, Rat.cast_ofNat] using hcast
  exact ne_of_lt ((normSq_le_of_translated_abs_le z
    (cx : ℝ) (cy : ℝ) (a : ℝ) (b : ℝ) hre him).trans_lt hr)

/-- Centered boxes with valid radii are exactly the zero-center special case. -/
theorem rejectsUnbiased6Translated_zero (a b : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    rejectsUnbiased6Translated 0 0 a b = rejectsUnbiased6 a b := by
  simp [rejectsUnbiased6Translated, rejectsUnbiased6, ha, hb]

/-- Exact rational test for boxes separated from the target circle on its outside.
    Nonnegative widths and strict lower envelope are necessary to accept. -/
def rejectsUnbiased6TranslatedOutside (cx cy a b : ℚ) : Bool :=
  decide (0 ≤ a ∧ 0 ≤ b ∧
    (1 : ℚ) / 6 <
      (max 0 (|cx| - a)) ^ 2 + (max 0 (|cy| - b)) ^ 2)

/-- When the rational lower envelope is strictly above 1/6, even boundary
    points cannot have the unbiased squared modulus. -/
theorem rejectsUnbiased6TranslatedOutside_sound {cx cy a b : ℚ}
    (hcheck : rejectsUnbiased6TranslatedOutside cx cy a b = true) (z : ℂ)
    (hre : |z.re - (cx : ℝ)| ≤ (a : ℝ))
    (him : |z.im - (cy : ℝ)| ≤ (b : ℝ)) :
    Complex.normSq z ≠ (1 : ℝ) / 6 := by
  have hq : (1 : ℚ) / 6 <
      (max 0 (|cx| - a)) ^ 2 + (max 0 (|cy| - b)) ^ 2 := by
    exact (of_decide_eq_true hcheck).2.2
  have hr : (1 : ℝ) / 6 <
      (max 0 (|(cx : ℝ)| - (a : ℝ))) ^ 2 +
        (max 0 (|(cy : ℝ)| - (b : ℝ))) ^ 2 := by
    have hcast := (Rat.cast_lt (K := ℝ)
      (p := (1 : ℚ) / 6)
      (q := (max 0 (|cx| - a)) ^ 2 +
        (max 0 (|cy| - b)) ^ 2)).mpr hq
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat,
      Rat.cast_add, Rat.cast_pow, Rat.cast_max, Rat.cast_sub,
      Rat.cast_abs, Rat.cast_zero] using hcast
  exact ne_of_gt (hr.trans_le (normSq_ge_of_translated_abs_le z
    (cx : ℝ) (cy : ℝ) (a : ℝ) (b : ℝ) hre him))

/-- A conservative, exact rational disjunction of interior/exterior box checks. -/
def rejectsUnbiased6TranslatedEither (cx cy a b : ℚ) : Bool :=
  rejectsUnbiased6Translated cx cy a b ||
    rejectsUnbiased6TranslatedOutside cx cy a b

/-- Every accepted rectangle is disjoint from the full 1/6 circle, not just its
    interior or exterior; this supplies a composable local certificate predicate. -/
theorem rejectsUnbiased6TranslatedEither_sound {cx cy a b : ℚ}
    (hcheck : rejectsUnbiased6TranslatedEither cx cy a b = true) (z : ℂ)
    (hre : |z.re - (cx : ℝ)| ≤ (a : ℝ))
    (him : |z.im - (cy : ℝ)| ≤ (b : ℝ)) :
    Complex.normSq z ≠ (1 : ℝ) / 6 := by
  cases hi : rejectsUnbiased6Translated cx cy a b with
  | false =>
    have hout : rejectsUnbiased6TranslatedOutside cx cy a b = true := by
      simpa [rejectsUnbiased6TranslatedEither, hi] using hcheck
    exact rejectsUnbiased6TranslatedOutside_sound hout z hre him
  | true =>
    exact rejectsUnbiased6Translated_sound hi z hre him

end QuantumAlgorithm.ComplexBox
