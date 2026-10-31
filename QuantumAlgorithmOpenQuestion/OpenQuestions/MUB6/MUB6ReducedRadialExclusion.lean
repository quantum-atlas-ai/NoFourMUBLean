import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.MUB6ReducedCover
import QuantumAlgorithm.OpenQuestions.OrderedSearch.TiSdpBridge.ComplexBoxExclusion.ComplexBoxExclusion
open QuantumAlgorithm.OpenQuestions.OrderedSearch.TiSdpBridge
open QuantumAlgorithm.OpenQuestions.OrderedSearch.TiSdpBridge.Box

/-!
# Strict radial exclusion for affine reconstructed Hadamard entries

The sixth entry of each retained K/L row is minus the sum of its five
independent complex entries. Its squared modulus must be exactly one.
This checker uses BOTH interior- and exterior-unit-circle obstructions
on the closed rational enclosure of that sum, improving the component
bounds in `rejectMissingLast`. It does not provide a global certificate.
-/

namespace QuantumAlgorithm.MUBReducedCover



def rowCenter (b : Box Coordinate) (w : RowWitness) (part : Bool) : ℚ :=
  (rowLower b w part + rowUpper b w part) / 2

def rowRadius (b : Box Coordinate) (w : RowWitness) (part : Bool) : ℚ :=
  (rowUpper b w part - rowLower b w part) / 2

/-- Exact upper envelope of the squared modulus of the missing entry. -/
def rowNormSqUpper (b : Box Coordinate) (w : RowWitness) : ℚ :=
  (|rowCenter b w false| + rowRadius b w false) ^ 2 +
  (|rowCenter b w true| + rowRadius b w true) ^ 2

/-- Exact lower envelope; the max with zero prevents a negative bound. -/
def rowNormSqLower (b : Box Coordinate) (w : RowWitness) : ℚ :=
  (max 0 (|rowCenter b w false| - rowRadius b w false)) ^ 2 +
  (max 0 (|rowCenter b w true| - rowRadius b w true)) ^ 2

/-- Both comparisons are strict; either separation suffices and touching boxes remain. -/
def rejectMissingLastRadial (b : Box Coordinate) (w : RowWitness) : Bool :=
  decide (rowNormSqUpper b w < 1 ∨ 1 < rowNormSqLower b w)

private theorem rowCenterRadius_sound (b : Box Coordinate) (t : Reduced)
    (hb : b.Contains (coordinates t)) (w : RowWitness) :
    |(∑ j : Fin 5, rowValue t w j).re - (rowCenter b w false : ℝ)| ≤
      (rowRadius b w false : ℝ) ∧
    |(∑ j : Fin 5, rowValue t w j).im - (rowCenter b w true : ℝ)| ≤
      (rowRadius b w true : ℝ) := by
  constructor
  · have h := midpoint_bound
      (rowLower b w false) (rowUpper b w false)
      (∑ j : Fin 5, (rowValue t w j).re)
      (by simpa using rowLower_sound b t hb w false)
      (by simpa using rowUpper_sound b t hb w false)
    simpa only [rowCenter, rowRadius, map_sum] using h
  · have h := midpoint_bound
      (rowLower b w true) (rowUpper b w true)
      (∑ j : Fin 5, (rowValue t w j).im)
      (by simpa using rowLower_sound b t hb w true)
      (by simpa using rowUpper_sound b t hb w true)
    simpa only [rowCenter, rowRadius, map_sum] using h

/-- One accepted radial leaf rules out every feasible 132-coordinate point
    in the closed box, without assuming an unproved reconstruction equality. -/
theorem rejectMissingLastRadial_sound (b : Box Coordinate) (w : RowWitness)
    (t : Reduced) (hc : rejectMissingLastRadial b w = true)
    (hb : b.Contains (coordinates t)) : ¬ Feasible t := by
  intro ht
  let z : ℂ := ∑ j : Fin 5, rowValue t w j
  have hunit : Complex.normSq z = 1 := by
    simpa [z, Complex.normSq_apply] using missing_last_normSq t ht w
  obtain ⟨hre, him⟩ := rowCenterRadius_sound b t hb w
  have hupper := QuantumAlgorithm.OpenQuestions.OrderedSearch.TiSdpBridge.normSq_le_of_translated_abs_le z
    (rowCenter b w false) (rowCenter b w true)
    (rowRadius b w false) (rowRadius b w true) (by simpa [z] using hre)
      (by simpa [z] using him)
  have hlower := QuantumAlgorithm.OpenQuestions.OrderedSearch.TiSdpBridge.normSq_ge_of_translated_abs_le z
    (rowCenter b w false) (rowCenter b w true)
    (rowRadius b w false) (rowRadius b w true) (by simpa [z] using hre)
      (by simpa [z] using him)
  have hchoice : rowNormSqUpper b w < 1 ∨ 1 < rowNormSqLower b w :=
    of_decide_eq_true hc
  rcases hchoice with hinner | houter
  · have hrat : (rowNormSqUpper b w : ℝ) < 1 := by exact_mod_cast hinner
    have hbound : Complex.normSq z ≤ (rowNormSqUpper b w : ℝ) := by
      simpa [rowNormSqUpper] using hupper
    linarith
  · have hrat : (1 : ℝ) < (rowNormSqLower b w : ℝ) := by exact_mod_cast houter
    have hbound : (rowNormSqLower b w : ℝ) ≤ Complex.normSq z := by
      simpa [rowNormSqLower] using hlower
    linarith

/-- Retain the previous linear component test, and add the radial test. -/
def rejectMissingLastStrong (b : Box Coordinate) (w : RowWitness) : Bool :=
  rejectMissingLast b w || rejectMissingLastRadial b w

theorem rejectMissingLastStrong_sound (b : Box Coordinate) (w : RowWitness)
    (t : Reduced) (hc : rejectMissingLastStrong b w = true)
    (hb : b.Contains (coordinates t)) : ¬ Feasible t := by
  cases hlinear : rejectMissingLast b w with
  | true => exact rejectMissingLast_sound b w t hlinear hb
  | false =>
    have hradial : rejectMissingLastRadial b w = true := by
      simpa [rejectMissingLastStrong, hlinear] using hc
    exact rejectMissingLastRadial_sound b w t hradial hb

/-- An accepted full-root certificate, if supplied and checked, rules out
    unrestricted four-basis existence. No certificate is asserted to exist. -/
theorem not_fourBasesExist_of_radial_certificate
    (c : Certificate Coordinate RowWitness)
    (hc : check rejectMissingLastStrong root c = true) :
    ¬ MUB.FourBasesExist :=
  not_fourBasesExist_of_certificate rejectMissingLastStrong
    rejectMissingLastStrong_sound c hc

end QuantumAlgorithm.MUBReducedCover
