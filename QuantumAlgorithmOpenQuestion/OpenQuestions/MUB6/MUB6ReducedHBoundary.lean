import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.MUB6ReducedCover
import QuantumAlgorithm.OpenQuestions.OrderedSearch.TiSdpBridge.ComplexBoxExclusion.ComplexBoxExclusion
open QuantumAlgorithm.OpenQuestions.OrderedSearch.TiSdpBridge
open QuantumAlgorithm.OpenQuestions.OrderedSearch.TiSdpBridge.Box

/-!
# Coupled unit-circle exclusions at the dephased H boundary

The 4×4 independent corner of H determines four missing internal
row entries and four missing internal column entries. Their exact
unit-modulus equations supply closed-box leaf obstructions not visible
to a checker looking only at K/L missing columns. This module does not
supply a globally accepting certificate.
-/

namespace QuantumAlgorithm.MUBReducedCover


/-- false: row, true: column; only the independent H 4×4 corner occurs. -/
abbrev HBoundaryWitness := Bool × Fin 4

def hSlot (w : HBoundaryWitness) (j : Fin 4) : Slot :=
  .inl (if w.1 then (j, w.2) else (w.2, j))

noncomputable def hValue (t : Reduced) (w : HBoundaryWitness)
    (j : Fin 4) : ℂ :=
  if w.1 then t.P j w.2 else t.P w.2 j

theorem coordinates_hValue (t : Reduced) (w : HBoundaryWitness)
    (j : Fin 4) (part : Bool) :
    coordinates t (hSlot w j, part) =
      if part then (hValue t w j).im else (hValue t w j).re := by
  rcases w with ⟨which,i⟩
  cases which <;> cases part <;> rfl

/-- Both affine reconstructions of H have an exact squared modulus one.
    The minus sign in the omitted entries disappears under normSq. -/
theorem hBoundary_normSq (t : Reduced) (ht : Feasible t)
    (w : HBoundaryWitness) :
    Complex.normSq (1 + ∑ j : Fin 4, hValue t w j) = 1 := by
  rcases w with ⟨which,i⟩
  cases which with
  | false =>
    have he := (MUB.reducedHadamardSystem_normSq ht).1
      i.castSucc (Fin.last 4)
    simp [MUB.fillFirstRows,
      MUB.fillFirstColumns, hValue, Complex.normSq_apply,
      Complex.add_re, Complex.add_im, Fin.snoc] at he ⊢
    nlinarith [he]
  | true =>
    have he := (MUB.reducedHadamardSystem_normSq ht).1
      (Fin.last 4) i.castSucc
    simp [MUB.fillFirstRows,
      MUB.fillFirstColumns, hValue, Complex.normSq_apply,
      Complex.add_re, Complex.add_im, Fin.snoc] at he ⊢
    nlinarith [he]

/-- The rational interval for the sum in an eliminated H boundary entry. -/
def hLower (b : Box Coordinate) (w : HBoundaryWitness)
    (part : Bool) : ℚ :=
  ∑ j : Fin 4, b.lower (hSlot w j, part)

def hUpper (b : Box Coordinate) (w : HBoundaryWitness)
    (part : Bool) : ℚ :=
  ∑ j : Fin 4, b.upper (hSlot w j, part)

theorem hLower_sound (b : Box Coordinate) (t : Reduced)
    (hb : b.Contains (coordinates t)) (w : HBoundaryWitness)
    (part : Bool) :
    (hLower b w part : ℝ) ≤
      ∑ j : Fin 4, if part then (hValue t w j).im else (hValue t w j).re := by
  rw [hLower, Rat.cast_sum]
  apply Finset.sum_le_sum
  intro j _
  simpa only [coordinates_hValue] using (hb (hSlot w j, part)).1

theorem hUpper_sound (b : Box Coordinate) (t : Reduced)
    (hb : b.Contains (coordinates t)) (w : HBoundaryWitness)
    (part : Bool) :
    (∑ j : Fin 4, if part then (hValue t w j).im else (hValue t w j).re) ≤
      (hUpper b w part : ℝ) := by
  rw [hUpper, Rat.cast_sum]
  apply Finset.sum_le_sum
  intro j _
  simpa only [coordinates_hValue] using (hb (hSlot w j, part)).2


/-- Translate real midpoint by 1, since missing H entry is -(1 + sum).
    The imaginary midpoint is unshifted. -/
def hCenter (b : Box Coordinate) (w : HBoundaryWitness)
    (part : Bool) : ℚ :=
  (hLower b w part + hUpper b w part) / 2 +
    (if part then 0 else 1)

def hRadius (b : Box Coordinate) (w : HBoundaryWitness)
    (part : Bool) : ℚ :=
  (hUpper b w part - hLower b w part) / 2

private theorem hCenterRadius_sound (b : Box Coordinate) (t : Reduced)
    (hb : b.Contains (coordinates t)) (w : HBoundaryWitness) :
    |(1 + ∑ j : Fin 4, hValue t w j).re -
      (hCenter b w false : ℝ)| ≤ (hRadius b w false : ℝ) ∧
    |(1 + ∑ j : Fin 4, hValue t w j).im -
      (hCenter b w true : ℝ)| ≤ (hRadius b w true : ℝ) := by
  constructor
  · have hr := midpoint_bound
      (hLower b w false) (hUpper b w false)
      (∑ j : Fin 4, (hValue t w j).re)
      (by simpa using hLower_sound b t hb w false)
      (by simpa using hUpper_sound b t hb w false)
    have hshift :
        (1 + ∑ j : Fin 4, hValue t w j).re - (hCenter b w false : ℝ) =
          (∑ j : Fin 4, (hValue t w j).re) -
            ((((hLower b w false + hUpper b w false) / 2 : ℚ) : ℝ)) := by
      simp [hCenter, Complex.add_re, Complex.one_re]
      ring
    rw [hshift]
    simpa only [hRadius] using hr
  · have hi := midpoint_bound
      (hLower b w true) (hUpper b w true)
      (∑ j : Fin 4, (hValue t w j).im)
      (by simpa using hLower_sound b t hb w true)
      (by simpa using hUpper_sound b t hb w true)
    have hshift :
        (1 + ∑ j : Fin 4, hValue t w j).im - (hCenter b w true : ℝ) =
          (∑ j : Fin 4, (hValue t w j).im) -
            ((((hLower b w true + hUpper b w true) / 2 : ℚ) : ℝ)) := by
      simp [hCenter, Complex.add_im, Complex.one_im]
    rw [hshift]
    simpa only [hRadius] using hi

/-- Exact enclosing radii for the missing first-H boundary entries. -/
def hNormSqUpper (b : Box Coordinate) (w : HBoundaryWitness) : ℚ :=
  (|hCenter b w false| + hRadius b w false) ^ 2 +
  (|hCenter b w true| + hRadius b w true) ^ 2

def hNormSqLower (b : Box Coordinate) (w : HBoundaryWitness) : ℚ :=
  (max 0 (|hCenter b w false| - hRadius b w false)) ^ 2 +
  (max 0 (|hCenter b w true| - hRadius b w true)) ^ 2

/-- Strict interior or exterior of the unit circle; touching is unresolved. -/
def rejectHBoundaryRadial (b : Box Coordinate)
    (w : HBoundaryWitness) : Bool :=
  decide (hNormSqUpper b w < 1 ∨ 1 < hNormSqLower b w)
theorem rejectHBoundaryRadial_sound (b : Box Coordinate)
    (w : HBoundaryWitness) (t : Reduced)
    (hc : rejectHBoundaryRadial b w = true)
    (hb : b.Contains (coordinates t)) : ¬ Feasible t := by
  intro ht
  let z : ℂ := 1 + ∑ j : Fin 4, hValue t w j
  have hunit : Complex.normSq z = 1 := hBoundary_normSq t ht w
  obtain ⟨hre, him⟩ := hCenterRadius_sound b t hb w
  have hu := QuantumAlgorithm.OpenQuestions.OrderedSearch.TiSdpBridge.normSq_le_of_translated_abs_le z
    (hCenter b w false) (hCenter b w true)
    (hRadius b w false) (hRadius b w true)
    (by simpa [z] using hre) (by simpa [z] using him)
  have hl := QuantumAlgorithm.OpenQuestions.OrderedSearch.TiSdpBridge.normSq_ge_of_translated_abs_le z
    (hCenter b w false) (hCenter b w true)
    (hRadius b w false) (hRadius b w true)
    (by simpa [z] using hre) (by simpa [z] using him)
  have hchoice : hNormSqUpper b w < 1 ∨ 1 < hNormSqLower b w :=
    of_decide_eq_true hc
  rcases hchoice with hinner | houter
  · have hrat : (hNormSqUpper b w : ℝ) < 1 := by exact_mod_cast hinner
    have hbound : Complex.normSq z ≤ (hNormSqUpper b w : ℝ) := by
      simpa [hNormSqUpper] using hu
    linarith
  · have hrat : (1 : ℝ) < (hNormSqLower b w : ℝ) := by exact_mod_cast houter
    have hbound : (hNormSqLower b w : ℝ) ≤ Complex.normSq z := by
      simpa [hNormSqLower] using hl
    linarith

/-- Preserve the original K/L missing-column leaf, plus the H boundary leaf. -/
abbrev HPlusMissingWitness := RowWitness ⊕ HBoundaryWitness

def rejectHPlusMissing (b : Box Coordinate) : HPlusMissingWitness → Bool
  | .inl w => rejectMissingLast b w
  | .inr w => rejectHBoundaryRadial b w

theorem rejectHPlusMissing_sound (b : Box Coordinate)
    (w : HPlusMissingWitness) (t : Reduced)
    (hc : rejectHPlusMissing b w = true)
    (hb : b.Contains (coordinates t)) : ¬ Feasible t := by
  rcases w with w | w
  · exact rejectMissingLast_sound b w t hc hb
  · exact rejectHBoundaryRadial_sound b w t hc hb

/-- Conditional full-root consumer; NO accepted full-root tree is supplied. -/
theorem not_fourBasesExist_of_hBoundary_certificate
    (c : Certificate Coordinate HPlusMissingWitness)
    (hc : check rejectHPlusMissing root c = true) :
    ¬ MUB.FourBasesExist :=
  not_fourBasesExist_of_certificate rejectHPlusMissing
    rejectHPlusMissing_sound c hc

end QuantumAlgorithm.MUBReducedCover
