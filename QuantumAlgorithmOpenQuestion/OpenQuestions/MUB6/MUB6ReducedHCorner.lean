import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.MUB6ReducedHBoundary
open QuantumAlgorithm.OpenQuestions.OrderedSearch.TiSdpBridge
open QuantumAlgorithm.OpenQuestions.OrderedSearch.TiSdpBridge.Box

/-!
# Corner obstruction in the lossless 132-real-coordinate search

All 16 retained H entries jointly determine the *ninth* omitted
internal entry, at the last row and last column. The exact formula
is 3 + sum of the retained 4×4 complex corner. Its unit circle
provides a coupled constraint independent from eight row/column
boundary-circle checks. No global box covering certificate is supplied.
-/

namespace QuantumAlgorithm.MUBReducedCover


/-- This reconstructed corner uses all 16 independent H entries. -/
noncomputable def hCornerValue (t : Reduced) : ℂ :=
  3 + ∑ j : Fin 4, ∑ i : Fin 4, t.P i j

theorem hCorner_normSq (t : Reduced) (ht : Feasible t) :
    Complex.normSq (hCornerValue t) = 1 := by
  have he := (MUB.reducedHadamardSystem_normSq ht).1
    (Fin.last 4) (Fin.last 4)
  have hformula :
      -(1:ℂ) - (∑ j : Fin 4, (-(1:ℂ) - ∑ i : Fin 4, t.P i j)) =
        hCornerValue t := by
    simp [hCornerValue, Finset.sum_sub_distrib]
    ring
  have hn :
      Complex.normSq
        (-(1:ℂ) - ∑ j : Fin 4, (-(1:ℂ) - ∑ i : Fin 4, t.P i j)) = 1 := by
    simpa [MUB.fillFirstRows, MUB.fillFirstColumns, Fin.snoc] using he
  rw [hformula] at hn
  exact hn

/-- Lower/upper exact rational enclosures for the full 16-entry sum. -/
def hCornerLower (b : Box Coordinate) (part : Bool) : ℚ :=
  ∑ j : Fin 4, ∑ i : Fin 4, b.lower (.inl (i,j),part)

def hCornerUpper (b : Box Coordinate) (part : Bool) : ℚ :=
  ∑ j : Fin 4, ∑ i : Fin 4, b.upper (.inl (i,j),part)

theorem hCornerLower_sound (b : Box Coordinate) (t : Reduced)
    (hb : b.Contains (coordinates t)) (part : Bool) :
    (hCornerLower b part : ℝ) ≤
      ∑ j : Fin 4, ∑ i : Fin 4,
        if part then (t.P i j).im else (t.P i j).re := by
  simp only [hCornerLower, Rat.cast_sum]
  apply Finset.sum_le_sum
  intro j _
  apply Finset.sum_le_sum
  intro i _
  simpa [coordinates, value] using (hb (.inl (i,j),part)).1

theorem hCornerUpper_sound (b : Box Coordinate) (t : Reduced)
    (hb : b.Contains (coordinates t)) (part : Bool) :
    (∑ j : Fin 4, ∑ i : Fin 4,
      if part then (t.P i j).im else (t.P i j).re) ≤
      (hCornerUpper b part : ℝ) := by
  simp only [hCornerUpper, Rat.cast_sum]
  apply Finset.sum_le_sum
  intro j _
  apply Finset.sum_le_sum
  intro i _
  simpa [coordinates, value] using (hb (.inl (i,j),part)).2

def hCornerCenter (b : Box Coordinate) (part : Bool) : ℚ :=
  (hCornerLower b part + hCornerUpper b part) / 2 +
    (if part then 0 else 3)

def hCornerRadius (b : Box Coordinate) (part : Bool) : ℚ :=
  (hCornerUpper b part - hCornerLower b part) / 2

private theorem hCornerCenterRadius_sound (b : Box Coordinate) (t : Reduced)
    (hb : b.Contains (coordinates t)) :
    |(hCornerValue t).re - (hCornerCenter b false : ℝ)| ≤
      (hCornerRadius b false : ℝ) ∧
    |(hCornerValue t).im - (hCornerCenter b true : ℝ)| ≤
      (hCornerRadius b true : ℝ) := by
  constructor
  · have hr := midpoint_bound (hCornerLower b false) (hCornerUpper b false)
      (∑ j : Fin 4, ∑ i : Fin 4, (t.P i j).re)
      (by simpa using hCornerLower_sound b t hb false)
      (by simpa using hCornerUpper_sound b t hb false)
    have hshift :
        (hCornerValue t).re - (hCornerCenter b false : ℝ) =
          (∑ j : Fin 4, ∑ i : Fin 4, (t.P i j).re) -
            ((((hCornerLower b false + hCornerUpper b false) / 2 : ℚ) : ℝ)) := by
      simp [hCornerValue, hCornerCenter, Complex.add_re]
      ring
    rw [hshift]
    simpa only [hCornerRadius] using hr

  · have hi := midpoint_bound (hCornerLower b true) (hCornerUpper b true)
      (∑ j : Fin 4, ∑ i : Fin 4, (t.P i j).im)
      (by simpa using hCornerLower_sound b t hb true)
      (by simpa using hCornerUpper_sound b t hb true)
    have hshift :
        (hCornerValue t).im - (hCornerCenter b true : ℝ) =
          (∑ j : Fin 4, ∑ i : Fin 4, (t.P i j).im) -
            ((((hCornerLower b true + hCornerUpper b true) / 2 : ℚ) : ℝ)) := by
      simp [hCornerValue, hCornerCenter, Complex.add_im]
    rw [hshift]
    simpa only [hCornerRadius] using hi

/-- Radius estimates are rational and include every closed boundary point. -/
def hCornerNormSqUpper (b : Box Coordinate) : ℚ :=
  (|hCornerCenter b false| + hCornerRadius b false) ^ 2 +
  (|hCornerCenter b true| + hCornerRadius b true) ^ 2

def hCornerNormSqLower (b : Box Coordinate) : ℚ :=
  (max 0 (|hCornerCenter b false| - hCornerRadius b false)) ^ 2 +
  (max 0 (|hCornerCenter b true| - hCornerRadius b true)) ^ 2

def rejectHCorner (b : Box Coordinate) : Bool :=
  decide (hCornerNormSqUpper b < 1 ∨ 1 < hCornerNormSqLower b)


theorem rejectHCorner_sound (b : Box Coordinate) (t : Reduced)
    (hc : rejectHCorner b = true)
    (hb : b.Contains (coordinates t)) : ¬ Feasible t := by
  intro ht
  let z : ℂ := hCornerValue t
  have hunit : Complex.normSq z = 1 := hCorner_normSq t ht
  obtain ⟨hre, him⟩ := hCornerCenterRadius_sound b t hb
  have hu := QuantumAlgorithm.OpenQuestions.OrderedSearch.TiSdpBridge.normSq_le_of_translated_abs_le z
    (hCornerCenter b false) (hCornerCenter b true)
    (hCornerRadius b false) (hCornerRadius b true)
    (by simpa [z] using hre) (by simpa [z] using him)
  have hl := QuantumAlgorithm.OpenQuestions.OrderedSearch.TiSdpBridge.normSq_ge_of_translated_abs_le z
    (hCornerCenter b false) (hCornerCenter b true)
    (hCornerRadius b false) (hCornerRadius b true)
    (by simpa [z] using hre) (by simpa [z] using him)
  have hchoice : hCornerNormSqUpper b < 1 ∨ 1 < hCornerNormSqLower b :=
    of_decide_eq_true hc
  rcases hchoice with hinner | houter
  · have hrat : (hCornerNormSqUpper b : ℝ) < 1 := by exact_mod_cast hinner
    have hbound : Complex.normSq z ≤ (hCornerNormSqUpper b : ℝ) := by
      simpa [hCornerNormSqUpper] using hu
    linarith
  · have hrat : (1 : ℝ) < (hCornerNormSqLower b : ℝ) := by exact_mod_cast houter
    have hbound : (hCornerNormSqLower b : ℝ) ≤ Complex.normSq z := by
      simpa [hCornerNormSqLower] using hl
    linarith

/-- All nine affine H-boundary constraints and the prior K/L rule. -/
abbrev HCompleteWitness := HPlusMissingWitness ⊕ Unit

def rejectHComplete (b : Box Coordinate) : HCompleteWitness → Bool
  | .inl w => rejectHPlusMissing b w
  | .inr _ => rejectHCorner b

theorem rejectHComplete_sound (b : Box Coordinate)
    (w : HCompleteWitness) (t : Reduced)
    (hc : rejectHComplete b w = true)
    (hb : b.Contains (coordinates t)) : ¬ Feasible t := by
  rcases w with w | w
  · exact rejectHPlusMissing_sound b w t hc hb
  · exact rejectHCorner_sound b t hc hb

/-- Full root exclusion stays conditional on an ACTUAL accepted tree. -/
theorem not_fourBasesExist_of_hComplete_certificate
    (c : Certificate Coordinate HCompleteWitness)
    (hc : check rejectHComplete root c = true) :
    ¬ MUB.FourBasesExist :=
  not_fourBasesExist_of_certificate rejectHComplete
    rejectHComplete_sound c hc

end QuantumAlgorithm.MUBReducedCover
