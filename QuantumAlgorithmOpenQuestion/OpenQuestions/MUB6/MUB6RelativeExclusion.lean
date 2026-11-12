import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.MUB6ColumnBilateral
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.UnbiasedBases.ThreeBasis.MutuallyUnbiased
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open QatlibDev.OpenQuestions.OrderedSearch.TiSdpBridge

/-!
# Checked cross-matrix overlap intervals

All real/imaginary bounds use the same 216-coordinate closed box. Relative
products UᴴV, UᴴW, VᴴW are derived expressions, not independent inputs.
No complete root certificate is asserted.
-/

namespace Qatlib.MUBCover


open scoped Matrix

/-- The actual (m,n) relative matrix entry, with m,n among U,V,W. -/
noncomputable def relativeOverlap (t : Triple) (m n : Fin 3)
    (i j : Fin 6) : ℂ :=
  ((selected t m)ᴴ * selected t n) i j

/-- Real part of the relative Hermitian product in the original model. -/
theorem relativeOverlap_re (t : Triple) (m n : Fin 3) (i j : Fin 6) :
    (relativeOverlap t m n i j).re =
      ∑ r : Fin 6,
        ((entry t (m,r,i)).re * (entry t (n,r,j)).re +
         (entry t (m,r,i)).im * (entry t (n,r,j)).im) := by
  change (((selected t m)ᴴ * selected t n) i j).re = _
  rw [← Qatlib.Concepts.UnbiasedBases.ThreeBasis.inner_matrixColumns]
  simp [inner_apply, Complex.mul_re, entry_selected]

/-- Imaginary sign respects conjugate linearity of the first column. -/
theorem relativeOverlap_im (t : Triple) (m n : Fin 3) (i j : Fin 6) :
    (relativeOverlap t m n i j).im =
      ∑ r : Fin 6,
        ((entry t (m,r,i)).re * (entry t (n,r,j)).im -
         (entry t (m,r,i)).im * (entry t (n,r,j)).re) := by
  change (((selected t m)ᴴ * selected t n) i j).im = _
  rw [← Qatlib.Concepts.UnbiasedBases.ThreeBasis.inner_matrixColumns]
  simp [inner_apply, Complex.mul_im, entry_selected, sub_eq_add_neg]

/-- Exact real component lower endpoint for every cross-matrix entry. -/
def relativeRealLower (b : Box Coordinate) (m n : Fin 3)
    (i j : Fin 6) : ℚ :=
  ∑ r : Fin 6,
    (mulLower b ((m,r,i),false) ((n,r,j),false) +
     mulLower b ((m,r,i),true) ((n,r,j),true))

def relativeRealUpper (b : Box Coordinate) (m n : Fin 3)
    (i j : Fin 6) : ℚ :=
  ∑ r : Fin 6,
    (mulUpper b ((m,r,i),false) ((n,r,j),false) +
     mulUpper b ((m,r,i),true) ((n,r,j),true))

def relativeImagLower (b : Box Coordinate) (m n : Fin 3)
    (i j : Fin 6) : ℚ :=
  ∑ r : Fin 6,
    (mulLower b ((m,r,i),false) ((n,r,j),true) -
     mulUpper b ((m,r,i),true) ((n,r,j),false))

def relativeImagUpper (b : Box Coordinate) (m n : Fin 3)
    (i j : Fin 6) : ℚ :=
  ∑ r : Fin 6,
    (mulUpper b ((m,r,i),false) ((n,r,j),true) -
     mulLower b ((m,r,i),true) ((n,r,j),false))

/-- Exact closed-box interval bounds on the real part of A_mᴴ A_n. -/
theorem relativeRealLower_sound (b : Box Coordinate) (t : Triple)
    (hb : b.Contains (coordinates t)) (m n : Fin 3) (i j : Fin 6) :
    (relativeRealLower b m n i j : ℝ) ≤ (relativeOverlap t m n i j).re := by
  rw [relativeOverlap_re, relativeRealLower, Rat.cast_sum]
  apply Finset.sum_le_sum
  intro r _
  have hr := mulLower_sound b (coordinates t) hb
    ((m,r,i),false) ((n,r,j),false)
  have hi := mulLower_sound b (coordinates t) hb
    ((m,r,i),true) ((n,r,j),true)
  simpa only [Rat.cast_add, coordinates, Bool.false_eq_true, ite_false, ite_true]
    using add_le_add hr hi

theorem relativeRealUpper_sound (b : Box Coordinate) (t : Triple)
    (hb : b.Contains (coordinates t)) (m n : Fin 3) (i j : Fin 6) :
    (relativeOverlap t m n i j).re ≤ (relativeRealUpper b m n i j : ℝ) := by
  rw [relativeOverlap_re, relativeRealUpper, Rat.cast_sum]
  apply Finset.sum_le_sum
  intro r _
  have hr := mulUpper_sound b (coordinates t) hb
    ((m,r,i),false) ((n,r,j),false)
  have hi := mulUpper_sound b (coordinates t) hb
    ((m,r,i),true) ((n,r,j),true)
  simpa only [Rat.cast_add, coordinates, Bool.false_eq_true, ite_false, ite_true]
    using add_le_add hr hi

/-- Exact closed-box interval bounds on the imaginary part of A_mᴴ A_n. -/
theorem relativeImagLower_sound (b : Box Coordinate) (t : Triple)
    (hb : b.Contains (coordinates t)) (m n : Fin 3) (i j : Fin 6) :
    (relativeImagLower b m n i j : ℝ) ≤ (relativeOverlap t m n i j).im := by
  rw [relativeOverlap_im, relativeImagLower, Rat.cast_sum]
  apply Finset.sum_le_sum
  intro r _
  have h1 := mulLower_sound b (coordinates t) hb
    ((m,r,i),false) ((n,r,j),true)
  have h2 := mulUpper_sound b (coordinates t) hb
    ((m,r,i),true) ((n,r,j),false)
  simpa only [Rat.cast_sub, coordinates, Bool.false_eq_true, ite_false, ite_true]
    using sub_le_sub h1 h2

theorem relativeImagUpper_sound (b : Box Coordinate) (t : Triple)
    (hb : b.Contains (coordinates t)) (m n : Fin 3) (i j : Fin 6) :
    (relativeOverlap t m n i j).im ≤ (relativeImagUpper b m n i j : ℝ) := by
  rw [relativeOverlap_im, relativeImagUpper, Rat.cast_sum]
  apply Finset.sum_le_sum
  intro r _
  have h1 := mulUpper_sound b (coordinates t) hb
    ((m,r,i),false) ((n,r,j),true)
  have h2 := mulLower_sound b (coordinates t) hb
    ((m,r,i),true) ((n,r,j),false)
  simpa only [Rat.cast_sub, coordinates, Bool.false_eq_true, ite_false, ite_true]
    using sub_le_sub h1 h2

/-- The actual MUB triple requires 1/6 normSq in every strictly ordered pair. -/
theorem relativeOverlap_normSq (t : Triple) (ht : Feasible t)
    (m n : Fin 3) (hmn : m.val < n.val) (i j : Fin 6) :
    Complex.normSq (relativeOverlap t m n i j) = (1 : ℝ) / 6 := by
  rcases ht with ⟨_, _, _, _, _, _, huv, huw, hvw⟩
  fin_cases m <;> fin_cases n
  all_goals norm_num at hmn
  all_goals first
    | simpa [relativeOverlap, selected] using huv i j
    | simpa [relativeOverlap, selected] using huw i j
    | simpa [relativeOverlap, selected] using hvw i j

/-- Exact rational test on derived cross-matrix intervals. The product matrix
    is NOT a new independent variable, and reversed/equal pairs are rejected. -/
def rejectRelative (b : Box Coordinate) (m n : Fin 3)
    (i j : Fin 6) : Bool :=
  decide (m.val < n.val) &&
    ComplexBox.rejectsUnbiased6TranslatedEither
      ((relativeRealLower b m n i j + relativeRealUpper b m n i j) / 2)
      ((relativeImagLower b m n i j + relativeImagUpper b m n i j) / 2)
      ((relativeRealUpper b m n i j - relativeRealLower b m n i j) / 2)
      ((relativeImagUpper b m n i j - relativeImagLower b m n i j) / 2)

/-- Acceptance of a relative normSq check excludes any genuinely feasible triple. -/
theorem rejectRelative_sound (b : Box Coordinate) (m n : Fin 3)
    (i j : Fin 6) (t : Triple)
    (hc : rejectRelative b m n i j = true)
    (hb : b.Contains (coordinates t)) : ¬ Feasible t := by
  simp only [rejectRelative, Bool.and_eq_true] at hc
  obtain ⟨horder, hcert⟩ := hc
  have hmn : m.val < n.val := of_decide_eq_true horder
  have hre := midpoint_bound
    (relativeRealLower b m n i j) (relativeRealUpper b m n i j)
    (relativeOverlap t m n i j).re
    (relativeRealLower_sound b t hb m n i j)
    (relativeRealUpper_sound b t hb m n i j)
  have him := midpoint_bound
    (relativeImagLower b m n i j) (relativeImagUpper b m n i j)
    (relativeOverlap t m n i j).im
    (relativeImagLower_sound b t hb m n i j)
    (relativeImagUpper_sound b t hb m n i j)
  have hexclude := ComplexBox.rejectsUnbiased6TranslatedEither_sound
    hcert (relativeOverlap t m n i j) hre him
  intro ht
  exact hexclude (relativeOverlap_normSq t ht m n hmn i j)

/-- Preserve all G14 checks while adding genuine pairwise relative-matrix norms. -/
abbrev RelativeWitness := Fin 3 × Fin 3 × Fin 6 × Fin 6
abbrev ExtendedWitness := CoupledWitness ⊕ RelativeWitness

def rejectExtended (b : Box Coordinate) (w : ExtendedWitness) : Bool :=
  match w with
  | .inl old => rejectCoupledBilateral b old
  | .inr (m,n,i,j) => rejectRelative b m n i j

theorem rejectExtended_sound (b : Box Coordinate) (w : ExtendedWitness)
    (t : Triple) (hc : rejectExtended b w = true)
    (hb : b.Contains (coordinates t)) : ¬ Feasible t := by
  cases w with
  | inl old =>
    exact rejectCoupledBilateral_sound b old t
      (by simpa [rejectExtended] using hc) hb
  | inr w =>
    rcases w with ⟨m,n,i,j⟩
    exact rejectRelative_sound b m n i j t
      (by simpa [rejectExtended] using hc) hb

/-- A full-root certificate is still a REQUIRED input, not a claim of existence. -/
theorem not_fourBasesExist_of_extended_certificate
    (c : Certificate Coordinate ExtendedWitness)
    (hc : check rejectExtended root c = true) :
    ¬ MUB.FourBasesExist :=
  not_fourBasesExist_of_certificate rejectExtended rejectExtended_sound c hc

end Qatlib.MUBCover
