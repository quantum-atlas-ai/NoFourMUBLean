import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.MUB6CanonicalCylinder
import Qatlib.Concepts.UnbiasedBases.ThreeBasis.MutuallyUnbiased
open Qatlib.Concepts.UnbiasedBases.ThreeBasis
set_option backward.isDefEq.respectTransparency false
open QatlibDev.OpenQuestions.Mub6Maximum.ThreeBasis
open QatlibDev.OpenQuestions.OrderedSearch.TiSdpBridge

/-! Nonvacuous anchoring and certified interchange of the two remaining matrices. -/
namespace Qatlib.MUBReducedCover.Canonical
open MUB
open scoped Matrix

/-- The exact algebraic canonical point is inside the cell, not just its rational center. -/
theorem canonical_fiber_mem (Z : Matrix (Fin 5) (Fin 5) ℂ)
    (hZ : ∀ i j, |(Z i j).re| ≤ 1 ∧ |(Z i j).im| ≤ 1) :
    cylinder.Contains (coordinates ⟨targetP,targetY,Z⟩) := by
  have htarget (a : ActiveSlot) (part : Bool) :
      ((max (-1) (center a part-halfWidth) : ℚ) : ℝ) ≤
        (if part then (target a).im else (target a).re) ∧
      (if part then (target a).im else (target a).re) ≤
        ((min 1 (center a part+halfWidth) : ℚ) : ℝ) := by
    have hn : Complex.normSq (target a) = 1 := by
      rcases a with ⟨i,j⟩ | ⟨i,j⟩
      · exact H_entry_normSq _ _
      · exact K_entry_normSq _ _
    have hc := component_bounds_of_normSq_one (target a) hn
    have he := abs_le.mp (center_accurate a part)
    have hw : (centerError : ℝ) ≤ (halfWidth : ℝ) := by norm_num [centerError,halfWidth]
    have hb : (-1 : ℝ) ≤ (if part then (target a).im else (target a).re) ∧
        (if part then (target a).im else (target a).re) ≤ 1 := by
      cases part <;> simp only [Bool.false_eq_true, if_false, if_true]
      · exact abs_le.mp hc.1
      · exact abs_le.mp hc.2
    push_cast
    exact ⟨max_le hb.1 (by linarith), le_min hb.2 (by linarith)⟩
  intro ⟨s,part⟩
  rcases s with a | (a | ⟨i,j⟩)
  · exact htarget (.inl a) part
  · exact htarget (.inr a) part
  · cases part
    · simpa [cylinder, coordinates, value] using abs_le.mp (hZ i j).1
    · simpa [cylinder, coordinates, value] using abs_le.mp (hZ i j).2

def swapOthers (t : Reduced) : Reduced := ⟨t.P,t.Z,t.Y⟩

def swapCoordinate : Coordinate → Coordinate
  | (.inl p,part) => (.inl p,part)
  | (.inr (.inl p),part) => (.inr (.inr p),part)
  | (.inr (.inr p),part) => (.inr (.inl p),part)

theorem swapCoordinate_involutive (p : Coordinate) :
    swapCoordinate (swapCoordinate p) = p := by
  rcases p with ⟨s,part⟩
  rcases s with a | (a | a) <;> rfl

theorem coordinates_swapOthers (t : Reduced) (p : Coordinate) :
    coordinates (swapOthers t) p = coordinates t (swapCoordinate p) := by
  rcases p with ⟨s,part⟩
  rcases s with a | (a | a) <;> rfl

/-- Preserve every Gram and every relative-product constraint, including the reversed pair. -/
theorem feasible_swapOthers (t : Reduced) (h : Feasible t) : Feasible (swapOthers t) := by
  have ht : IsHadamardTriple (reconstructFirst t.P)
    (reconstructOther t.Y) (reconstructOther t.Z) := h
  rcases ht with ⟨hA,hB,hC,nA,nB,nC,nAB,nAC,nBC⟩
  change IsHadamardTriple (reconstructFirst t.P) (reconstructOther t.Z) (reconstructOther t.Y)
  refine ⟨hA,hC,hB,nA,nC,nB,nAC,nAB,?_⟩
  intro i j
  rw [← inner_matrixColumns, normSq_inner_comm, inner_matrixColumns]
  exact nBC j i

def swapBox (b : Box Coordinate) : Box Coordinate where
  lower p := b.lower (swapCoordinate p)
  upper p := b.upper (swapCoordinate p)

theorem swapBox_involutive (b : Box Coordinate) : swapBox (swapBox b) = b := by
  cases b with
  | mk l u =>
    simp only [swapBox]
    congr 1 <;> funext p <;> simp only [swapCoordinate_involutive]

theorem swapBox_contains (b : Box Coordinate) (t : Reduced)
    (hb : b.Contains (coordinates t)) :
    (swapBox b).Contains (coordinates (swapOthers t)) := by
  intro p
  simpa only [swapBox, coordinates_swapOthers] using hb (swapCoordinate p)

def rejectEitherOrder (b : Box Coordinate) (reverse : Bool) : Bool :=
  if reverse then rejectCanonical (swapBox b) () else rejectCanonical b ()

theorem rejectEitherOrder_sound (b : Box Coordinate) (reverse : Bool) (t : Reduced)
    (hc : rejectEitherOrder b reverse = true) (hb : b.Contains (coordinates t)) :
    ¬ Feasible t := by
  cases reverse with
  | false => exact rejectCanonical_sound b () t hc hb
  | true =>
    intro ht
    exact rejectCanonical_sound (swapBox b) () (swapOthers t) hc
      (swapBox_contains b t hb) (feasible_swapOthers t ht)

/-- The swapped cylinder is also genuinely accepted, without narrowing the remaining block. -/
theorem swapped_cylinder_accepts : rejectEitherOrder (swapBox cylinder) true = true := by
  simpa [rejectEitherOrder, swapBox_involutive] using cylinder_accepts

theorem swapped_cylinder_excludes (t : Reduced)
    (ht : (swapBox cylinder).Contains (coordinates t)) : ¬ Feasible t :=
  rejectEitherOrder_sound (swapBox cylinder) true t swapped_cylinder_accepts ht

theorem swapped_canonical_fiber_mem (Y : Matrix (Fin 5) (Fin 5) ℂ)
    (hY : ∀ i j, |(Y i j).re| ≤ 1 ∧ |(Y i j).im| ≤ 1) :
    (swapBox cylinder).Contains (coordinates ⟨targetP,Y,targetY⟩) :=
  swapBox_contains cylinder ⟨targetP,targetY,Y⟩ (canonical_fiber_mem Y hY)

theorem root_neither_order (reverse : Bool) : rejectEitherOrder root reverse = false := by
  have hs : swapBox root = root := rfl
  cases reverse <;> simpa [rejectEitherOrder, hs] using root_not_accepted

/-- The two certificates are genuinely different: the first cylinder leaves Z unconstrained. -/
theorem cylinder_wrong_order : rejectEitherOrder cylinder true = false := by
  cases h : rejectEitherOrder cylinder true with
  | false => rfl
  | true =>
    have hc := (of_decide_eq_true h) (Sum.inr (0,0)) false
    have he : center (.inr (0,0)) false = (-1/2 : ℚ) := rfl
    have hh : (-1/2 : ℚ) - halfWidth ≤ -1 := by
      simpa only [he, swapBox, swapCoordinate, activeSlot, cylinder] using hc.1
    norm_num [halfWidth] at hh

/-- A point in the swapped canonical fiber is genuinely outside the first cylinder. -/
theorem swapped_zero_fiber_outside :
    ¬ cylinder.Contains (coordinates ⟨targetP,0,targetY⟩) := by
  intro h
  have hu := (h (.inr (.inl (0,0)),false)).2
  change (0 : ℝ) ≤ ((min 1 (center (.inr (0,0)) false + halfWidth) : ℚ) : ℝ) at hu
  have he : center (.inr (0,0)) false = (-1/2 : ℚ) := rfl
  rw [he] at hu
  norm_num [halfWidth] at hu

theorem not_fourBasesExist_of_either_order_certificate
    (c : Certificate Coordinate Bool) (hc : check rejectEitherOrder root c = true) :
    ¬ FourBasesExist :=
  not_fourBasesExist_of_certificate rejectEitherOrder rejectEitherOrder_sound c hc

end Qatlib.MUBReducedCover.Canonical
