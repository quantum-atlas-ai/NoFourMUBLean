import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.ComplexHadamardLinear
import QuantumAlgorithm.OpenQuestions.OrderedSearch.TiSdpBridge.RationalBoxCover.RationalBoxCover
open QuantumAlgorithm.OpenQuestions.OrderedSearch.TiSdpBridge
open QuantumAlgorithm.OpenQuestions.OrderedSearch.TiSdpBridge.Box

/-!
# Exact closed-box certificates on the lossless 132-real MUB6 model

The retained 16+25+25 complex variables are independent coordinates of
the search space, not independent MUB constraints. Eliminated Hadamard
entries remain explicit affine functions in the complete feasible predicate.
No accepting certificate for the full root is supplied here.
-/

namespace QuantumAlgorithm.MUBReducedCover



abbrev Slot :=
  (Fin 4 × Fin 4) ⊕ ((Fin 5 × Fin 5) ⊕ (Fin 5 × Fin 5))
abbrev Coordinate := Slot × Bool

structure Reduced where
  P : Matrix (Fin 4) (Fin 4) ℂ
  Y : Matrix (Fin 5) (Fin 5) ℂ
  Z : Matrix (Fin 5) (Fin 5) ℂ

def Feasible (t : Reduced) : Prop :=
  MUB.ReducedHadamardSystem132 t.P t.Y t.Z
noncomputable def value (t : Reduced) : Slot → ℂ
  | .inl (i,j) => t.P i j
  | .inr (.inl (i,j)) => t.Y i j
  | .inr (.inr (i,j)) => t.Z i j

/-- The Boolean tag selects the imaginary component when true. -/
noncomputable def coordinates (t : Reduced) (p : Coordinate) : ℝ :=
  if p.2 then (value t p.1).im else (value t p.1).re

def root : Box Coordinate := ⟨fun _ => -1, fun _ => 1⟩

/-- All 66 retained complex coordinates of any exact solution lie in
    the rational closed 132-dimensional cube, including its boundary. -/
theorem root_contains (t : Reduced) (ht : Feasible t) :
    root.Contains (coordinates t) := by
  obtain ⟨hp,hy,hz⟩ := MUB.reduced132_component_bounds ht
  intro ⟨s,part⟩
  cases s with
  | inl p =>
    rcases p with ⟨i,j⟩
    cases part with
    | false => simpa [root, coordinates, value] using abs_le.mp (hp i j).1
    | true => simpa [root, coordinates, value] using abs_le.mp (hp i j).2
  | inr p =>
    cases p with
    | inl q =>
      rcases q with ⟨i,j⟩
      cases part with
      | false => simpa [root, coordinates, value] using abs_le.mp (hy i j).1
      | true => simpa [root, coordinates, value] using abs_le.mp (hy i j).2
    | inr q =>
      rcases q with ⟨i,j⟩
      cases part with
      | false => simpa [root, coordinates, value] using abs_le.mp (hz i j).1
      | true => simpa [root, coordinates, value] using abs_le.mp (hz i j).2

/-- An actual accepted 132-coordinate certificate excludes the unrestricted
    four-basis existence proposition. There is no assumed cover hypothesis. -/
theorem not_fourBasesExist_of_certificate {ω : Type*}
    (reject : Box Coordinate → ω → Bool)
    (local_sound : ∀ b w t, reject b w = true →
      b.Contains (coordinates t) → ¬ Feasible t)
    (c : Certificate Coordinate ω)
    (hc : check reject root c = true) : ¬ MUB.FourBasesExist := by
  intro hfour
  obtain ⟨P,Y,Z,h⟩ := MUB.fourBasesExist_iff_linear132.mp hfour
  let t : Reduced := ⟨P,Y,Z⟩
  exact check_sound coordinates Feasible reject local_sound c root hc t
    (root_contains t h) h

/-- A missing final-column entry in the K or L Hadamard matrix.
    Boolean true selects L, false selects K. -/
abbrev RowWitness := Bool × Fin 5

def rowSlot (w : RowWitness) (j : Fin 5) : Slot :=
  if w.1 then .inr (.inr (w.2,j)) else .inr (.inl (w.2,j))

noncomputable def rowValue (t : Reduced) (w : RowWitness) (j : Fin 5) : ℂ :=
  if w.1 then t.Z w.2 j else t.Y w.2 j

theorem coordinates_row (t : Reduced) (w : RowWitness)
    (j : Fin 5) (part : Bool) :
    coordinates t (rowSlot w j, part) =
      if part then (rowValue t w j).im else (rowValue t w j).re := by
  rcases w with ⟨which,i⟩
  cases which <;> cases part <;> rfl

/-- The eliminated last column is the negative of the five retained entries. -/
theorem missing_last_normSq (t : Reduced) (h : Feasible t)
    (w : RowWitness) :
    Complex.normSq (-(∑ j : Fin 5, rowValue t w j)) = 1 := by
  rcases w with ⟨which,i⟩
  cases which with
  | false =>
    have he := (MUB.reducedHadamardSystem_normSq h).2.1 i (Fin.last 5)
    simpa [rowValue, MUB.fillOtherRows, Fin.snoc] using he
  | true =>
    have he := (MUB.reducedHadamardSystem_normSq h).2.2 i (Fin.last 5)
    simpa [rowValue, MUB.fillOtherRows, Fin.snoc] using he

/-- Exact necessary real/imaginary inequalities on the sum of a row's
    retained entries, from the unit modulus of the eliminated entry. -/
theorem missing_last_component_bounds (t : Reduced) (h : Feasible t)
    (w : RowWitness) :
    |∑ j : Fin 5, (rowValue t w j).re| ≤ 1 ∧
    |∑ j : Fin 5, (rowValue t w j).im| ≤ 1 := by
  have hs := MUB.component_bounds_of_normSq_one
    (-(∑ j : Fin 5, rowValue t w j)) (missing_last_normSq t h w)
  simpa only [Complex.neg_re, Complex.neg_im, map_sum, abs_neg] using hs

def rowLower (b : Box Coordinate) (w : RowWitness) (part : Bool) : ℚ :=
  ∑ j : Fin 5, b.lower (rowSlot w j, part)

def rowUpper (b : Box Coordinate) (w : RowWitness) (part : Bool) : ℚ :=
  ∑ j : Fin 5, b.upper (rowSlot w j, part)

/-- Rational lower enclosure for each real or imaginary five-term sum. -/
theorem rowLower_sound (b : Box Coordinate) (t : Reduced)
    (hb : b.Contains (coordinates t)) (w : RowWitness) (part : Bool) :
    (rowLower b w part : ℝ) ≤
      ∑ j : Fin 5, if part then (rowValue t w j).im else (rowValue t w j).re := by
  rw [rowLower, Rat.cast_sum]
  apply Finset.sum_le_sum
  intro j _
  simpa only [coordinates_row] using (hb (rowSlot w j, part)).1

theorem rowUpper_sound (b : Box Coordinate) (t : Reduced)
    (hb : b.Contains (coordinates t)) (w : RowWitness) (part : Bool) :
    (∑ j : Fin 5, if part then (rowValue t w j).im else (rowValue t w j).re) ≤
      (rowUpper b w part : ℝ) := by
  rw [rowUpper, Rat.cast_sum]
  apply Finset.sum_le_sum
  intro j _
  simpa only [coordinates_row] using (hb (rowSlot w j, part)).2

/-- Exact rejection: the sum of five retained components lies wholly outside
    [-1,1], so their forced last-column entry cannot have normSq one.
    Equality at an endpoint is NOT a rejection. -/
def rejectMissingLast (b : Box Coordinate) (w : RowWitness) : Bool :=
  decide ((1 : ℚ) < rowLower b w false ∨
    rowUpper b w false < (-1 : ℚ) ∨
    (1 : ℚ) < rowLower b w true ∨
    rowUpper b w true < (-1 : ℚ))

/-- Soundness of the exact affine-reconstruction leaf on EVERY closed box. -/
theorem rejectMissingLast_sound (b : Box Coordinate) (w : RowWitness)
    (t : Reduced) (hc : rejectMissingLast b w = true)
    (hb : b.Contains (coordinates t)) : ¬ Feasible t := by
  intro hf
  obtain ⟨hr,hi⟩ := missing_last_component_bounds t hf w
  have hrl : (rowLower b w false : ℝ) ≤
      ∑ j : Fin 5, (rowValue t w j).re := by
    simpa using rowLower_sound b t hb w false
  have hru : (∑ j : Fin 5, (rowValue t w j).re) ≤
      (rowUpper b w false : ℝ) := by
    simpa using rowUpper_sound b t hb w false
  have hil : (rowLower b w true : ℝ) ≤
      ∑ j : Fin 5, (rowValue t w j).im := by
    simpa using rowLower_sound b t hb w true
  have hiu : (∑ j : Fin 5, (rowValue t w j).im) ≤
      (rowUpper b w true : ℝ) := by
    simpa using rowUpper_sound b t hb w true
  simp only [rejectMissingLast] at hc
  have hd := of_decide_eq_true hc
  rcases hd with h | h | h | h
  · have hcast : (1 : ℝ) < (rowLower b w false : ℝ) := by
      exact_mod_cast h
    exact (not_lt_of_ge (abs_le.mp hr).2) (lt_of_lt_of_le hcast hrl)
  · have hcast : (rowUpper b w false : ℝ) < (-1 : ℝ) := by
      exact_mod_cast h
    exact (not_lt_of_ge (abs_le.mp hr).1) (lt_of_le_of_lt hru hcast)
  · have hcast : (1 : ℝ) < (rowLower b w true : ℝ) := by
      exact_mod_cast h
    exact (not_lt_of_ge (abs_le.mp hi).2) (lt_of_lt_of_le hcast hil)
  · have hcast : (rowUpper b w true : ℝ) < (-1 : ℝ) := by
      exact_mod_cast h
    exact (not_lt_of_ge (abs_le.mp hi).1) (lt_of_le_of_lt hiu hcast)

/-- A certificate must actually check on the WHOLE 132-coordinate root.
    The statement does not assert that any such certificate exists. -/
theorem not_fourBasesExist_of_missing_last_certificate
    (c : Certificate Coordinate RowWitness)
    (hc : check rejectMissingLast root c = true) :
    ¬ MUB.FourBasesExist :=
  not_fourBasesExist_of_certificate rejectMissingLast rejectMissingLast_sound c hc

end QuantumAlgorithm.MUBReducedCover
