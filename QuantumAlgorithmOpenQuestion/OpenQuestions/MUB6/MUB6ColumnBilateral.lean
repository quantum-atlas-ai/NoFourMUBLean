import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.MUB6ColumnExclusion
open QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision
open QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis
open QuantumAlgorithm.OpenQuestions.OrderedSearch.TiSdpBridge
open QuantumAlgorithm.OpenQuestions.OrderedSearch.TiSdpBridge.Box

/-!
Exact bilateral interval checks for all six terms of a Hermitian column overlap.
The matrix model, 216-dimensional domain and closed-box semantics are unchanged.
This is a local leaf rule, not an accepted full-root MUB6 certificate.
-/

namespace QuantumAlgorithm.MUBCover


open scoped Matrix

/-- Rational upper enclosure of the product of two boxed real coordinates. -/
def mulUpper (b : Box Coordinate) (p q : Coordinate) : ℚ :=
  center b p * center b q +
    (radius b p * (|center b q| + radius b q) +
      |center b p| * radius b q)

/-- The upper endpoint is valid on every closed face. -/
theorem mulUpper_sound (b : Box Coordinate) (x : Coordinate → ℝ)
    (hb : b.Contains x) (p q : Coordinate) :
    x p * x q ≤ (mulUpper b p q : ℝ) := by
  have hp := midpoint_bound (b.lower p) (b.upper p)
    (x p) (hb p).1 (hb p).2
  have hq := midpoint_bound (b.lower q) (b.upper q)
    (x q) (hb q).1 (hb q).2
  have hd := real_mul_deviation (x p) (x q)
    (center b p : ℝ) (center b q : ℝ)
    (radius b p : ℝ) (radius b q : ℝ) hp hq
  have hhi := (abs_le.mp hd).2
  dsimp [mulUpper]
  push_cast
  linarith

/-- Upper enclosure of the REAL conjugate-product row term. -/
def rowRealUpper (b : Box Coordinate) (m : Fin 3)
    (i j r : Fin 6) : ℚ :=
  mulUpper b ((m,r,i),false) ((m,r,j),false) +
    mulUpper b ((m,r,i),true) ((m,r,j),true)

def columnRealUpper (b : Box Coordinate) (m : Fin 3)
    (i j : Fin 6) : ℚ :=
  ∑ r : Fin 6, rowRealUpper b m i j r

theorem rowRealUpper_sound (b : Box Coordinate) (t : Triple)
    (hb : b.Contains (coordinates t)) (m : Fin 3) (i j r : Fin 6) :
    (entry t (m,r,i)).re * (entry t (m,r,j)).re +
      (entry t (m,r,i)).im * (entry t (m,r,j)).im ≤
      (rowRealUpper b m i j r : ℝ) := by
  have hr := mulUpper_sound b (coordinates t) hb
    ((m,r,i),false) ((m,r,j),false)
  have hi := mulUpper_sound b (coordinates t) hb
    ((m,r,i),true) ((m,r,j),true)
  simpa only [rowRealUpper, Rat.cast_add, coordinates, ite_false, ite_true]
    using add_le_add hr hi

theorem columnRealUpper_sound (b : Box Coordinate) (t : Triple)
    (hb : b.Contains (coordinates t)) (m : Fin 3) (i j : Fin 6) :
    (∑ r : Fin 6,
      ((entry t (m,r,i)).re * (entry t (m,r,j)).re +
       (entry t (m,r,i)).im * (entry t (m,r,j)).im)) ≤
      (columnRealUpper b m i j : ℝ) := by
  rw [columnRealUpper, Rat.cast_sum]
  exact Finset.sum_le_sum (by
    intro r _
    exact rowRealUpper_sound b t hb m i j r)

/-- Imaginary conjugate product is x.re*y.im - x.im*y.re. -/
def rowImagLower (b : Box Coordinate) (m : Fin 3)
    (i j r : Fin 6) : ℚ :=
  mulLower b ((m,r,i),false) ((m,r,j),true) -
    mulUpper b ((m,r,i),true) ((m,r,j),false)

def rowImagUpper (b : Box Coordinate) (m : Fin 3)
    (i j r : Fin 6) : ℚ :=
  mulUpper b ((m,r,i),false) ((m,r,j),true) -
    mulLower b ((m,r,i),true) ((m,r,j),false)

def columnImagLower (b : Box Coordinate) (m : Fin 3)
    (i j : Fin 6) : ℚ :=
  ∑ r : Fin 6, rowImagLower b m i j r

def columnImagUpper (b : Box Coordinate) (m : Fin 3)
    (i j : Fin 6) : ℚ :=
  ∑ r : Fin 6, rowImagUpper b m i j r

theorem rowImagLower_sound (b : Box Coordinate) (t : Triple)
    (hb : b.Contains (coordinates t)) (m : Fin 3) (i j r : Fin 6) :
    (rowImagLower b m i j r : ℝ) ≤
      (entry t (m,r,i)).re * (entry t (m,r,j)).im -
      (entry t (m,r,i)).im * (entry t (m,r,j)).re := by
  have h1 := mulLower_sound b (coordinates t) hb
    ((m,r,i),false) ((m,r,j),true)
  have h2 := mulUpper_sound b (coordinates t) hb
    ((m,r,i),true) ((m,r,j),false)
  simpa only [rowImagLower, Rat.cast_sub, coordinates, ite_false, ite_true]
    using sub_le_sub h1 h2

theorem rowImagUpper_sound (b : Box Coordinate) (t : Triple)
    (hb : b.Contains (coordinates t)) (m : Fin 3) (i j r : Fin 6) :
    (entry t (m,r,i)).re * (entry t (m,r,j)).im -
      (entry t (m,r,i)).im * (entry t (m,r,j)).re ≤
      (rowImagUpper b m i j r : ℝ) := by
  have h1 := mulUpper_sound b (coordinates t) hb
    ((m,r,i),false) ((m,r,j),true)
  have h2 := mulLower_sound b (coordinates t) hb
    ((m,r,i),true) ((m,r,j),false)
  simpa only [rowImagUpper, Rat.cast_sub, coordinates, ite_false, ite_true]
    using sub_le_sub h1 h2

theorem columnImagLower_sound (b : Box Coordinate) (t : Triple)
    (hb : b.Contains (coordinates t)) (m : Fin 3) (i j : Fin 6) :
    (columnImagLower b m i j : ℝ) ≤
      ∑ r : Fin 6,
        ((entry t (m,r,i)).re * (entry t (m,r,j)).im -
         (entry t (m,r,i)).im * (entry t (m,r,j)).re) := by
  rw [columnImagLower, Rat.cast_sum]
  exact Finset.sum_le_sum (by
    intro r _
    exact rowImagLower_sound b t hb m i j r)

theorem columnImagUpper_sound (b : Box Coordinate) (t : Triple)
    (hb : b.Contains (coordinates t)) (m : Fin 3) (i j : Fin 6) :
    (∑ r : Fin 6,
      ((entry t (m,r,i)).re * (entry t (m,r,j)).im -
       (entry t (m,r,i)).im * (entry t (m,r,j)).re)) ≤
       (columnImagUpper b m i j : ℝ) := by
  rw [columnImagUpper, Rat.cast_sum]
  exact Finset.sum_le_sum (by
    intro r _
    exact rowImagUpper_sound b t hb m i j r)

/-- A genuine unitary makes every imaginary off-diagonal Hermitian overlap zero. -/
theorem unitary_column_imag_zero (t : Triple) (ht : Feasible t)
    (m : Fin 3) (i j : Fin 6) (hij : i ≠ j) :
    (∑ r : Fin 6,
      ((entry t (m,r,i)).re * (entry t (m,r,j)).im -
       (entry t (m,r,i)).im * (entry t (m,r,j)).re)) = 0 := by
  have hor := QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.orthonormalColumns_of_unitary (selected t m)
    (selected_unitary t ht m)
  have hzero : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner (fun r => selected t m r i)
      (fun r => selected t m r j) = 0 := by
    simpa [QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.OrthonormalColumns, hij] using hor i j
  rw [inner_apply] at hzero
  have hi := congrArg Complex.im hzero
  simpa [entry_selected, Complex.mul_im, RCLike.star_def,
    ← Finset.sum_sub_distrib] using hi

/-- Strict separation of either overlap component from zero rejects the
    entire joint box. Diagonal pairs cannot be rejected. -/
def rejectColumnBilateral (b : Box Coordinate) (m : Fin 3)
    (i j : Fin 6) : Bool :=
  decide (i ≠ j ∧
    (0 < columnRealLower b m i j ∨ columnRealUpper b m i j < 0 ∨
     0 < columnImagLower b m i j ∨ columnImagUpper b m i j < 0))

theorem rejectColumnBilateral_sound (b : Box Coordinate)
    (m : Fin 3) (i j : Fin 6) (t : Triple)
    (hc : rejectColumnBilateral b m i j = true)
    (hb : b.Contains (coordinates t)) : ¬ Feasible t := by
  rcases (of_decide_eq_true hc) with ⟨hij, hbad⟩
  intro ht
  have hzr := unitary_column_real_zero t ht m i j hij
  have hzi := unitary_column_imag_zero t ht m i j hij
  rcases hbad with hlow | hhigh | hilow | hihigh
  · have hh : (0 : ℝ) < (columnRealLower b m i j : ℝ) := by
      exact_mod_cast hlow
    have hbnd := columnRealLower_sound b t hb m i j
    linarith
  · have hh : (columnRealUpper b m i j : ℝ) < 0 := by
      exact_mod_cast hhigh
    have hbnd := columnRealUpper_sound b t hb m i j
    linarith
  · have hh : (0 : ℝ) < (columnImagLower b m i j : ℝ) := by
      exact_mod_cast hilow
    have hbnd := columnImagLower_sound b t hb m i j
    linarith
  · have hh : (columnImagUpper b m i j : ℝ) < 0 := by
      exact_mod_cast hihigh
    have hbnd := columnImagUpper_sound b t hb m i j
    linarith

/-- Preserve the G13 coupled-witness format and the entry-norm rule. -/
def rejectCoupledBilateral (b : Box Coordinate)
    (w : CoupledWitness) : Bool :=
  match w with
  | .inl e => rejectEntry b e
  | .inr (m,i,j) => rejectColumnBilateral b m i j

theorem rejectCoupledBilateral_sound (b : Box Coordinate)
    (w : CoupledWitness) (t : Triple)
    (hc : rejectCoupledBilateral b w = true)
    (hb : b.Contains (coordinates t)) : ¬ Feasible t := by
  cases w with
  | inl e =>
      exact rejectEntry_sound b e t
        (by simpa [rejectCoupledBilateral] using hc) hb
  | inr w =>
      rcases w with ⟨m,i,j⟩
      exact rejectColumnBilateral_sound b m i j t
        (by simpa [rejectCoupledBilateral] using hc) hb

/-- Still conditional on a genuinely accepted full-root certificate. -/
theorem not_fourBasesExist_of_bilateral_certificate
    (c : Certificate Coordinate CoupledWitness)
    (hc : check rejectCoupledBilateral root c = true) :
    ¬ MUB.FourBasesExist :=
  not_fourBasesExist_of_certificate
    rejectCoupledBilateral rejectCoupledBilateral_sound c hc

end QuantumAlgorithm.MUBCover
