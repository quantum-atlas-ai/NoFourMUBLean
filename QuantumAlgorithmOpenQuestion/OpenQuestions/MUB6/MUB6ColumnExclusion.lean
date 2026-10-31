import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.MUB6CoverCertificate
open QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision
open QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis
open QuantumAlgorithm.OpenQuestions.OrderedSearch.TiSdpBridge
open QuantumAlgorithm.OpenQuestions.OrderedSearch.TiSdpBridge.Box

/-! Exact rational joint-coordinate exclusion for column orthogonality. -/

namespace QuantumAlgorithm.MUBCover


open scoped Matrix

/-- Real product enclosure from two closed translated intervals. -/
theorem real_mul_deviation (x y cx cy rx ry : ℝ)
    (hx : |x - cx| ≤ rx) (hy : |y - cy| ≤ ry) :
    |x * y - cx * cy| ≤ rx * (|cy| + ry) + |cx| * ry := by
  have hyabs : |y| ≤ |cy| + ry := by
    calc
      |y| = |(y-cy)+cy| := by rw [sub_add_cancel]
      _ ≤ |y-cy| + |cy| := abs_add_le _ _
      _ ≤ |cy| + ry := by linarith
  have hrx : 0 ≤ rx := (abs_nonneg _).trans hx
  have h1 : |x-cx| * |y| ≤ rx * (|cy|+ry) := by
    calc
      _ ≤ rx * |y| := mul_le_mul_of_nonneg_right hx (abs_nonneg _)
      _ ≤ rx * (|cy|+ry) := mul_le_mul_of_nonneg_left hyabs hrx
  have h2 : |cx| * |y-cy| ≤ |cx| * ry :=
    mul_le_mul_of_nonneg_left hy (abs_nonneg cx)
  calc
    |x * y - cx * cy| = |(x-cx)*y + cx*(y-cy)| := by congr 1; ring
    _ ≤ |(x-cx)*y| + |cx*(y-cy)| := abs_add_le _ _
    _ = |x-cx| * |y| + |cx| * |y-cy| := by rw [abs_mul, abs_mul]
    _ ≤ rx * (|cy|+ry) + |cx| * ry := add_le_add h1 h2

/-- A rational lower bound for the product of two boxed real coordinates. -/
def mulLower (b : Box Coordinate) (p q : Coordinate) : ℚ :=
  center b p * center b q -
    (radius b p * (|center b q| + radius b q) +
      |center b p| * radius b q)

/-- The rational product enclosure remains sound at every closed-box face. -/
theorem mulLower_sound (b : Box Coordinate) (x : Coordinate → ℝ)
    (hb : b.Contains x) (p q : Coordinate) :
    (mulLower b p q : ℝ) ≤ x p * x q := by
  have hp := midpoint_bound (b.lower p) (b.upper p)
    (x p) (hb p).1 (hb p).2
  have hq := midpoint_bound (b.lower q) (b.upper q)
    (x q) (hb q).1 (hb q).2
  have hd := real_mul_deviation (x p) (x q)
    (center b p : ℝ) (center b q : ℝ)
    (radius b p : ℝ) (radius b q : ℝ) hp hq
  have hlo := (abs_le.mp hd).1
  dsimp [mulLower]
  push_cast
  linarith

/-- The two real products in one conjugate complex product. -/
def rowRealLower (b : Box Coordinate) (m : Fin 3)
    (i j r : Fin 6) : ℚ :=
  mulLower b ((m, r, i), false) ((m, r, j), false) +
  mulLower b ((m, r, i), true) ((m, r, j), true)

/-- Rational bound on Re of the complete six-row Hermitian column product. -/
def columnRealLower (b : Box Coordinate) (m : Fin 3)
    (i j : Fin 6) : ℚ :=
  ∑ r : Fin 6, rowRealLower b m i j r

noncomputable def selected (t : Triple) (m : Fin 3) :
    Matrix (Fin 6) (Fin 6) ℂ :=
  if m = 0 then t.U else if m = 1 then t.V else t.W

theorem selected_unitary (t : Triple) (ht : Feasible t)
    (m : Fin 3) : selected t m ∈ Matrix.unitaryGroup (Fin 6) ℂ := by
  rcases ht with ⟨hU, hV, hW, _, _, _, _, _, _⟩
  fin_cases m
  · simpa [selected] using hU
  · simpa [selected] using hV
  · simpa [selected] using hW

theorem entry_selected (t : Triple) (m : Fin 3) (r i : Fin 6) :
    entry t (m, r, i) = selected t m r i := rfl

/-- The paired rational products bound the real part of each complex product. -/
theorem rowRealLower_sound (b : Box Coordinate) (t : Triple)
    (hb : b.Contains (coordinates t)) (m : Fin 3) (i j r : Fin 6) :
    (rowRealLower b m i j r : ℝ) ≤
      (entry t (m, r, i)).re * (entry t (m, r, j)).re +
      (entry t (m, r, i)).im * (entry t (m, r, j)).im := by
  have hr := mulLower_sound b (coordinates t) hb
    ((m,r,i),false) ((m,r,j),false)
  have hi := mulLower_sound b (coordinates t) hb
    ((m,r,i),true) ((m,r,j),true)
  simpa only [rowRealLower, Rat.cast_add, coordinates, ite_false, ite_true]
    using add_le_add hr hi
/-- A lower bound for the real part of the entire six-term inner product. -/
theorem columnRealLower_sound (b : Box Coordinate) (t : Triple)
    (hb : b.Contains (coordinates t)) (m : Fin 3) (i j : Fin 6) :
    (columnRealLower b m i j : ℝ) ≤
      ∑ r : Fin 6,
        ((entry t (m,r,i)).re * (entry t (m,r,j)).re +
         (entry t (m,r,i)).im * (entry t (m,r,j)).im) := by
  rw [columnRealLower, Rat.cast_sum]
  exact Finset.sum_le_sum (by
    intro r _
    exact rowRealLower_sound b t hb m i j r)

/-- The real Hermitian overlap of different columns of a unitary vanishes. -/
theorem unitary_column_real_zero (t : Triple) (ht : Feasible t)
    (m : Fin 3) (i j : Fin 6) (hij : i ≠ j) :
    (∑ r : Fin 6,
      ((entry t (m,r,i)).re * (entry t (m,r,j)).re +
       (entry t (m,r,i)).im * (entry t (m,r,j)).im)) = 0 := by
  have hor := QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.orthonormalColumns_of_unitary (selected t m)
    (selected_unitary t ht m)
  have hzero : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner (fun r => selected t m r i)
      (fun r => selected t m r j) = 0 := by
    simpa [QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.OrthonormalColumns, hij] using hor i j
  rw [inner_apply] at hzero
  have hr := congrArg Complex.re hzero
  simpa [entry_selected, Complex.mul_re, RCLike.star_def] using hr

/-- One decidable proof rule: an off-diagonal column overlap cannot be zero. -/
def rejectColumn (b : Box Coordinate) (m : Fin 3) (i j : Fin 6) : Bool :=
  decide (i ≠ j ∧ 0 < columnRealLower b m i j)

/-- Full-box soundness, with no hypothesis about other matrices or a phase grid. -/
theorem rejectColumn_sound (b : Box Coordinate) (m : Fin 3)
    (i j : Fin 6) (t : Triple)
    (hc : rejectColumn b m i j = true)
    (hb : b.Contains (coordinates t)) : ¬ Feasible t := by
  rcases (of_decide_eq_true hc) with ⟨hij, hq⟩
  intro ht
  have hr : (0 : ℝ) < (columnRealLower b m i j : ℝ) := by
    exact_mod_cast hq
  have hl := columnRealLower_sound b t hb m i j
  have hz := unitary_column_real_zero t ht m i j hij
  linarith

/-- Either an entry-norm obstruction or an off-diagonal column obstruction. -/
abbrev CoupledWitness := Entry ⊕ (Fin 3 × Fin 6 × Fin 6)

def rejectCoupled (b : Box Coordinate) (w : CoupledWitness) : Bool :=
  match w with
  | .inl e => rejectEntry b e
  | .inr (m,i,j) => rejectColumn b m i j

theorem rejectCoupled_sound (b : Box Coordinate) (w : CoupledWitness)
    (t : Triple) (hc : rejectCoupled b w = true)
    (hb : b.Contains (coordinates t)) : ¬ Feasible t := by
  cases w with
  | inl e =>
    exact rejectEntry_sound b e t (by simpa [rejectCoupled] using hc) hb
  | inr w =>
    rcases w with ⟨m, i, j⟩
    exact rejectColumn_sound b m i j t
      (by simpa [rejectCoupled] using hc) hb

/-- Conditional global theorem: still requires an actually accepted root tree. -/
theorem not_fourBasesExist_of_coupled_certificate
    (c : Certificate Coordinate CoupledWitness)
    (hc : check rejectCoupled root c = true) : ¬ MUB.FourBasesExist :=
  not_fourBasesExist_of_certificate rejectCoupled rejectCoupled_sound c hc

end QuantumAlgorithm.MUBCover
