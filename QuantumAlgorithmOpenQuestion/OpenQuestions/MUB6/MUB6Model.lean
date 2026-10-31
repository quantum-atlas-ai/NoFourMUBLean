import QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.MutuallyUnbiased.MutuallyUnbiased
open QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision
open QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis

/-! Research-specific six-dimensional four-basis reductions; not a public foundation. -/
namespace QuantumAlgorithm.MUB
open scoped Matrix

/-- The parent four-basis existence proposition, not asserted or negated here. -/
def FourBasesExist : Prop :=
  ∃ B : Fin 4 → Fin 6 → QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6), IsFamily B

/-- An exact, bidirectional reduction of the arbitrary-four-basis proposition.
    No Fourier-family or restricted-phase assumption is introduced. -/
theorem fourBasesExist_iff_firstKet :
    FourBasesExist ↔
      ∃ B : Fin 4 → Fin 6 → QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6),
        IsFamily B ∧ ∀ i, B 0 i = QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Ket i := by
  constructor
  · rintro ⟨B, hB⟩
    obtain ⟨U, _, hUB, h0⟩ := normalize_selected_basis B hB 0
    exact ⟨applyCommonUnitary U B, hUB, h0⟩
  · rintro ⟨B, hB, _⟩
    exact ⟨B, hB⟩


/-- Exact unrestricted first-Ket constraints on the other three column matrices.
    Includes all three relative products, not only their entries vs the first basis. -/
def IsUnbiasedTriple (U V W : Matrix (Fin 6) (Fin 6) ℂ) : Prop :=
  U ∈ Matrix.unitaryGroup (Fin 6) ℂ ∧
  V ∈ Matrix.unitaryGroup (Fin 6) ℂ ∧
  W ∈ Matrix.unitaryGroup (Fin 6) ℂ ∧
  (∀ i j, Complex.normSq (U i j) = (1 : ℝ) / 6) ∧
  (∀ i j, Complex.normSq (V i j) = (1 : ℝ) / 6) ∧
  (∀ i j, Complex.normSq (W i j) = (1 : ℝ) / 6) ∧
  (∀ i j, Complex.normSq ((Uᴴ * V) i j) = (1 : ℝ) / 6) ∧
  (∀ i j, Complex.normSq ((Uᴴ * W) i j) = (1 : ℝ) / 6) ∧
  (∀ i j, Complex.normSq ((Vᴴ * W) i j) = (1 : ℝ) / 6)

/-- A first-Ket four-MUB family yields three unitary matrices satisfying
    all six unbiasedness constraints, including the three relative products. -/
theorem unbiasedTriple_of_firstKet
    (B : Fin 4 → Fin 6 → QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6)) (hB : IsFamily B)
    (hzero : ∀ i, B 0 i = QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Ket i) :
    IsUnbiasedTriple (columnMatrix (B 1)) (columnMatrix (B 2))
      (columnMatrix (B 3)) := by
  refine ⟨columnMatrix_mem_unitary _ (hB.1 1),
    columnMatrix_mem_unitary _ (hB.1 2),
    columnMatrix_mem_unitary _ (hB.1 3), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    exact coordinate_normSq_of_ket_basis B hB 0 1 hzero (by decide) i j
  · intro i j
    exact coordinate_normSq_of_ket_basis B hB 0 2 hzero (by decide) i j
  · intro i j
    exact coordinate_normSq_of_ket_basis B hB 0 3 hzero (by decide) i j
  · intro i j
    rw [columnMatrix_conjTranspose_mul_apply]
    exact hB.2 1 2 (by decide) i j
  · intro i j
    rw [columnMatrix_conjTranspose_mul_apply]
    exact hB.2 1 3 (by decide) i j
  · intro i j
    rw [columnMatrix_conjTranspose_mul_apply]
    exact hB.2 2 3 (by decide) i j

/-- An unrestricted four-MUB witness necessarily yields a triple with all six
    exact matrix-overlap conditions, after a lossless common-unitary reduction. -/
theorem fourBasesExist_imp_unbiasedTriple :
    FourBasesExist →
      ∃ U V W : Matrix (Fin 6) (Fin 6) ℂ, IsUnbiasedTriple U V W := by
  rintro ⟨B, hB⟩
  obtain ⟨A, _, hC, hzero⟩ := normalize_selected_basis B hB 0
  let C := applyCommonUnitary A B
  exact ⟨columnMatrix (C 1), columnMatrix (C 2), columnMatrix (C 3),
    unbiasedTriple_of_firstKet C hC hzero⟩


/-- The four bases reconstructed from three arbitrary unitary matrices. -/
noncomputable def familyOfUnbiasedTriple
    (U V W : Matrix (Fin 6) (Fin 6) ℂ) :
    Fin 4 → Fin 6 → QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6) :=
  fun r j i =>
    if r = 0 then QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Ket j i
    else if r = 1 then U i j
    else if r = 2 then V i j
    else W i j

/-- Reconstruction from a unitary triple: all four column families are orthonormal. -/
theorem familyOfUnbiasedTriple_orthonormal
    (U V W : Matrix (Fin 6) (Fin 6) ℂ)
    (h : IsUnbiasedTriple U V W) :
    ∀ r, OrthonormalColumns (familyOfUnbiasedTriple U V W r) := by
  rcases h with ⟨hU, hV, hW, _, _, _, _, _, _⟩
  intro r
  fin_cases r
  · simpa [familyOfUnbiasedTriple] using (orthonormalColumns_ket (d := 6))
  · simpa [familyOfUnbiasedTriple] using orthonormalColumns_of_unitary U hU
  · simpa [familyOfUnbiasedTriple] using orthonormalColumns_of_unitary V hV
  · simpa [familyOfUnbiasedTriple] using orthonormalColumns_of_unitary W hW

/-- Every ordered pair of different reconstructed bases has exact overlap 1/6. -/
theorem familyOfUnbiasedTriple_ordered
    (U V W : Matrix (Fin 6) (Fin 6) ℂ)
    (h : IsUnbiasedTriple U V W)
    (r s : Fin 4) (hrs : r.val < s.val) (i j : Fin 6) :
    Complex.normSq
      (QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner (familyOfUnbiasedTriple U V W r i)
        (familyOfUnbiasedTriple U V W s j)) = (1 : ℝ) / 6 := by
  rcases h with ⟨_, _, _, hu, hv, hw, huv, huw, hvw⟩
  fin_cases r <;> fin_cases s
  all_goals norm_num at hrs
  all_goals first
    | (change Complex.normSq (QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner (QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Ket i) (fun t => U t j)) = _
       rw [inner_ket_eq_coordinate]; exact hu i j)
    | (change Complex.normSq (QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner (QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Ket i) (fun t => V t j)) = _
       rw [inner_ket_eq_coordinate]; exact hv i j)
    | (change Complex.normSq (QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner (QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Ket i) (fun t => W t j)) = _
       rw [inner_ket_eq_coordinate]; exact hw i j)
    | (change Complex.normSq (QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner (fun t => U t i) (fun t => V t j)) = _
       rw [inner_matrixColumns]; exact huv i j)
    | (change Complex.normSq (QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner (fun t => U t i) (fun t => W t j)) = _
       rw [inner_matrixColumns]; exact huw i j)
    | (change Complex.normSq (QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner (fun t => V t i) (fun t => W t j)) = _
       rw [inner_matrixColumns]; exact hvw i j)

/-- A triple meeting all six unitary overlap constraints reconstructs an
    unrestricted four-basis MUB family, including every reverse ordered pair. -/
theorem isFamily_of_unbiasedTriple
    (U V W : Matrix (Fin 6) (Fin 6) ℂ)
    (h : IsUnbiasedTriple U V W) :
    IsFamily (familyOfUnbiasedTriple U V W) := by
  refine ⟨familyOfUnbiasedTriple_orthonormal U V W h, ?_⟩
  intro r s hrs i j
  by_cases hlt : r.val < s.val
  · exact familyOfUnbiasedTriple_ordered U V W h r s hlt i j
  · have hgt : s.val < r.val := by
      have hne : r.val ≠ s.val := by
        intro heq
        exact hrs (Fin.ext heq)
      omega
    rw [normSq_inner_comm]
    exact familyOfUnbiasedTriple_ordered U V W h s r hgt j i

/-- Four arbitrary complex MUBs in dimension six exist exactly when an
    unrestricted three-unitary witness satisfies all six overlap conditions. -/
theorem fourBasesExist_iff_unbiasedTriple :
    FourBasesExist ↔
      ∃ U V W : Matrix (Fin 6) (Fin 6) ℂ, IsUnbiasedTriple U V W := by
  constructor
  · exact fourBasesExist_imp_unbiasedTriple
  · rintro ⟨U, V, W, h⟩
    exact ⟨familyOfUnbiasedTriple U V W, isFamily_of_unbiasedTriple U V W h⟩

end QuantumAlgorithm.MUB
