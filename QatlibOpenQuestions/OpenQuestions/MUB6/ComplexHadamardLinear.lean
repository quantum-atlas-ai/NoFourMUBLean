module

public import QatlibOpenQuestions.OpenQuestions.MUB6.ComplexHadamardTriple

@[expose] public section

set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.UnbiasedBases.ThreeBasis

/-!
# Forced linear relations in dephased complex Hadamard triples

The square Gram equation implies the reverse Gram equation. Combined
with dephased constant rows/columns, this forces exact zero-sum relations.
No row/column equations are omitted from the original MUB6 system.
-/

namespace Qatlib.MUB
open scoped Matrix

/-- An unnormalized square Hadamard Gram equation also holds in reverse. -/
theorem hadamard_reverse_gram (A : MatrixSix)
    (h : Aᴴ * A = (6 : ℂ) • (1 : MatrixSix)) :
    A * Aᴴ = (6 : ℂ) • (1 : MatrixSix) := by
  have hU : normalizeHadamard A ∈ Matrix.unitaryGroup (Fin 6) ℂ :=
    (normalizeHadamard_unitary_iff A).mpr h
  have hleft : (normalizeHadamard A)ᴴ * normalizeHadamard A = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff').mp hU
  have hright : normalizeHadamard A * (normalizeHadamard A)ᴴ = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin 6))).mp hleft
  have hq : (sixthAmplitude : ℂ) * (sixthAmplitude : ℂ) = 1 / 6 := by
    rw [← pow_two, ← Complex.ofReal_pow, sixthAmplitude_sq]
    norm_num
  have hscaled : normalizeHadamard A * (normalizeHadamard A)ᴴ =
      (1 / 6 : ℂ) • (A * Aᴴ) := by
    simp only [normalizeHadamard, Matrix.conjTranspose_smul]
    rw [show star (sixthAmplitude : ℂ) = (sixthAmplitude : ℂ) by simp]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, hq]
  rw [hscaled] at hright
  calc
    A * Aᴴ = (6 : ℂ) • ((1 / 6 : ℂ) • (A * Aᴴ)) := by simp [smul_smul]
    _ = (6 : ℂ) • (1 : MatrixSix) := congrArg ((6 : ℂ) • ·) hright

/-- Every nonfirst column sums to zero when the first column is all ones. -/
theorem hadamard_column_sum_zero (A : MatrixSix)
    (h : Aᴴ * A = (6 : ℂ) • (1 : MatrixSix))
    (hcol : ∀ i, A i 0 = 1) (j : Fin 6) (hj : j ≠ 0) :
    (∑ i : Fin 6, A i j) = 0 := by
  have he := congrArg (fun M : MatrixSix => M 0 j) h
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, hcol,
    Matrix.smul_apply, Matrix.one_apply, Ne.symm hj] using he

/-- Every nonfirst row sums to zero when the first row is all ones. -/
theorem hadamard_row_sum_zero (A : MatrixSix)
    (h : Aᴴ * A = (6 : ℂ) • (1 : MatrixSix))
    (hrow : ∀ j, A 0 j = 1) (i : Fin 6) (hi : i ≠ 0) :
    (∑ j : Fin 6, A i j) = 0 := by
  have he := congrArg (fun M : MatrixSix => M i 0)
    (hadamard_reverse_gram A h)
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, hrow,
    Matrix.smul_apply, Matrix.one_apply, hi] using he

/-- With both its first row and column equal to one, the internal part
    of a dephased Hadamard has every row summing to minus one. -/
theorem dephased_first_internal_row_sum (H : MatrixSix)
    (h : Hᴴ * H = (6 : ℂ) • (1 : MatrixSix))
    (hr : ∀ j, H 0 j = 1) (hc : ∀ i, H i 0 = 1)
    (i : Fin 5) :
    (∑ j : Fin 5, H i.succ j.succ) = -1 := by
  have hs := hadamard_row_sum_zero H h hr i.succ (by simp)
  rw [Fin.sum_univ_succ, hc] at hs
  linear_combination hs

/-- The internal columns of the same matrix also sum to minus one. -/
theorem dephased_first_internal_column_sum (H : MatrixSix)
    (h : Hᴴ * H = (6 : ℂ) • (1 : MatrixSix))
    (hr : ∀ j, H 0 j = 1) (hc : ∀ i, H i 0 = 1)
    (j : Fin 5) :
    (∑ i : Fin 5, H i.succ j.succ) = -1 := by
  have hs := hadamard_column_sum_zero H h hc j.succ (by simp)
  rw [Fin.sum_univ_succ, hr] at hs
  linear_combination hs

/-- For any Hadamard with first row one, the last entry of each
    other row is forced by its first five entries. -/
theorem dephased_other_last_entry (A : MatrixSix)
    (h : Aᴴ * A = (6 : ℂ) • (1 : MatrixSix))
    (hr : ∀ j, A 0 j = 1) (i : Fin 5) :
    A i.succ (Fin.last 5) = -(∑ j : Fin 5, A i.succ j.castSucc) := by
  have hs := hadamard_row_sum_zero A h hr i.succ (by simp)
  rw [Fin.sum_univ_castSucc] at hs
  linear_combination hs

/-- Recover the fifth internal column of the first dephased Hadamard
    from the four other internal columns, using its exact row sum -1. -/
noncomputable def fillFirstRows (X : Matrix (Fin 5) (Fin 4) ℂ) :
    Matrix (Fin 5) (Fin 5) ℂ :=
  fun i => Fin.snoc (fun j => X i j) (-1 - ∑ j : Fin 4, X i j)

/-- Recover the sixth column of either other Hadamard using row sum zero. -/
noncomputable def fillOtherRows (Y : Matrix (Fin 5) (Fin 5) ℂ) :
    Matrix (Fin 5) (Fin 6) ℂ :=
  fun i => Fin.snoc (fun j => Y i j) (-(∑ j : Fin 5, Y i j))

theorem fillFirstRows_restrict (A : Matrix (Fin 5) (Fin 5) ℂ)
    (h : ∀ i, (∑ j : Fin 5, A i j) = -1) :
    fillFirstRows (fun i j => A i j.castSucc) = A := by
  ext i j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · change -1 - (∑ j : Fin 4, A i j.castSucc) = A i (Fin.last 4)
    have hs := h i
    rw [Fin.sum_univ_castSucc] at hs
    linear_combination -hs
  · simp [fillFirstRows]

theorem fillOtherRows_restrict (B : Matrix (Fin 5) (Fin 6) ℂ)
    (h : ∀ i, (∑ j : Fin 6, B i j) = 0) :
    fillOtherRows (fun i j => B i j.castSucc) = B := by
  ext i j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · change -(∑ j : Fin 5, B i j.castSucc) = B i (Fin.last 5)
    have hs := h i
    rw [Fin.sum_univ_castSucc] at hs
    linear_combination -hs
  · simp [fillOtherRows]

/-- Exact Gram constraints after eliminating 15 forced complex entries.
    The eliminated coordinates are reconstructed, not discarded. -/
def ReducedHadamardSystem140
    (X : Matrix (Fin 5) (Fin 4) ℂ)
    (Y Z : Matrix (Fin 5) (Fin 5) ℂ) : Prop :=
  ReducedHadamardSystem (fillFirstRows X) (fillOtherRows Y) (fillOtherRows Z)

/-- Lossless reduction to 20+25+25 complex slots (=140 real components).
    All original complex Hadamard and cross-overlap equations remain. -/
theorem fourBasesExist_iff_linear140 :
    FourBasesExist ↔
      ∃ X : Matrix (Fin 5) (Fin 4) ℂ,
      ∃ Y Z : Matrix (Fin 5) (Fin 5) ℂ,
        ReducedHadamardSystem140 X Y Z := by
  constructor
  · intro h
    obtain ⟨H, K, L, hHad, hHrow, hKrow, hLrow, hHcol⟩ :=
      fourBasesExist_iff_dephasedHadamardTriple.mp h
    let A : Matrix (Fin 5) (Fin 5) ℂ := fun i j => H i.succ j.succ
    let B : Matrix (Fin 5) (Fin 6) ℂ := fun i j => K i.succ j
    let C : Matrix (Fin 5) (Fin 6) ℂ := fun i j => L i.succ j
    have hA : ∀ i, (∑ j : Fin 5, A i j) = -1 := by
      intro i
      exact dephased_first_internal_row_sum H hHad.1 hHrow hHcol i
    have hB : ∀ i, (∑ j : Fin 6, B i j) = 0 := by
      intro i
      exact hadamard_row_sum_zero K hHad.2.1 hKrow i.succ (by simp)
    have hC : ∀ i, (∑ j : Fin 6, C i j) = 0 := by
      intro i
      exact hadamard_row_sum_zero L hHad.2.2.1 hLrow i.succ (by simp)
    refine ⟨(fun i j => A i j.castSucc), (fun i j => B i j.castSucc),
      (fun i j => C i j.castSucc), ?_⟩
    change IsHadamardTriple
      (extendDephasedFirst (fillFirstRows (fun i j => A i j.castSucc)))
      (extendDephasedOther (fillOtherRows (fun i j => B i j.castSucc)))
      (extendDephasedOther (fillOtherRows (fun i j => C i j.castSucc)))
    rw [fillFirstRows_restrict A hA,
      fillOtherRows_restrict B hB, fillOtherRows_restrict C hC]
    change IsHadamardTriple
      (extendDephasedFirst (fun i j => H i.succ j.succ))
      (extendDephasedOther (fun i j => K i.succ j))
      (extendDephasedOther (fun i j => L i.succ j))
    rw [extendDephasedFirst_restrict H hHrow hHcol,
      extendDephasedOther_restrict K hKrow,
      extendDephasedOther_restrict L hLrow]
    exact hHad
  · rintro ⟨X, Y, Z, h⟩
    apply fourBasesExist_iff_reducedHadamardSystem.mpr
    exact ⟨fillFirstRows X, fillOtherRows Y, fillOtherRows Z, h⟩

end Qatlib.MUB

namespace Qatlib.MUB
open scoped Matrix

/-- Eliminate the fifth internal row in the first four internal columns.
    These four entries are forced by the column-orthogonality equations. -/
noncomputable def fillFirstColumns (P : Matrix (Fin 4) (Fin 4) ℂ) :
    Matrix (Fin 5) (Fin 4) ℂ :=
  fun i j => (Fin.snoc (α := fun _ : Fin 5 => ℂ) (fun a : Fin 4 => P a j)
    (-1 - ∑ a : Fin 4, P a j)) i

theorem fillFirstColumns_restrict (X : Matrix (Fin 5) (Fin 4) ℂ)
    (h : ∀ j, (∑ i : Fin 5, X i j) = -1) :
    fillFirstColumns (fun i j => X i.castSucc j) = X := by
  ext i j
  refine Fin.lastCases ?_ (fun i => ?_) i
  · change -1 - (∑ k : Fin 4, X k.castSucc j) = X (Fin.last 4) j
    have hs := h j
    rw [Fin.sum_univ_castSucc] at hs
    linear_combination -hs
  · simp [fillFirstColumns]

/-- In the 140-real-variable formulation, these four column equations
    are consequences of the ORIGINAL Gram constraints. -/
theorem linear140_first_column_sums
    {X : Matrix (Fin 5) (Fin 4) ℂ}
    {Y Z : Matrix (Fin 5) (Fin 5) ℂ}
    (h : ReducedHadamardSystem140 X Y Z) :
    ∀ j : Fin 4, (∑ i : Fin 5, X i j) = -1 := by
  intro j
  let H := extendDephasedFirst (fillFirstRows X)
  have hrow : ∀ k, H 0 k = 1 := by intro k; rfl
  have hcol : ∀ k, H k 0 = 1 := by
    intro k
    refine Fin.cases ?_ (fun a => ?_) k <;> rfl
  have hs := dephased_first_internal_column_sum H h.1 hrow hcol j.castSucc
  simpa [H, extendDephasedFirst, fillFirstRows] using hs

/-- Retain 16+25+25 arbitrary complex entries. Every other entry of
    the dephased matrices is an explicit affine expression in them. -/
def ReducedHadamardSystem132 (P : Matrix (Fin 4) (Fin 4) ℂ)
    (Y Z : Matrix (Fin 5) (Fin 5) ℂ) : Prop :=
  ReducedHadamardSystem140 (fillFirstColumns P) Y Z

/-- The arbitrary four-complex-MUB existence question is EXACTLY equivalent
    to a radical-free system in 66 complex (=132 real) coordinates.
    All unit-modulus, Gram, and cross-matrix overlap equations are preserved. -/
theorem fourBasesExist_iff_linear132 :
    FourBasesExist ↔
      ∃ P : Matrix (Fin 4) (Fin 4) ℂ,
      ∃ Y Z : Matrix (Fin 5) (Fin 5) ℂ,
        ReducedHadamardSystem132 P Y Z := by
  constructor
  · intro h
    obtain ⟨X, Y, Z, hXYZ⟩ := fourBasesExist_iff_linear140.mp h
    have hcol := linear140_first_column_sums hXYZ
    refine ⟨(fun i j => X i.castSucc j), Y, Z, ?_⟩
    change ReducedHadamardSystem140
      (fillFirstColumns (fun i j => X i.castSucc j)) Y Z
    rw [fillFirstColumns_restrict X hcol]
    exact hXYZ
  · rintro ⟨P, Y, Z, h⟩
    exact fourBasesExist_iff_linear140.mpr
      ⟨fillFirstColumns P, Y, Z, h⟩

end Qatlib.MUB

namespace Qatlib.MUB

/-- Every retained complex coordinate of the lossless 132-real-variable
    system remains on the exact unit circle. -/
theorem reduced132_normSq
    {P : Matrix (Fin 4) (Fin 4) ℂ}
    {Y Z : Matrix (Fin 5) (Fin 5) ℂ}
    (h : ReducedHadamardSystem132 P Y Z) :
    (∀ i j, Complex.normSq (P i j) = 1) ∧
    (∀ i j, Complex.normSq (Y i j) = 1) ∧
    (∀ i j, Complex.normSq (Z i j) = 1) := by
  obtain ⟨hH,hK,hL⟩ := reducedHadamardSystem_normSq h
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    simpa [fillFirstRows, fillFirstColumns] using hH i.castSucc j.castSucc
  · intro i j
    simpa [fillOtherRows] using hK i j.castSucc
  · intro i j
    simpa [fillOtherRows] using hL i j.castSucc

/-- The new exact domain is contained in the rational closed cube [-1,1]^132. -/
theorem reduced132_component_bounds
    {P : Matrix (Fin 4) (Fin 4) ℂ}
    {Y Z : Matrix (Fin 5) (Fin 5) ℂ}
    (h : ReducedHadamardSystem132 P Y Z) :
    (∀ i j, |(P i j).re| ≤ 1 ∧ |(P i j).im| ≤ 1) ∧
    (∀ i j, |(Y i j).re| ≤ 1 ∧ |(Y i j).im| ≤ 1) ∧
    (∀ i j, |(Z i j).re| ≤ 1 ∧ |(Z i j).im| ≤ 1) := by
  obtain ⟨hp,hy,hz⟩ := reduced132_normSq h
  exact ⟨(fun i j => component_bounds_of_normSq_one _ (hp i j)),
    (fun i j => component_bounds_of_normSq_one _ (hy i j)),
    (fun i j => component_bounds_of_normSq_one _ (hz i j))⟩

end Qatlib.MUB
