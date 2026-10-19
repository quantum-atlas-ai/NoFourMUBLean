import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.ActualSeedFrames
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.HadamardSeedExtraction
import QatlasOpenQuestionTests.MUB6CompletionFixture

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators Matrix Matrix.Norms.L2Operator
open QuantumAlgorithm.OpenQuestions.MUB6

namespace QuantumAlgorithm.Tests.MUB6ActualSeedFramesRegression

attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three Matrix.cons_val_four

/-- Full G56 main type binds exactly the frozen certificates. -/
example : ∀ (a : ℂ) (b c : Fin 4 → ℂ),
  Complex.normSq a = 1 →
  (∀ i, Complex.normSq (b i) = 1) →
  (∀ i, Complex.normSq (c i) = 1) →
  (1 + a + ∑ i : Fin 4, b i = 0) →
  (1 + a + ∑ i : Fin 4, c i = 0) →
  let B0 := seedBlockB b
  let C0 := seedBlockC c
  let GB := B0ᴴ * (B0 * B0ᴴ)⁻¹
  let GC := C0 * (C0ᴴ * C0)⁻¹
  ∃ KB KC : Matrix (Fin 4) (Fin 2) ℂ,
    KBᴴ * KB = (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    KCᴴ * KC = (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    B0 * KB = 0 ∧ C0ᴴ * KC = 0 ∧
    B0 * GB = (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    C0ᴴ * GC = (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    GB * B0 = (1 : Matrix (Fin 4) (Fin 4) ℂ) - KB * KBᴴ ∧
    GC * C0ᴴ = (1 : Matrix (Fin 4) (Fin 4) ℂ) - KC * KCᴴ ∧
    ‖GB‖ ≤ 1 / Real.sqrt 2 ∧ ‖GC‖ ≤ 1 / Real.sqrt 2 :=
  @vanishing_seed_frame_certificates

/-- Full G56 tail-sum type binds the unit-`a` helper. -/
example : ∀ (a : ℂ) (p : Fin 4 → ℂ),
  Complex.normSq a = 1 →
  (1 + a + ∑ i : Fin 4, p i = 0) →
  ‖(∑ i : Fin 4, p i)‖ ≤ (2 : ℝ) :=
  @vanishing_seed_tail_sum_norm_le_two

/-! ## Explicit seed vectors -/

/-- zeroSum seed: a=-1, b=c=(1,-1,1,-1) so `1+(-1)+0=0`. -/
def aZero : ℂ := -1
def pZero : Fin 4 → ℂ := ![1, -1, 1, -1]

theorem aZero_normSq : Complex.normSq aZero = 1 := by
  norm_num [aZero, Complex.normSq]
theorem pZero_unit (i : Fin 4) : Complex.normSq (pZero i) = 1 := by
  fin_cases i <;> norm_num [pZero, Complex.normSq]
theorem pZero_sum : 1 + aZero + ∑ i : Fin 4, pZero i = 0 := by
  norm_num [aZero, pZero, Fin.sum_univ_four]

/-- sumNorm2 endpoint seed: a=1, b=c=(-1,-1,1,-1) so `1+1+(-2)=0` and
`‖∑p‖=2`. -/
def aTwo : ℂ := 1
def pTwo : Fin 4 → ℂ := ![-1, -1, 1, -1]

theorem aTwo_normSq : Complex.normSq aTwo = 1 := by
  norm_num [aTwo, Complex.normSq]
theorem pTwo_unit (i : Fin 4) : Complex.normSq (pTwo i) = 1 := by
  fin_cases i <;> norm_num [pTwo, Complex.normSq]
theorem pTwo_sum : 1 + aTwo + ∑ i : Fin 4, pTwo i = 0 := by
  norm_num [aTwo, pTwo, Fin.sum_univ_four]
theorem pTwo_tail_norm : ‖(∑ i : Fin 4, pTwo i)‖ = (2 : ℝ) := by
  have h : (∑ i : Fin 4, pTwo i) = (-2 : ℂ) := by
    norm_num [pTwo, Fin.sum_univ_four]
  rw [h]
  norm_num

/-- Nonreal-sum seed: a=i, p=(-1,-i,1,-1) so `1+i+(-1-i)=0`. -/
def aIm : ℂ := Complex.I
def pIm : Fin 4 → ℂ := ![-1, -Complex.I, 1, -1]

theorem aIm_normSq : Complex.normSq aIm = 1 := by
  norm_num [aIm, Complex.normSq]
theorem pIm_unit (i : Fin 4) : Complex.normSq (pIm i) = 1 := by
  fin_cases i <;> norm_num [pIm, Complex.normSq]
theorem pIm_tail : (∑ i : Fin 4, pIm i) = (-1 - Complex.I : ℂ) := by
  norm_num [pIm, Fin.sum_univ_four]
  ring
theorem pIm_sum : 1 + aIm + ∑ i : Fin 4, pIm i = 0 := by
  show (1 : ℂ) + Complex.I + (_ : ℂ) = 0
  rw [pIm_tail]
  ring

/-! ## zeroSum consumes every certificate -/

/-- zeroSum seed yields all ten outputs. -/
example :
    let B0 := seedBlockB pZero
    let C0 := seedBlockC pZero
    let GB := B0ᴴ * (B0 * B0ᴴ)⁻¹
    let GC := C0 * (C0ᴴ * C0)⁻¹
    ∃ KB KC : Matrix (Fin 4) (Fin 2) ℂ,
      KBᴴ * KB = (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      KCᴴ * KC = (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      B0 * KB = 0 ∧ C0ᴴ * KC = 0 ∧
      B0 * GB = (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      C0ᴴ * GC = (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      GB * B0 = (1 : Matrix (Fin 4) (Fin 4) ℂ) - KB * KBᴴ ∧
      GC * C0ᴴ = (1 : Matrix (Fin 4) (Fin 4) ℂ) - KC * KCᴴ ∧
      ‖GB‖ ≤ 1 / Real.sqrt 2 ∧ ‖GC‖ ≤ 1 / Real.sqrt 2 :=
  vanishing_seed_frame_certificates aZero pZero pZero
    aZero_normSq pZero_unit pZero_unit pZero_sum pZero_sum

/-- zeroSum tail bound holds at value zero. -/
example : ‖(∑ i : Fin 4, pZero i)‖ ≤ (2 : ℝ) ∧
    ‖(∑ i : Fin 4, pZero i)‖ = (0 : ℝ) :=
  ⟨vanishing_seed_tail_sum_norm_le_two aZero pZero aZero_normSq pZero_sum,
    by norm_num [pZero, Fin.sum_univ_four]⟩

/-! ## sumNorm2 endpoint consumes every certificate -/

/-- sumNorm2 endpoint yields all ten outputs. -/
example :
    let B0 := seedBlockB pTwo
    let C0 := seedBlockC pTwo
    let GB := B0ᴴ * (B0 * B0ᴴ)⁻¹
    let GC := C0 * (C0ᴴ * C0)⁻¹
    ∃ KB KC : Matrix (Fin 4) (Fin 2) ℂ,
      KBᴴ * KB = (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      KCᴴ * KC = (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      B0 * KB = 0 ∧ C0ᴴ * KC = 0 ∧
      B0 * GB = (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      C0ᴴ * GC = (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      GB * B0 = (1 : Matrix (Fin 4) (Fin 4) ℂ) - KB * KBᴴ ∧
      GC * C0ᴴ = (1 : Matrix (Fin 4) (Fin 4) ℂ) - KC * KCᴴ ∧
      ‖GB‖ ≤ 1 / Real.sqrt 2 ∧ ‖GC‖ ≤ 1 / Real.sqrt 2 :=
  vanishing_seed_frame_certificates aTwo pTwo pTwo
    aTwo_normSq pTwo_unit pTwo_unit pTwo_sum pTwo_sum

/-- The endpoint tail bound is exact and the frozen helper saturates it. -/
example : ‖(∑ i : Fin 4, pTwo i)‖ = (2 : ℝ) ∧
    ‖(∑ i : Fin 4, pTwo i)‖ ≤ (2 : ℝ) :=
  ⟨pTwo_tail_norm,
    vanishing_seed_tail_sum_norm_le_two aTwo pTwo aTwo_normSq pTwo_sum⟩

/-! ## Nonreal sum: B/C actual inverse two-column directions -/

/-- The conjugated B-side tail at p=(-1,-i,1,-1) is (-1,i,1,-1). -/
theorem pIm_conj_tail : (∑ i : Fin 4, (starRingEnd ℂ) (pIm i))
    = (-1 + Complex.I : ℂ) := by
  have h : (starRingEnd ℂ) (∑ i : Fin 4, pIm i)
      = ∑ i : Fin 4, (starRingEnd ℂ) (pIm i) := map_sum _ _ _
  rw [← h, pIm_tail]
  simp [map_sub, map_neg]

theorem pIm_conj_unit (i : Fin 4) :
    Complex.normSq ((starRingEnd ℂ) (pIm i)) = 1 := by
  have h := Complex.normSq_conj (pIm i)
  exact h.trans (pIm_unit i)

theorem pIm_gap : ‖(∑ i : Fin 4, pIm i)‖ < (4 : ℝ) := by
  have h : (∑ i : Fin 4, pIm i) = (-1 - Complex.I : ℂ) := pIm_tail
  rw [h]
  have hs : ‖(-1 - Complex.I : ℂ)‖ = Real.sqrt 2 := by
    rw [Complex.norm_def]
    norm_num [Complex.normSq, Complex.sub_re, Complex.sub_im,
      Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im]
  rw [hs]
  have hlt : Real.sqrt 2 < 4 := by
    have h := Real.sqrt_lt (show (0:ℝ) ≤ 2 by norm_num) (show (0:ℝ) ≤ 4 by norm_num)
    rw [h]
    norm_num
  exact hlt

theorem pIm_conj_gap : ‖(∑ i : Fin 4, (starRingEnd ℂ) (pIm i))‖ < (4 : ℝ) := by
  rw [pIm_conj_tail]
  have hs : ‖(-1 + Complex.I : ℂ)‖ = Real.sqrt 2 := by
    rw [Complex.norm_def]
    norm_num [Complex.normSq, Complex.add_re, Complex.add_im,
      Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im]
  rw [hs]
  have hlt : Real.sqrt 2 < 4 := by
    have h := Real.sqrt_lt (show (0:ℝ) ≤ 2 by norm_num) (show (0:ℝ) ≤ 4 by norm_num)
    rw [h]
    norm_num
  exact hlt

/-- B-side actual inverse columns at a=i, b=(-1,-i,1,-1) use `conjb`:
the conjugated-tail explicit formula gives column 0 entry `(3-I)/14`
and column 1 entry `(-3-I)/14` at row 0. -/
example :
    ((seedBlockB pIm) ᴴ * ((seedBlockB pIm) * (seedBlockB pIm) ᴴ)⁻¹) 0 0
      = (3 - Complex.I) / 14 ∧
    ((seedBlockB pIm) ᴴ * ((seedBlockB pIm) * (seedBlockB pIm) ᴴ)⁻¹) 0 1
      = (-3 - Complex.I) / 14 := by
  let pb : Fin 4 → ℂ := fun i => (starRingEnd ℂ) (pIm i)
  have hFacts := seed_column_frame_explicit_inverse pb
    pIm_conj_unit pIm_conj_gap
  let S : ℂ := ∑ i : Fin 4, pb i
  let d : ℝ := 16 - ‖S‖ ^ 2
  let M : Matrix (Fin 4) (Fin 2) ℂ := fun i j => if j = 0 then 1 else pb i
  let Gform : Matrix (Fin 4) (Fin 2) ℂ :=
    fun i j => if j = 0 then
      ((4 : ℂ) - pb i * (starRingEnd ℂ) S) / (d : ℂ)
    else ((4 : ℂ) * pb i - S) / (d : ℂ)
  change M ᴴ * M = !![4, S; (starRingEnd ℂ) S, 4] ∧
    0 < d ∧ (M ᴴ * M).det = (d : ℂ) ∧
    IsUnit (M ᴴ * M).det ∧
    Gform = M * (M ᴴ * M)⁻¹ ∧
    M ᴴ * Gform = (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    Gform ᴴ * M = (1 : Matrix (Fin 2) (Fin 2) ℂ) at hFacts
  rcases hFacts with ⟨_, _, _, _, hG, _, _⟩
  have hAdj : (seedBlockB pIm) ᴴ = M := by
    ext i j
    simp only [Matrix.conjTranspose_apply, seedBlockB, M, pb]
    by_cases hj : j = 0 <;> simp [hj]
  have hB0 : seedBlockB pIm = M ᴴ := by
    rw [← hAdj, Matrix.conjTranspose_conjTranspose]
  have hIdent : (seedBlockB pIm) ᴴ
      * ((seedBlockB pIm) * (seedBlockB pIm) ᴴ)⁻¹ = Gform := by
    rw [hAdj, hB0, ← hG]
  have hS : S = (-1 + Complex.I : ℂ) := by
    dsimp only [S]
    exact pIm_conj_tail
  have hd : d = (14 : ℝ) := by
    dsimp only [d]
    have h : ‖(-1 + Complex.I : ℂ)‖ ^ 2 = 2 := by
      rw [Complex.sq_norm, Complex.normSq]
      norm_num [Complex.add_re, Complex.add_im,
        Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im]
    rw [hS, h]
    norm_num
  have hEntries :
      Gform 0 0 = (3 - Complex.I) / 14 ∧
      Gform 0 1 = (-3 - Complex.I) / 14 := by
    have h0 : pb 0 = -1 := by
      norm_num [pb, pIm]
    have h0c : (starRingEnd ℂ) S = (-1 - Complex.I : ℂ) := by
      rw [hS]
      simp [map_add, map_neg]
      ring
    refine ⟨?_, ?_⟩
    · change ((4 : ℂ) - pb 0 * (starRingEnd ℂ) S) / (d : ℂ) = _
      have hdC : (d : ℂ) = 14 := by rw [hd]; norm_num
      rw [h0, h0c, hdC]
      ring
    · change ((4 : ℂ) * pb 0 - S) / (d : ℂ) = _
      have hdC : (d : ℂ) = 14 := by rw [hd]; norm_num
      rw [h0, hS, hdC]
      ring
  rw [hIdent]
  exact hEntries

/-- C-side actual inverse columns at a=i, c=(-1,-i,1,-1) use `c` directly:
the explicit formula gives column 0 entry `(3+I)/14` and column 1 entry
`(-3+I)/14` at row 0, the conjugate direction of the B-side. -/
example :
    (seedBlockC pIm * ((seedBlockC pIm) ᴴ * seedBlockC pIm)⁻¹) 0 0
      = (3 + Complex.I) / 14 ∧
    (seedBlockC pIm * ((seedBlockC pIm) ᴴ * seedBlockC pIm)⁻¹) 0 1
      = (-3 + Complex.I) / 14 := by
  have hFacts := seed_column_frame_explicit_inverse pIm pIm_unit pIm_gap
  let S : ℂ := ∑ i : Fin 4, pIm i
  let d : ℝ := 16 - ‖S‖ ^ 2
  let M : Matrix (Fin 4) (Fin 2) ℂ := fun i j => if j = 0 then 1 else pIm i
  let Gform : Matrix (Fin 4) (Fin 2) ℂ :=
    fun i j => if j = 0 then
      ((4 : ℂ) - pIm i * (starRingEnd ℂ) S) / (d : ℂ)
    else ((4 : ℂ) * pIm i - S) / (d : ℂ)
  change M ᴴ * M = !![4, S; (starRingEnd ℂ) S, 4] ∧
    0 < d ∧ (M ᴴ * M).det = (d : ℂ) ∧
    IsUnit (M ᴴ * M).det ∧
    Gform = M * (M ᴴ * M)⁻¹ ∧
    M ᴴ * Gform = (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    Gform ᴴ * M = (1 : Matrix (Fin 2) (Fin 2) ℂ) at hFacts
  rcases hFacts with ⟨_, _, _, _, hG, _, _⟩
  have hC0 : seedBlockC pIm = M := rfl
  have hIdent : seedBlockC pIm
      * ((seedBlockC pIm) ᴴ * seedBlockC pIm)⁻¹ = Gform := by
    rw [hC0]
    exact hG.symm
  have hS : S = (-1 - Complex.I : ℂ) := by
    dsimp only [S]
    exact pIm_tail
  have hd : d = (14 : ℝ) := by
    dsimp only [d]
    have h : ‖(-1 - Complex.I : ℂ)‖ ^ 2 = 2 := by
      rw [Complex.sq_norm, Complex.normSq]
      norm_num [Complex.sub_re, Complex.sub_im,
        Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im]
    rw [hS, h]
    norm_num
  have hEntries :
      Gform 0 0 = (3 + Complex.I) / 14 ∧
      Gform 0 1 = (-3 + Complex.I) / 14 := by
    have h0 : pIm 0 = -1 := by
      norm_num [pIm]
    have h0c : (starRingEnd ℂ) S = (-1 + Complex.I : ℂ) := by
      rw [hS]
      simp [map_sub, map_neg]
    refine ⟨?_, ?_⟩
    · change ((4 : ℂ) - pIm 0 * (starRingEnd ℂ) S) / (d : ℂ) = _
      have hdC : (d : ℂ) = 14 := by rw [hd]; norm_num
      rw [h0, h0c, hdC]
      ring
    · change ((4 : ℂ) * pIm 0 - S) / (d : ℂ) = _
      have hdC : (d : ℂ) = 14 := by rw [hd]; norm_num
      rw [h0, hS, hdC]
      ring
  rw [hIdent]
  exact hEntries

/-! ## Actual vanishing consumer: G46 extraction feeds G56 -/

/-- Actual dephased H (G45/G46 style) supplies every G56 premise; all ten
certificates are obtained without any seed equality or projector input. -/
example (H : Matrix (Fin 6) (Fin 6) ℂ)
    (hColumn : Hᴴ * H = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ))
    (hRow : H * Hᴴ = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ))
    (hUnit : ∀ i j, Complex.normSq (H i j) = 1)
    (hFirstRow : ∀ j, H 0 j = 1) (hFirstColumn : ∀ i, H i 0 = 1) :
    let b := fun j : Fin 4 => H 1 (Fin.natAdd 2 j)
    let c := fun i : Fin 4 => H (Fin.natAdd 2 i) 1
    let B0 := seedBlockB b
    let C0 := seedBlockC c
    let GB := B0ᴴ * (B0 * B0ᴴ)⁻¹
    let GC := C0 * (C0ᴴ * C0)⁻¹
    ∃ KB KC : Matrix (Fin 4) (Fin 2) ℂ,
      KBᴴ * KB = (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      KCᴴ * KC = (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      B0 * KB = 0 ∧ C0ᴴ * KC = 0 ∧
      B0 * GB = (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      C0ᴴ * GC = (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      GB * B0 = (1 : Matrix (Fin 4) (Fin 4) ℂ) - KB * KBᴴ ∧
      GC * C0ᴴ = (1 : Matrix (Fin 4) (Fin 4) ℂ) - KC * KCᴴ ∧
      ‖GB‖ ≤ 1 / Real.sqrt 2 ∧ ‖GC‖ ≤ 1 / Real.sqrt 2 := by
  have h := dephased_hadamard_seed_extraction H hColumn hRow hUnit
    hFirstRow hFirstColumn
  exact vanishing_seed_frame_certificates (H 1 1)
    (fun j : Fin 4 => H 1 (Fin.natAdd 2 j))
    (fun i : Fin 4 => H (Fin.natAdd 2 i) 1)
    h.1 h.2.1 h.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2

/-- A certified finite complex Hadamard fixture supplies every G56 premise;
all ten certificates come from the actual vanishing sums. -/
example :
    let H := QuantumAlgorithm.Tests.MUB6CompletionFixture.H
    let b := fun j : Fin 4 => H 1 (Fin.natAdd 2 j)
    let c := fun i : Fin 4 => H (Fin.natAdd 2 i) 1
    let B0 := seedBlockB b
    let C0 := seedBlockC c
    let GB := B0ᴴ * (B0 * B0ᴴ)⁻¹
    let GC := C0 * (C0ᴴ * C0)⁻¹
    ∃ KB KC : Matrix (Fin 4) (Fin 2) ℂ,
      KBᴴ * KB = (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      KCᴴ * KC = (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      B0 * KB = 0 ∧ C0ᴴ * KC = 0 ∧
      B0 * GB = (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      C0ᴴ * GC = (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      GB * B0 = (1 : Matrix (Fin 4) (Fin 4) ℂ) - KB * KBᴴ ∧
      GC * C0ᴴ = (1 : Matrix (Fin 4) (Fin 4) ℂ) - KC * KCᴴ ∧
      ‖GB‖ ≤ 1 / Real.sqrt 2 ∧ ‖GC‖ ≤ 1 / Real.sqrt 2 := by
  have h := dephased_hadamard_seed_extraction
    QuantumAlgorithm.Tests.MUB6CompletionFixture.H
    QuantumAlgorithm.Tests.MUB6CompletionFixture.H_column_gram
    QuantumAlgorithm.Tests.MUB6CompletionFixture.H_row_gram
    QuantumAlgorithm.Tests.MUB6CompletionFixture.H_entry_normSq
    QuantumAlgorithm.Tests.MUB6CompletionFixture.H_first_row
    QuantumAlgorithm.Tests.MUB6CompletionFixture.H_first_column
  exact vanishing_seed_frame_certificates
    (QuantumAlgorithm.Tests.MUB6CompletionFixture.H 1 1)
    (fun j : Fin 4 =>
      QuantumAlgorithm.Tests.MUB6CompletionFixture.H 1 (Fin.natAdd 2 j))
    (fun i : Fin 4 =>
      QuantumAlgorithm.Tests.MUB6CompletionFixture.H (Fin.natAdd 2 i) 1)
    h.1 h.2.1 h.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2

#print axioms QuantumAlgorithm.OpenQuestions.MUB6.vanishing_seed_frame_certificates
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.vanishing_seed_tail_sum_norm_le_two

end QuantumAlgorithm.Tests.MUB6ActualSeedFramesRegression
