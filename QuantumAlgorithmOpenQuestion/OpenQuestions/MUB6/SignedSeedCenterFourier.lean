import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.SignedSeedGridFreeFullMatrix
import QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.MUB6GlobalTwoCliques.MUB6GlobalTwoCliques
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck
open QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis

/-! Sixth-root-of-unity Fourier table, permutation orbit under swapping row pairs
`(2,3)`, `(4,5)` and column pair `(4,5)`, and full 6×6 complex Hadamard Gram
identities for all eight unitary signed centers (`goodSigns b = true`). -/

set_option autoImplicit false
open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace QuantumAlgorithm.OpenQuestions.MUB6.SignedSeed

open QuantumAlgorithm.OpenQuestions.MUB6

private theorem cons_val_five {α : Type} {n : ℕ} (x : α) (u : Fin (n + 5) → α) :
    Matrix.vecCons x u (5 : Fin (n + 6)) = u (4 : Fin (n + 5)) := rfl

attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three Matrix.cons_val_four
  cons_val_five

/-- The canonical unitary sign matrix `S₀ = (i/√2) [[1, 1], [1, -1]]`. -/
def canonicalSigns : Fin 2 → Fin 2 → Bool :=
  fun i j => !(i == 1 && j == 1)

theorem canonicalSigns_good : goodSigns canonicalSigns = true := rfl

/-- Sign value `+1` or `-1` associated with a Boolean entry. -/
noncomputable def signVal (s : Bool) : ℂ :=
  if s then 1 else -1

/-- Every unitary sign vertex factors through `vertex canonicalSigns` by
diagonal ±1 matrices `diag(a, c) * S₀ * diag(1, a*b)`. -/
theorem vertex_eq_diag_mul_canonicalSigns (b : Fin 2 → Fin 2 → Bool)
    (hb : goodSigns b = true) :
    vertex b =
      Matrix.diagonal ![signVal (b 0 0), signVal (b 1 0)] *
        vertex canonicalSigns *
        Matrix.diagonal ![1, signVal (b 0 0 == b 0 1)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    cases h00 : b 0 0 <;> cases h01 : b 0 1 <;>
    cases h10 : b 1 0 <;> cases h11 : b 1 1 <;>
    simp_all [goodSigns, vertex, vertexEntry, canonicalSigns, signVal,
      Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two]

/-- Primitive sixth root of unity `ζ₆ = (1 + i√3) / 2`. -/
noncomputable def zeta6 : ℂ := (1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2

/-- Cube root of unity `ω = ζ₆² = (-1 + i√3) / 2`. -/
noncomputable def omega : ℂ := (-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2

/-- Conjugate cube root of unity `ω̄ = ζ₆⁴ = (-1 - i√3) / 2`. -/
noncomputable def omegaBar : ℂ := (-1 - Complex.I * (Real.sqrt 3 : ℂ)) / 2

/-- Row exponents `ρ = (0, 3, 4, 2, 1, 5)` for the canonical Fourier table. -/
def fourierRowExp : Fin 6 → ℕ := ![0, 3, 4, 2, 1, 5]

/-- Column exponents `κ = (0, 3, 2, 4, 5, 1)` for the canonical Fourier table. -/
def fourierColExp : Fin 6 → ℕ := ![0, 3, 2, 4, 5, 1]

/-- The explicit 6×6 canonical complex Hadamard center `H₀`. -/
noncomputable def canonicalCenter : Matrix (Fin 6) (Fin 6) ℂ :=
  !![1, 1, 1, 1, 1, 1;
     1, -1, 1, 1, -1, -1;
     1, 1, omega, omegaBar, omega, omegaBar;
     1, 1, omegaBar, omega, omegaBar, omega;
     1, -1, omega, omegaBar, -omega, -omegaBar;
     1, -1, omegaBar, omega, -omegaBar, -omega]

theorem sqrt3_sq : (Real.sqrt (3 : ℝ)) ^ 2 = 3 := Real.sq_sqrt (by norm_num)

theorem zeta6_normSq : Complex.normSq zeta6 = 1 := by
  norm_num [zeta6, Complex.normSq, Complex.mul_re, Complex.mul_im,
    Complex.div_re, Complex.div_im, Complex.I_re, Complex.I_im]

theorem omega_normSq : Complex.normSq omega = 1 := by
  norm_num [omega, Complex.normSq, Complex.mul_re, Complex.mul_im,
    Complex.div_re, Complex.div_im, Complex.I_re, Complex.I_im]

theorem omegaBar_normSq : Complex.normSq omegaBar = 1 := by
  norm_num [omegaBar, Complex.normSq, Complex.mul_re, Complex.mul_im,
    Complex.div_re, Complex.div_im, Complex.I_re, Complex.I_im]

theorem zeta6_eq_neg_omegaBar : zeta6 = -omegaBar := by
  unfold zeta6 omegaBar
  ring

theorem zeta6_sq : zeta6 ^ 2 = omega := by
  apply Complex.ext <;>
    norm_num [zeta6, omega, pow_two, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.I_re, Complex.I_im] <;>
    nlinarith [sqrt3_sq]

private theorem omega_mul_zeta6 : omega * zeta6 = -1 := by
  apply Complex.ext <;>
    norm_num [zeta6, omega, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.I_re, Complex.I_im] <;>
    nlinarith [sqrt3_sq]

theorem zeta6_cube : zeta6 ^ 3 = -1 := by
  calc
    zeta6 ^ 3 = zeta6 ^ 2 * zeta6 := by ring
    _ = omega * zeta6 := by rw [zeta6_sq]
    _ = -1 := omega_mul_zeta6

theorem zeta6_pow_four : zeta6 ^ 4 = omegaBar := by
  calc
    zeta6 ^ 4 = zeta6 ^ 3 * zeta6 := by ring
    _ = -1 * (-omegaBar) := by rw [zeta6_cube, zeta6_eq_neg_omegaBar]
    _ = omegaBar := by ring

theorem zeta6_pow_five : zeta6 ^ 5 = -omega := by
  calc
    zeta6 ^ 5 = zeta6 ^ 3 * zeta6 ^ 2 := by ring
    _ = -1 * omega := by rw [zeta6_cube, zeta6_sq]
    _ = -omega := by ring

theorem zeta6_pow_six : zeta6 ^ 6 = 1 := by
  calc
    zeta6 ^ 6 = (zeta6 ^ 3) ^ 2 := by ring
    _ = (-1) ^ 2 := by rw [zeta6_cube]
    _ = 1 := by ring

theorem zeta6_pow_mod (n : ℕ) : zeta6 ^ n = zeta6 ^ (n % 6) := by
  conv_lhs => rw [← Nat.div_add_mod n 6]
  rw [pow_add, pow_mul, zeta6_pow_six, one_pow, one_mul]

private lemma zeta6_pow_mod_table (n : ℕ) :
    zeta6 ^ (n % 6) =
      if n % 6 = 0 then 1
      else if n % 6 = 1 then -omegaBar
      else if n % 6 = 2 then omega
      else if n % 6 = 3 then -1
      else if n % 6 = 4 then omegaBar
      else -omega := by
  have h : n % 6 < 6 := Nat.mod_lt n (by decide)
  interval_cases (n % 6)
  · simp
  · simp [zeta6_eq_neg_omegaBar]
  · simp [zeta6_sq]
  · simp [zeta6_cube]
  · simp [zeta6_pow_four]
  · simp [zeta6_pow_five]

/-- Every entry of `canonicalCenter` is a power `ζ₆^(ρᵢ κⱼ)`. -/
theorem canonicalCenter_eq_fourier (i j : Fin 6) :
    canonicalCenter i j = zeta6 ^ (fourierRowExp i * fourierColExp j) := by
  rw [zeta6_pow_mod, zeta6_pow_mod_table]
  fin_cases i <;> fin_cases j <;>
    norm_num [canonicalCenter, fourierRowExp, fourierColExp]

private lemma eq_of_completionBlocks_eq (M N : Matrix (Fin 6) (Fin 6) ℂ)
    (hE : completionBlockE M = completionBlockE N)
    (hB : completionBlockB M = completionBlockB N)
    (hC : completionBlockC M = completionBlockC N)
    (hD : completionBlockD M = completionBlockD N) : M = N := by
  ext i j
  fin_cases i <;> fin_cases j
  · exact congrFun (congrFun hE 0) 0
  · exact congrFun (congrFun hE 0) 1
  · exact congrFun (congrFun hB 0) 0
  · exact congrFun (congrFun hB 0) 1
  · exact congrFun (congrFun hB 0) 2
  · exact congrFun (congrFun hB 0) 3
  · exact congrFun (congrFun hE 1) 0
  · exact congrFun (congrFun hE 1) 1
  · exact congrFun (congrFun hB 1) 0
  · exact congrFun (congrFun hB 1) 1
  · exact congrFun (congrFun hB 1) 2
  · exact congrFun (congrFun hB 1) 3
  · exact congrFun (congrFun hC 0) 0
  · exact congrFun (congrFun hC 0) 1
  · exact congrFun (congrFun hD 0) 0
  · exact congrFun (congrFun hD 0) 1
  · exact congrFun (congrFun hD 0) 2
  · exact congrFun (congrFun hD 0) 3
  · exact congrFun (congrFun hC 1) 0
  · exact congrFun (congrFun hC 1) 1
  · exact congrFun (congrFun hD 1) 0
  · exact congrFun (congrFun hD 1) 1
  · exact congrFun (congrFun hD 1) 2
  · exact congrFun (congrFun hD 1) 3
  · exact congrFun (congrFun hC 2) 0
  · exact congrFun (congrFun hC 2) 1
  · exact congrFun (congrFun hD 2) 0
  · exact congrFun (congrFun hD 2) 1
  · exact congrFun (congrFun hD 2) 2
  · exact congrFun (congrFun hD 2) 3
  · exact congrFun (congrFun hC 3) 0
  · exact congrFun (congrFun hC 3) 1
  · exact congrFun (congrFun hD 3) 0
  · exact congrFun (congrFun hD 3) 1
  · exact congrFun (congrFun hD 3) 2
  · exact congrFun (congrFun hD 3) 3

private lemma sqrt6_mul_r : (Real.sqrt 6 / 2) * r = Real.sqrt 3 / 2 := by
  dsimp [r]
  have hsq : ((Real.sqrt 6 / 2) * (Real.sqrt 2 / 2)) ^ 2 = (Real.sqrt 3 / 2) ^ 2 := by
    calc
      ((Real.sqrt 6 / 2) * (Real.sqrt 2 / 2)) ^ 2
        = (Real.sqrt 6) ^ 2 * (Real.sqrt 2) ^ 2 / 16 := by ring
      _ = 6 * 2 / 16 := by
        rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
      _ = 3 / 4 := by norm_num
      _ = (Real.sqrt 3) ^ 2 / 4 := by rw [Real.sq_sqrt (by norm_num)]
      _ = (Real.sqrt 3 / 2) ^ 2 := by ring
  exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq

/-- The assembled full center at `canonicalSigns` equals `canonicalCenter`. -/
theorem fullCenter_canonicalSigns_eq_canonicalCenter :
    fullCenter canonicalSigns = canonicalCenter := by
  apply eq_of_completionBlocks_eq
  · rw [completionBlockE_fullCenter]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · rw [completionBlockB_fullCenter]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · rw [completionBlockC_fullCenter]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · rw [completionBlockD_fullCenter, comparison_table]
    ext i j
    fin_cases i <;> fin_cases j <;>
      apply Complex.ext <;>
      norm_num [vertex, canonicalSigns, vertexEntry, canonicalCenter,
        completionBlockD, Matrix.submatrix_apply, omega, omegaBar,
        Fin.natAdd, Complex.mul_re, Complex.mul_im,
        Complex.div_re, Complex.div_im] <;>
      nlinarith [sqrt6_mul_r]

/-- Fourier identification of the canonical signed center `fullCenter canonicalSigns`. -/
theorem fullCenter_canonicalSigns_fourier (i j : Fin 6) :
    fullCenter canonicalSigns i j = zeta6 ^ (fourierRowExp i * fourierColExp j) := by
  rw [fullCenter_canonicalSigns_eq_canonicalCenter, canonicalCenter_eq_fourier]

/-- Flip the top row of the 2×2 sign matrix `b`. -/
def flipRow0 (b : Fin 2 → Fin 2 → Bool) : Fin 2 → Fin 2 → Bool :=
  fun p q => if p = 0 then !b p q else b p q

/-- Flip the bottom row of the 2×2 sign matrix `b`. -/
def flipRow1 (b : Fin 2 → Fin 2 → Bool) : Fin 2 → Fin 2 → Bool :=
  fun p q => if p = 1 then !b p q else b p q

/-- Flip the right column of the 2×2 sign matrix `b`. -/
def flipCol1 (b : Fin 2 → Fin 2 → Bool) : Fin 2 → Fin 2 → Bool :=
  fun p q => if q = 1 then !b p q else b p q

private lemma vertexEntry_not (s : Bool) :
    vertexEntry (!s) = -vertexEntry s := by
  cases s <;> simp [vertexEntry]

/-- Swapping rows `(2, 3)` of `fullCenter b` flips the first row of `b`. -/
theorem fullCenter_swap_row23 (b : Fin 2 → Fin 2 → Bool) :
    (fullCenter b).submatrix (Equiv.swap (2 : Fin 6) 3) (Equiv.refl (Fin 6)) =
      fullCenter (flipRow0 b) := by
  apply eq_of_completionBlocks_eq
  · rw [completionBlockE_fullCenter]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · rw [completionBlockB_fullCenter]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · rw [completionBlockC_fullCenter]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · have hD : completionBlockD
        ((fullCenter b).submatrix (Equiv.swap (2 : Fin 6) 3) (Equiv.refl (Fin 6))) =
        (comparison (vertex b)).submatrix (Equiv.swap (0 : Fin 4) 1) (Equiv.refl (Fin 4)) := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    rw [hD, completionBlockD_fullCenter, comparison_table, comparison_table]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.submatrix_apply, Equiv.swap_apply_def,
        vertex, flipRow0, vertexEntry_not] <;>
      ring

/-- Swapping rows `(4, 5)` of `fullCenter b` flips the second row of `b`. -/
theorem fullCenter_swap_row45 (b : Fin 2 → Fin 2 → Bool) :
    (fullCenter b).submatrix (Equiv.swap (4 : Fin 6) 5) (Equiv.refl (Fin 6)) =
      fullCenter (flipRow1 b) := by
  apply eq_of_completionBlocks_eq
  · rw [completionBlockE_fullCenter]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · rw [completionBlockB_fullCenter]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · rw [completionBlockC_fullCenter]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · have hD : completionBlockD
        ((fullCenter b).submatrix (Equiv.swap (4 : Fin 6) 5) (Equiv.refl (Fin 6))) =
        (comparison (vertex b)).submatrix (Equiv.swap (2 : Fin 4) 3) (Equiv.refl (Fin 4)) := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    rw [hD, completionBlockD_fullCenter, comparison_table, comparison_table]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.submatrix_apply, Equiv.swap_apply_def,
        vertex, flipRow1, vertexEntry_not] <;>
      ring

/-- Swapping columns `(4, 5)` of `fullCenter b` flips the second column of `b`. -/
theorem fullCenter_swap_col45 (b : Fin 2 → Fin 2 → Bool) :
    (fullCenter b).submatrix (Equiv.refl (Fin 6)) (Equiv.swap (4 : Fin 6) 5) =
      fullCenter (flipCol1 b) := by
  apply eq_of_completionBlocks_eq
  · rw [completionBlockE_fullCenter]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · rw [completionBlockB_fullCenter]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · rw [completionBlockC_fullCenter]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · have hD : completionBlockD
        ((fullCenter b).submatrix (Equiv.refl (Fin 6)) (Equiv.swap (4 : Fin 6) 5)) =
        (comparison (vertex b)).submatrix (Equiv.refl (Fin 4)) (Equiv.swap (2 : Fin 4) 3) := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    rw [hD, completionBlockD_fullCenter, comparison_table, comparison_table]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.submatrix_apply, Equiv.swap_apply_def,
        vertex, flipCol1, vertexEntry_not] <;>
      ring

/-- Row permutation in `⟨(2,3), (4,5)⟩` transporting `canonicalSigns` to `b`. -/
def centerRowPerm (b : Fin 2 → Fin 2 → Bool) : Equiv.Perm (Fin 6) :=
  (if b 0 0 then Equiv.refl (Fin 6) else Equiv.swap 2 3) *
    (if b 1 0 then Equiv.refl (Fin 6) else Equiv.swap 4 5)

/-- Column permutation in `⟨(4,5)⟩` transporting `canonicalSigns` to `b`. -/
def centerColPerm (b : Fin 2 → Fin 2 → Bool) : Equiv.Perm (Fin 6) :=
  if b 0 0 == b 0 1 then Equiv.refl (Fin 6) else Equiv.swap 4 5

/-- All eight unitary signed centers lie in a single permutation orbit generated
by swapping row pairs `(2, 3)`, `(4, 5)` and column pair `(4, 5)`. -/
theorem fullCenter_eq_submatrix_canonical (b : Fin 2 → Fin 2 → Bool)
    (hb : goodSigns b = true) :
    fullCenter b =
      (fullCenter canonicalSigns).submatrix (centerRowPerm b) (centerColPerm b) := by
  let b1 := if b 0 0 then canonicalSigns else flipRow0 canonicalSigns
  let b2 := if b 1 0 then b1 else flipRow1 b1
  let b3 := if b 0 0 == b 0 1 then b2 else flipCol1 b2
  let σ1 : Equiv.Perm (Fin 6) := if b 0 0 then Equiv.refl (Fin 6) else Equiv.swap 2 3
  let σ2 : Equiv.Perm (Fin 6) := if b 1 0 then Equiv.refl (Fin 6) else Equiv.swap 4 5
  let τ : Equiv.Perm (Fin 6) := if b 0 0 == b 0 1 then Equiv.refl (Fin 6) else Equiv.swap 4 5
  have h1 : (fullCenter canonicalSigns).submatrix σ1 (Equiv.refl (Fin 6)) = fullCenter b1 := by
    dsimp [σ1, b1]
    cases b 0 0
    · exact fullCenter_swap_row23 canonicalSigns
    · rfl
  have h2 : (fullCenter b1).submatrix σ2 (Equiv.refl (Fin 6)) = fullCenter b2 := by
    dsimp [σ2, b2]
    cases b 1 0
    · exact fullCenter_swap_row45 b1
    · rfl
  have h3 : (fullCenter b2).submatrix (Equiv.refl (Fin 6)) τ = fullCenter b3 := by
    dsimp [τ, b3]
    cases (b 0 0 == b 0 1)
    · exact fullCenter_swap_col45 b2
    · rfl
  have hcomp :
      (fullCenter canonicalSigns).submatrix (centerRowPerm b) (centerColPerm b) =
        (((fullCenter canonicalSigns).submatrix σ1 (Equiv.refl (Fin 6))).submatrix
          σ2 (Equiv.refl (Fin 6))).submatrix (Equiv.refl (Fin 6)) τ := rfl
  have hb3 : b3 = b := by
    dsimp [b3, b2, b1]
    ext p q
    fin_cases p <;> fin_cases q <;>
      cases h00 : b 0 0 <;> cases h01 : b 0 1 <;>
      cases h10 : b 1 0 <;> cases h11 : b 1 1 <;>
      simp_all [goodSigns, canonicalSigns, flipRow0, flipRow1, flipCol1]
  rw [hcomp, h1, h2, h3, hb3]

/-- Every unitary signed center is a permuted sixth-root-of-unity Fourier matrix. -/
theorem fullCenter_fourier_orbit (b : Fin 2 → Fin 2 → Bool)
    (hb : goodSigns b = true) (i j : Fin 6) :
    fullCenter b i j =
      zeta6 ^ (fourierRowExp (centerRowPerm b i) * fourierColExp (centerColPerm b j)) := by
  rw [fullCenter_eq_submatrix_canonical b hb, Matrix.submatrix_apply,
    fullCenter_canonicalSigns_fourier]

private theorem canonicalCenter_column_row0 (j : Fin 6) :
    (canonicalCenterᴴ * canonicalCenter) 0 j =
      ((6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ)) 0 j := by
  fin_cases j <;> apply Complex.ext <;>
    norm_num [canonicalCenter, omega, omegaBar, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
      Fin.sum_univ_succ, Fin.ext_iff, Complex.star_def, Complex.conj_re,
      Complex.conj_im, Complex.mul_re, Complex.mul_im, Complex.div_re,
      Complex.div_im, Complex.I_re, Complex.I_im] <;>
    nlinarith [sqrt3_sq]

private theorem canonicalCenter_column_row1 (j : Fin 6) :
    (canonicalCenterᴴ * canonicalCenter) 1 j =
      ((6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ)) 1 j := by
  fin_cases j <;> apply Complex.ext <;>
    norm_num [canonicalCenter, omega, omegaBar, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
      Fin.sum_univ_succ, Fin.ext_iff, Complex.star_def, Complex.conj_re,
      Complex.conj_im, Complex.mul_re, Complex.mul_im, Complex.div_re,
      Complex.div_im, Complex.I_re, Complex.I_im] <;>
    nlinarith [sqrt3_sq]

private theorem canonicalCenter_column_row2 (j : Fin 6) :
    (canonicalCenterᴴ * canonicalCenter) 2 j =
      ((6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ)) 2 j := by
  fin_cases j <;> apply Complex.ext <;>
    norm_num [canonicalCenter, omega, omegaBar, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
      Fin.sum_univ_succ, Fin.ext_iff, Complex.star_def, Complex.conj_re,
      Complex.conj_im, Complex.mul_re, Complex.mul_im, Complex.div_re,
      Complex.div_im, Complex.I_re, Complex.I_im] <;>
    nlinarith [sqrt3_sq]

private theorem canonicalCenter_column_row3 (j : Fin 6) :
    (canonicalCenterᴴ * canonicalCenter) 3 j =
      ((6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ)) 3 j := by
  fin_cases j <;> apply Complex.ext <;>
    norm_num [canonicalCenter, omega, omegaBar, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
      Fin.sum_univ_succ, Fin.ext_iff, Complex.star_def, Complex.conj_re,
      Complex.conj_im, Complex.mul_re, Complex.mul_im, Complex.div_re,
      Complex.div_im, Complex.I_re, Complex.I_im] <;>
    nlinarith [sqrt3_sq]

private theorem canonicalCenter_column_row4 (j : Fin 6) :
    (canonicalCenterᴴ * canonicalCenter) 4 j =
      ((6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ)) 4 j := by
  fin_cases j <;> apply Complex.ext <;>
    norm_num [canonicalCenter, omega, omegaBar, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
      Fin.sum_univ_succ, Fin.ext_iff, Complex.star_def, Complex.conj_re,
      Complex.conj_im, Complex.mul_re, Complex.mul_im, Complex.div_re,
      Complex.div_im, Complex.I_re, Complex.I_im] <;>
    nlinarith [sqrt3_sq]

private theorem canonicalCenter_column_row5 (j : Fin 6) :
    (canonicalCenterᴴ * canonicalCenter) 5 j =
      ((6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ)) 5 j := by
  fin_cases j <;> apply Complex.ext <;>
    norm_num [canonicalCenter, omega, omegaBar, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
      Fin.sum_univ_succ, Fin.ext_iff, Complex.star_def, Complex.conj_re,
      Complex.conj_im, Complex.mul_re, Complex.mul_im, Complex.div_re,
      Complex.div_im, Complex.I_re, Complex.I_im] <;>
    nlinarith [sqrt3_sq]

theorem canonicalCenter_column_gram :
    canonicalCenterᴴ * canonicalCenter = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) := by
  ext i j
  fin_cases i
  · exact canonicalCenter_column_row0 j
  · exact canonicalCenter_column_row1 j
  · exact canonicalCenter_column_row2 j
  · exact canonicalCenter_column_row3 j
  · exact canonicalCenter_column_row4 j
  · exact canonicalCenter_column_row5 j

private theorem canonicalCenter_row_row0 (j : Fin 6) :
    (canonicalCenter * canonicalCenterᴴ) 0 j =
      ((6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ)) 0 j := by
  fin_cases j <;> apply Complex.ext <;>
    norm_num [canonicalCenter, omega, omegaBar, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
      Fin.sum_univ_succ, Fin.ext_iff, Complex.star_def, Complex.conj_re,
      Complex.conj_im, Complex.mul_re, Complex.mul_im, Complex.div_re,
      Complex.div_im, Complex.I_re, Complex.I_im] <;>
    nlinarith [sqrt3_sq]

private theorem canonicalCenter_row_row1 (j : Fin 6) :
    (canonicalCenter * canonicalCenterᴴ) 1 j =
      ((6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ)) 1 j := by
  fin_cases j <;> apply Complex.ext <;>
    norm_num [canonicalCenter, omega, omegaBar, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
      Fin.sum_univ_succ, Fin.ext_iff, Complex.star_def, Complex.conj_re,
      Complex.conj_im, Complex.mul_re, Complex.mul_im, Complex.div_re,
      Complex.div_im, Complex.I_re, Complex.I_im] <;>
    nlinarith [sqrt3_sq]

private theorem canonicalCenter_row_row2 (j : Fin 6) :
    (canonicalCenter * canonicalCenterᴴ) 2 j =
      ((6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ)) 2 j := by
  fin_cases j <;> apply Complex.ext <;>
    norm_num [canonicalCenter, omega, omegaBar, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
      Fin.sum_univ_succ, Fin.ext_iff, Complex.star_def, Complex.conj_re,
      Complex.conj_im, Complex.mul_re, Complex.mul_im, Complex.div_re,
      Complex.div_im, Complex.I_re, Complex.I_im] <;>
    nlinarith [sqrt3_sq]

private theorem canonicalCenter_row_row3 (j : Fin 6) :
    (canonicalCenter * canonicalCenterᴴ) 3 j =
      ((6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ)) 3 j := by
  fin_cases j <;> apply Complex.ext <;>
    norm_num [canonicalCenter, omega, omegaBar, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
      Fin.sum_univ_succ, Fin.ext_iff, Complex.star_def, Complex.conj_re,
      Complex.conj_im, Complex.mul_re, Complex.mul_im, Complex.div_re,
      Complex.div_im, Complex.I_re, Complex.I_im] <;>
    nlinarith [sqrt3_sq]

private theorem canonicalCenter_row_row4 (j : Fin 6) :
    (canonicalCenter * canonicalCenterᴴ) 4 j =
      ((6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ)) 4 j := by
  fin_cases j <;> apply Complex.ext <;>
    norm_num [canonicalCenter, omega, omegaBar, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
      Fin.sum_univ_succ, Fin.ext_iff, Complex.star_def, Complex.conj_re,
      Complex.conj_im, Complex.mul_re, Complex.mul_im, Complex.div_re,
      Complex.div_im, Complex.I_re, Complex.I_im] <;>
    nlinarith [sqrt3_sq]

private theorem canonicalCenter_row_row5 (j : Fin 6) :
    (canonicalCenter * canonicalCenterᴴ) 5 j =
      ((6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ)) 5 j := by
  fin_cases j <;> apply Complex.ext <;>
    norm_num [canonicalCenter, omega, omegaBar, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
      Fin.sum_univ_succ, Fin.ext_iff, Complex.star_def, Complex.conj_re,
      Complex.conj_im, Complex.mul_re, Complex.mul_im, Complex.div_re,
      Complex.div_im, Complex.I_re, Complex.I_im] <;>
    nlinarith [sqrt3_sq]

theorem canonicalCenter_row_gram :
    canonicalCenter * canonicalCenterᴴ = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) := by
  ext i j
  fin_cases i
  · exact canonicalCenter_row_row0 j
  · exact canonicalCenter_row_row1 j
  · exact canonicalCenter_row_row2 j
  · exact canonicalCenter_row_row3 j
  · exact canonicalCenter_row_row4 j
  · exact canonicalCenter_row_row5 j

private lemma submatrix_column_gram (M : Matrix (Fin 6) (Fin 6) ℂ)
    (σ τ : Equiv.Perm (Fin 6))
    (hCol : Mᴴ * M = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ)) :
    (M.submatrix σ τ)ᴴ * M.submatrix σ τ =
      (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) := by
  ext i j
  have hsum : ((M.submatrix σ τ)ᴴ * M.submatrix σ τ) i j = (Mᴴ * M) (τ i) (τ j) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply]
    exact Equiv.sum_comp σ (fun k => star (M k (τ i)) * M k (τ j))
  rw [hsum, hCol]
  simp only [Matrix.smul_apply, Matrix.one_apply, τ.injective.eq_iff]

private lemma submatrix_row_gram (M : Matrix (Fin 6) (Fin 6) ℂ)
    (σ τ : Equiv.Perm (Fin 6))
    (hRow : M * Mᴴ = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ)) :
    M.submatrix σ τ * (M.submatrix σ τ)ᴴ =
      (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) := by
  ext i j
  have hsum : (M.submatrix σ τ * (M.submatrix σ τ)ᴴ) i j = (M * Mᴴ) (σ i) (σ j) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply]
    exact Equiv.sum_comp τ (fun k => M (σ i) k * star (M (σ j) k))
  rw [hsum, hRow]
  simp only [Matrix.smul_apply, Matrix.one_apply, σ.injective.eq_iff]

/-- Every unitary signed center satisfies `(fullCenter b)ᴴ * fullCenter b = 6 I`. -/
theorem fullCenter_column_gram (b : Fin 2 → Fin 2 → Bool)
    (hb : goodSigns b = true) :
    (fullCenter b)ᴴ * fullCenter b = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) := by
  rw [fullCenter_eq_submatrix_canonical b hb,
    fullCenter_canonicalSigns_eq_canonicalCenter]
  exact submatrix_column_gram canonicalCenter (centerRowPerm b) (centerColPerm b)
    canonicalCenter_column_gram

/-- Every unitary signed center satisfies `fullCenter b * (fullCenter b)ᴴ = 6 I`. -/
theorem fullCenter_row_gram (b : Fin 2 → Fin 2 → Bool)
    (hb : goodSigns b = true) :
    fullCenter b * (fullCenter b)ᴴ = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) := by
  rw [fullCenter_eq_submatrix_canonical b hb,
    fullCenter_canonicalSigns_eq_canonicalCenter]
  exact submatrix_row_gram canonicalCenter (centerRowPerm b) (centerColPerm b)
    canonicalCenter_row_gram

/-- All eight unitary signed centers are genuine 6×6 complex Hadamard matrices. -/
theorem fullCenter_is_complex_hadamard (b : Fin 2 → Fin 2 → Bool)
    (hb : goodSigns b = true) :
    (fullCenter b)ᴴ * fullCenter b = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) ∧
      fullCenter b * (fullCenter b)ᴴ = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) ∧
      ∀ i j, Complex.normSq (fullCenter b i j) = 1 :=
  ⟨fullCenter_column_gram b hb, fullCenter_row_gram b hb, fullCenter_flat b⟩

/-- Exact cycle phase `(ρᵢ κⱼ) / 6` of the `(i, j)` entry of `canonicalCenter`. -/
noncomputable def canonicalCyclePhase (i j : Fin 6) : ℝ :=
  ((fourierRowExp i * fourierColExp j : ℕ) : ℝ) / 6

/-- Exact cycle phase of the `(i, j)` entry of `fullCenter b` via the permutation orbit. -/
noncomputable def fullCenterCyclePhase (b : Fin 2 → Fin 2 → Bool) (i j : Fin 6) : ℝ :=
  canonicalCyclePhase (centerRowPerm b i) (centerColPerm b j)

/-- The primitive sixth root of unity `ζ₆` equals `phase (2π · (1/6))`. -/
theorem zeta6_eq_phase :
    zeta6 = QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.phase (2 * Real.pi * (1 / 6)) := by
  unfold zeta6 QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.phase
  have harg : Complex.I * ((2 * Real.pi * (1 / 6) : ℝ) : ℂ) =
      ((Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast
  ring

/-- Every natural power `ζ₆^n` equals `phase (2π · (n/6))`. -/
theorem zeta6_pow_eq_phase (n : ℕ) :
    zeta6 ^ n = QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.phase (2 * Real.pi * ((n : ℝ) / 6)) := by
  rw [zeta6_eq_phase]
  unfold QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.phase
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- Every entry of `canonicalCenter` is `phase (2π · canonicalCyclePhase i j)`. -/
theorem canonicalCenter_eq_phase (i j : Fin 6) :
    canonicalCenter i j =
      QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.phase (2 * Real.pi * canonicalCyclePhase i j) := by
  rw [canonicalCenter_eq_fourier, zeta6_pow_eq_phase]
  rfl

/-- Every entry of a unitary signed center `fullCenter b` is
`phase (2π · fullCenterCyclePhase b i j)`. -/
theorem fullCenter_eq_phase (b : Fin 2 → Fin 2 → Bool)
    (hb : goodSigns b = true) (i j : Fin 6) :
    fullCenter b i j =
      QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.phase (2 * Real.pi * fullCenterCyclePhase b i j) := by
  rw [fullCenter_fourier_orbit b hb, zeta6_pow_eq_phase]
  rfl

/-- Every normalized column of `fullCenter b` (`goodSigns b = true`) is the exact
`MUB6Global.cycleVector` of its column cycle-phase profile `fun i => fullCenterCyclePhase b i j`. -/
theorem normalizeHadamard_fullCenter_eq_cycleVector (b : Fin 2 → Fin 2 → Bool)
    (hb : goodSigns b = true) (j : Fin 6) :
    (fun i => QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.normalizeHadamard (fullCenter b) i j) =
      QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector (fun i => fullCenterCyclePhase b i j) := by
  funext i
  simp only [QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.normalizeHadamard, Matrix.smul_apply, smul_eq_mul,
    QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector, fullCenter_eq_phase b hb i j]

/-- Every normalized column of a cycle-phase perturbation `H` of `fullCenter b`
equals `MUB6Global.cycleVector (fun i => fullCenterCyclePhase b i j + φ i j)`. -/
theorem normalizeHadamard_eq_perturbed_cycleVector
    (b : Fin 2 → Fin 2 → Bool) (hb : goodSigns b = true)
    (H : Matrix (Fin 6) (Fin 6) ℂ) (φ : Fin 6 → Fin 6 → ℝ)
    (hPhase : ∀ i j, H i j = fullCenter b i j *
      Complex.exp (2 * Real.pi * Complex.I * (φ i j : ℂ)))
    (j : Fin 6) :
    (fun i => QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.normalizeHadamard H i j) =
      QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector
        (fun i => fullCenterCyclePhase b i j + φ i j) := by
  funext i
  simp only [QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.normalizeHadamard, Matrix.smul_apply, smul_eq_mul,
    QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector, hPhase i j, fullCenter_eq_phase b hb i j]
  congr 1
  unfold QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Centering the `j`-th column of a cycle-phase perturbation `φ` by its column mean
places the normalized column of `H` inside `MUB6Global.InBall` of radius `r_φ` around
`fun i => fullCenterCyclePhase b i j`. -/
theorem normalizeHadamard_column_inBall
    (b : Fin 2 → Fin 2 → Bool) (hb : goodSigns b = true)
    (H : Matrix (Fin 6) (Fin 6) ℂ) (φ : Fin 6 → Fin 6 → ℝ) (r_φ : ℝ)
    (hPhase : ∀ i j, H i j = fullCenter b i j *
      Complex.exp (2 * Real.pi * Complex.I * (φ i j : ℂ)))
    (hSumSq : (∑ i, ∑ j, (φ i j) ^ 2) ≤ r_φ ^ 2)
    (j : Fin 6) :
    QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall
      (fun i => fullCenterCyclePhase b i j) r_φ
      (fun i => QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.normalizeHadamard H i j) := by
  let μ : ℝ := (∑ k : Fin 6, φ k j) / 6
  let x : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6 := fun i => φ i j - μ
  let c : ℂ := QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.phase (2 * Real.pi * μ)
  have hsum_φ : ∑ k : Fin 6, φ k j =
      φ 0 j + φ 1 j + φ 2 j + φ 3 j + φ 4 j + φ 5 j :=
    Fin.sum_univ_six (fun k => φ k j)
  have hx_zero : (∑ i : Fin 6, x i) = 0 := by
    rw [Fin.sum_univ_six]
    dsimp [x, μ]
    rw [hsum_φ]
    ring
  have hx_col : (∑ i : Fin 6, (x i) ^ 2) ≤ ∑ i : Fin 6, (φ i j) ^ 2 := by
    have hdiff : (∑ i : Fin 6, (φ i j) ^ 2) - (∑ i : Fin 6, (x i) ^ 2) = 6 * μ ^ 2 := by
      rw [Fin.sum_univ_six, Fin.sum_univ_six]
      dsimp [x, μ]
      rw [hsum_φ]
      ring
    nlinarith [sq_nonneg μ]
  have hcol_mat : (∑ i : Fin 6, (φ i j) ^ 2) ≤ ∑ i : Fin 6, ∑ k : Fin 6, (φ i k) ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.single_le_sum
      (fun k _ => Finset.sum_nonneg (fun i _ => sq_nonneg (φ i k)))
      (Finset.mem_univ j)
  have hx_sq : (∑ i : Fin 6, (x i) ^ 2) ≤ r_φ ^ 2 :=
    (hx_col.trans hcol_mat).trans hSumSq
  have hc_normSq : Complex.normSq c = 1 := by
    dsimp [c]
    rw [Complex.normSq_eq_norm_sq, QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.phase_norm, one_pow]
  have hvec : (fun i => QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.normalizeHadamard H i j) =
      fun i => c * QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector
        ((fun k => fullCenterCyclePhase b k j) + x) i := by
    rw [normalizeHadamard_eq_perturbed_cycleVector b hb H φ hPhase j]
    funext i
    dsimp only [QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector]
    rw [mul_left_comm]
    congr 1
    dsimp [c, x]
    unfold QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.phase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  exact ⟨x, c, hx_zero, hx_sq, hc_normSq, hvec⟩

/-- Every actual complex Hadamard source in the closed nine-phase signed-seed ball
of radius `1/32` has all six normalized columns inside `MUB6Global.InBall` of
cycle-phase radius `1/36` around one of the eight unitary signed centers. -/
theorem actual_source_columns_in_cycle_ball
    (H : Matrix (Fin 6) (Fin 6) ℂ) (s : Fin 9 → ℝ)
    (hFlat : ∀ i j, Complex.normSq (H i j) = 1)
    (hColumn : Hᴴ * H = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ))
    (hRow : H * Hᴴ = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ))
    (hEnergy : (∑ k, s k ^ 2) ≤ (1 / 32 : ℝ) ^ 2)
    (hE : completionBlockE H = seedBlockE
      ((-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ))))
    (hB : completionBlockB H = seedBlockB (fun j : Fin 4 => signs j *
      Complex.exp (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))))
    (hC : completionBlockC H = seedBlockC (fun i : Fin 4 => signs i *
      Complex.exp (Complex.I * (s (Fin.natAdd 4 i).succ : ℂ)))) :
    ∃ b : Fin 2 → Fin 2 → Bool, goodSigns b = true ∧
      ∀ j : Fin 6,
        QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall
          (fun i => fullCenterCyclePhase b i j) (1 / 36)
          (fun i => QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.normalizeHadamard H i j) := by
  obtain ⟨b, φ, hgood, _hunit, _hDSq, _hFullSq, _hFull, _hφ, hPhase, hSumSq, _hSqrt36, _hSqrt100⟩ :=
    actual_source_grid_free_full_matrix_with_cycles_phase H s
      hFlat hColumn hRow hEnergy hE hB hC
  exact ⟨b, hgood, fun j =>
    normalizeHadamard_column_inBall b hgood H φ (1 / 36) hPhase hSumSq.le j⟩

end QuantumAlgorithm.OpenQuestions.MUB6.SignedSeed
