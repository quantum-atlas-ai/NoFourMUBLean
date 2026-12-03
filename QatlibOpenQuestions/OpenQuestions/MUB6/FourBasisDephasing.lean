module

public import QatlibOpenQuestions.OpenQuestions.MUB6.UnitaryBasisBridge
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

open scoped Matrix

namespace QatlibDev.OpenQuestions.MUB6

private theorem phase_conj_mul (z : ℂ) (hz : Complex.normSq z = 1) :
    (starRingEnd ℂ) z * z = 1 := by
  simpa only [hz, Complex.ofReal_one] using
    (Complex.normSq_eq_conj_mul_self (z := z)).symm

private theorem phase_mul_conj (z : ℂ) (hz : Complex.normSq z = 1) :
    z * (starRingEnd ℂ) z = 1 := by
  rw [mul_comm]
  exact phase_conj_mul z hz

private theorem phase_diagonal_unitary {d : ℕ} (p : Fin d → ℂ)
    (hp : ∀ i, Complex.normSq (p i) = 1) :
    Matrix.diagonal p ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  have hProduct : (fun i => (star p) i * p i) = fun _ => (1 : ℂ) := by
    funext i
    simpa only [Pi.star_apply, Complex.star_def] using phase_conj_mul (p i) (hp i)
  rw [hProduct, Matrix.diagonal_one]

/-- A common row phase and arbitrary individual column phases preserve every relative
Gram squared modulus and preserve unitarity, including empty dimensions and families. -/
theorem common_phase_gauge_normSq {n d : ℕ}
    (A : Fin n → Matrix (Fin d) (Fin d) ℂ)
    (rho : Fin d → ℂ) (k : Fin n → Fin d → ℂ)
    (hRho : ∀ i, Complex.normSq (rho i) = 1)
    (hK : ∀ r j, Complex.normSq (k r j) = 1) :
    let U : Fin n → Matrix (Fin d) (Fin d) ℂ :=
      fun r => Matrix.diagonal rho * A r * Matrix.diagonal (k r)
    (∀ r, A r ∈ Matrix.unitaryGroup (Fin d) ℂ →
      U r ∈ Matrix.unitaryGroup (Fin d) ℂ) ∧
    (∀ r s i j,
      Complex.normSq (((U r)ᴴ * U s) i j) =
        Complex.normSq (((A r)ᴴ * A s) i j)) := by
  dsimp only
  have hL := phase_diagonal_unitary rho hRho
  have hLGram : (Matrix.diagonal rho)ᴴ * Matrix.diagonal rho = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using hL.1
  constructor
  · intro r hA
    exact (Matrix.unitaryGroup (Fin d) ℂ).mul_mem
      ((Matrix.unitaryGroup (Fin d) ℂ).mul_mem hL hA)
      (phase_diagonal_unitary (k r) (hK r))
  · intro r s i j
    have hRelative :
        (Matrix.diagonal rho * A r * Matrix.diagonal (k r))ᴴ *
            (Matrix.diagonal rho * A s * Matrix.diagonal (k s)) =
          (Matrix.diagonal (k r))ᴴ * ((A r)ᴴ * A s) * Matrix.diagonal (k s) := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
      calc
        _ = (Matrix.diagonal (k r))ᴴ *
            ((A r)ᴴ * ((Matrix.diagonal rho)ᴴ * Matrix.diagonal rho) * A s) *
            Matrix.diagonal (k s) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hLGram]; simp only [Matrix.mul_one]
    rw [hRelative]
    simp only [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal,
      Matrix.diagonal_mul, Pi.star_apply, Complex.star_def,
      Complex.normSq_mul, Complex.normSq_conj, hK, one_mul, mul_one]

private theorem phase_scaled_unitary_grams {d : ℕ}
    (V : Matrix (Fin d) (Fin d) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin d) ℂ) (c : ℝ) :
    (c • V)ᴴ * (c • V) = (c * c) • (1 : Matrix (Fin d) (Fin d) ℂ) ∧
    (c • V) * (c • V)ᴴ = (c * c) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  have hColumn : Vᴴ * V = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using hV.1
  have hRow : V * Vᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using hV.2
  constructor
  · simp only [Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, hColumn]
  · simp only [Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, hRow]

/-- Deterministic dephasing of the second matrix preserves the entire actual four-basis
extension, with a common row gauge and individual column gauges. -/
theorem four_basis_dephased_hadamard_representation
    (b : Fin 4 → Basis6) (hb : BasisMUBFamily b) :
    let A : Fin 4 → Matrix (Fin 6) (Fin 6) ℂ :=
      fun r => basisCoordinateMatrix (b 0) (b r)
    let H0 : Matrix (Fin 6) (Fin 6) ℂ := (Real.sqrt 6 : ℝ) • A 1
    let rho : Fin 6 → ℂ := fun i => (starRingEnd ℂ) (H0 i 0)
    let kappa : Fin 6 → ℂ := fun j => H0 0 0 * (starRingEnd ℂ) (H0 0 j)
    let L := Matrix.diagonal rho
    let R := Matrix.diagonal kappa
    let C : Fin 4 → Matrix (Fin 6) (Fin 6) ℂ :=
      fun r => if r = 0 then Lᴴ else if r = 1 then R else 1
    let U : Fin 4 → Matrix (Fin 6) (Fin 6) ℂ := fun r => L * A r * C r
    let H := L * H0 * R
    Hᴴ * H = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) ∧
    H * Hᴴ = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) ∧
    (∀ i j, Complex.normSq (H i j) = 1) ∧
    (∀ j, H 0 j = 1) ∧ (∀ i, H i 0 = 1) ∧
    U 0 = 1 ∧ H = (Real.sqrt 6 : ℝ) • U 1 ∧
    (∀ r, U r ∈ Matrix.unitaryGroup (Fin 6) ℂ) ∧
    (∀ r s, r ≠ s → ∀ i j,
      Complex.normSq (((U r)ᴴ * U s) i j) = (1 / 6 : ℝ)) ∧
    ∃ b' : Fin 4 → Basis6,
      BasisMUBFamily b' ∧
      b' 0 = EuclideanSpace.basisFun (Fin 6) ℂ ∧
      (∀ r, basisCoordinateMatrix (EuclideanSpace.basisFun (Fin 6) ℂ) (b' r) = U r) := by
  let A : Fin 4 → Matrix (Fin 6) (Fin 6) ℂ :=
    fun r => basisCoordinateMatrix (b 0) (b r)
  let H0 : Matrix (Fin 6) (Fin 6) ℂ := (Real.sqrt 6 : ℝ) • A 1
  let rho : Fin 6 → ℂ := fun i => (starRingEnd ℂ) (H0 i 0)
  let kappa : Fin 6 → ℂ := fun j => H0 0 0 * (starRingEnd ℂ) (H0 0 j)
  let L := Matrix.diagonal rho
  let R := Matrix.diagonal kappa
  let C : Fin 4 → Matrix (Fin 6) (Fin 6) ℂ :=
    fun r => if r = 0 then Lᴴ else if r = 1 then R else 1
  let U : Fin 4 → Matrix (Fin 6) (Fin 6) ℂ := fun r => L * A r * C r
  let H := L * H0 * R
  change Hᴴ * H = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) ∧
    H * Hᴴ = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) ∧
    (∀ i j, Complex.normSq (H i j) = 1) ∧
    (∀ j, H 0 j = 1) ∧ (∀ i, H i 0 = 1) ∧
    U 0 = 1 ∧ H = (Real.sqrt 6 : ℝ) • U 1 ∧
    (∀ r, U r ∈ Matrix.unitaryGroup (Fin 6) ℂ) ∧
    (∀ r s, r ≠ s → ∀ i j,
      Complex.normSq (((U r)ᴴ * U s) i j) = (1 / 6 : ℝ)) ∧
    ∃ b' : Fin 4 → Basis6,
      BasisMUBFamily b' ∧ b' 0 = EuclideanSpace.basisFun (Fin 6) ℂ ∧
      (∀ r, basisCoordinateMatrix (EuclideanSpace.basisFun (Fin 6) ℂ) (b' r) = U r)
  have hBase : A 0 = 1 ∧
      (∀ r, A r ∈ Matrix.unitaryGroup (Fin 6) ℂ) ∧
      (∀ r s, r ≠ s → ∀ i j,
        Complex.normSq (((A r)ᴴ * A s) i j) = (1 / 6 : ℝ)) :=
    basis_mub_common_matrix_representation b hb
  rcases hBase with ⟨hA0, hAUnitary, hAPair⟩
  have hAEntry (i j : Fin 6) : Complex.normSq (A 1 i j) = (1 / 6 : ℝ) := by
    have he := hAPair 0 1 (by decide) i j
    simpa only [hA0, Matrix.conjTranspose_one, Matrix.one_mul] using he
  have hSqrt : (Real.sqrt 6) ^ 2 = (6 : ℝ) := Real.sq_sqrt (by norm_num)
  have hSqrtMul : Real.sqrt 6 * Real.sqrt 6 = (6 : ℝ) := by
    simpa only [pow_two] using hSqrt
  have hH0Entry (i j : Fin 6) : Complex.normSq (H0 i j) = 1 := by
    simp only [H0, Matrix.smul_apply, Complex.real_smul, Complex.normSq_mul,
      Complex.normSq_ofReal, hSqrtMul, hAEntry]
    norm_num
  have hRho (i : Fin 6) : Complex.normSq (rho i) = 1 := by
    simp only [rho, Complex.normSq_conj, hH0Entry]
  have hKappa (j : Fin 6) : Complex.normSq (kappa j) = 1 := by
    simp only [kappa, Complex.normSq_mul, Complex.normSq_conj, hH0Entry, one_mul]
  have hLUnitary : L ∈ Matrix.unitaryGroup (Fin 6) ℂ :=
    phase_diagonal_unitary rho hRho
  have hLRow : L * Lᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using hLUnitary.2
  let k : Fin 4 → Fin 6 → ℂ :=
    fun r j => if r = 0 then (starRingEnd ℂ) (rho j) else if r = 1 then kappa j else 1
  have hCDiag (r : Fin 4) : C r = Matrix.diagonal (k r) := by
    by_cases h0 : r = 0
    · simp [C, k, h0, L, Matrix.diagonal_conjTranspose, Pi.star_apply]
    · by_cases h1 : r = 1
      · simp [C, k, h1, R]
      · simp [C, k, h0, h1]
  have hK (r : Fin 4) (j : Fin 6) : Complex.normSq (k r j) = 1 := by
    by_cases h0 : r = 0
    · simp [k, h0, Complex.normSq_conj, hRho]
    · by_cases h1 : r = 1
      · simp [k, h1, hKappa]
      · simp [k, h0, h1]
  have hGauge := common_phase_gauge_normSq A rho k hRho hK
  have hUUnitary (r : Fin 4) : U r ∈ Matrix.unitaryGroup (Fin 6) ℂ := by
    have he := hGauge.1 r (hAUnitary r)
    change L * A r * Matrix.diagonal (k r) ∈ Matrix.unitaryGroup (Fin 6) ℂ at he
    rw [← hCDiag r] at he
    exact he
  have hUPair (r s : Fin 4) (hrs : r ≠ s) (i j : Fin 6) :
      Complex.normSq (((U r)ᴴ * U s) i j) = (1 / 6 : ℝ) := by
    have he := hGauge.2 r s i j
    change Complex.normSq (((L * A r * Matrix.diagonal (k r))ᴴ *
      (L * A s * Matrix.diagonal (k s))) i j) =
      Complex.normSq (((A r)ᴴ * A s) i j) at he
    rw [← hCDiag r, ← hCDiag s] at he
    exact he.trans (hAPair r s hrs i j)
  have hC0 : C 0 = Lᴴ := by simp [C]
  have hC1 : C 1 = R := by simp [C]
  have hU0 : U 0 = 1 := by
    dsimp only [U]
    rw [hA0, hC0, Matrix.mul_one]
    exact hLRow
  have hHU : H = (Real.sqrt 6 : ℝ) • U 1 := by
    dsimp only [H, H0, U]
    rw [hC1, Matrix.mul_smul, Matrix.smul_mul]
  have hHGrams : Hᴴ * H = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) ∧
      H * Hᴴ = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) := by
    simpa only [← hHU, hSqrtMul] using
      phase_scaled_unitary_grams (U 1) (hUUnitary 1) (Real.sqrt 6)
  have hEntry (i j : Fin 6) : H i j =
      (starRingEnd ℂ) (H0 i 0) * H0 i j * (H0 0 0 * (starRingEnd ℂ) (H0 0 j)) := by
    simp only [H, L, R, Matrix.mul_diagonal, Matrix.diagonal_mul, rho, kappa]
  have hHEntry (i j : Fin 6) : Complex.normSq (H i j) = 1 := by
    rw [hEntry]
    simp only [Complex.normSq_mul, Complex.normSq_conj, hH0Entry, one_mul]
  have hFirstRow (j : Fin 6) : H 0 j = 1 := by
    rw [hEntry]
    calc
      _ = ((starRingEnd ℂ) (H0 0 0) * H0 0 0) *
          (H0 0 j * (starRingEnd ℂ) (H0 0 j)) := by ring
      _ = 1 := by rw [phase_conj_mul _ (hH0Entry 0 0),
        phase_mul_conj _ (hH0Entry 0 j), mul_one]
  have hFirstColumn (i : Fin 6) : H i 0 = 1 := by
    rw [hEntry, phase_conj_mul _ (hH0Entry i 0),
      phase_mul_conj _ (hH0Entry 0 0), one_mul]
  refine ⟨hHGrams.1, hHGrams.2, hHEntry, hFirstRow, hFirstColumn,
    hU0, hHU, hUUnitary, hUPair, ?_⟩
  let b' : Fin 4 → Basis6 := fun r => basisFromUnitary (U r) (hUUnitary r)
  have hCoords (r : Fin 4) :
      basisCoordinateMatrix (EuclideanSpace.basisFun (Fin 6) ℂ) (b' r) = U r :=
    basis_from_unitary_coordinates (U r) (hUUnitary r)
  refine ⟨b', ?_, ?_, hCoords⟩
  · intro r s hrs i j
    rw [basis_from_unitary_inner]
    exact hUPair r s hrs i j
  · have hSelf : basisCoordinateMatrix (EuclideanSpace.basisFun (Fin 6) ℂ)
        (EuclideanSpace.basisFun (Fin 6) ℂ) = 1 := by
      change (EuclideanSpace.basisFun (Fin 6) ℂ).toBasis.toMatrix
        (EuclideanSpace.basisFun (Fin 6) ℂ).toBasis = 1
      exact Module.Basis.toMatrix_self _
    apply DFunLike.ext
    intro j
    apply (EuclideanSpace.basisFun (Fin 6) ℂ).repr.injective
    ext i
    simpa only [basisCoordinateMatrix, Module.Basis.toMatrix_apply,
      OrthonormalBasis.coe_toBasis_repr_apply] using
      congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M i j)
        ((hCoords 0).trans (hU0.trans hSelf.symm))

end QatlibDev.OpenQuestions.MUB6
