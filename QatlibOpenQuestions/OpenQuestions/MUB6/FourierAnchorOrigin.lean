module

public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms

/-!
oq_supports: mub6

At the centre of the published Fourier edge chart the full phase array is
`(i*j % 6) * π/3`. Calculations first take place in ℤ[ζ], ζ² = ζ−1, then
the ring homomorphism evaluates ζ at exp(iπ/3).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
open scoped BigOperators Matrix

namespace Qatlib.MUB.FourierAnchorOrigin

abbrev CycloSix := QuadraticAlgebra ℤ (-1) 1

def z : CycloSix := QuadraticAlgebra.omega

noncomputable def zeta : ℂ := ⟨1/2, Real.sqrt 3/2⟩

theorem zeta_eq_exp : zeta = Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_three, Real.sin_pi_div_three]
  apply Complex.ext <;> simp [zeta]

private theorem zeta_squared : zeta * zeta = -1 + zeta := by
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  apply Complex.ext <;> simp [zeta, Complex.mul_re, Complex.mul_im] <;> nlinarith

private theorem star_zeta : star zeta = 1 - zeta := by
  apply Complex.ext <;> simp [zeta]
  ring

noncomputable def embed : CycloSix →ₐ[ℤ] ℂ :=
  QuadraticAlgebra.lift ⟨zeta, by simpa using zeta_squared⟩

private theorem embed_formula (x : CycloSix) : embed x = (x.re : ℂ) + (x.im : ℂ) * zeta := by
  change x.re • (1 : ℂ) + x.im • zeta = _
  simp [zsmul_eq_mul]

@[simp] private theorem embed_six : embed (6 : CycloSix) = 6 := map_natCast embed 6
@[simp] private theorem embed_two : embed (2 : CycloSix) = 2 := map_natCast embed 2

@[simp] private theorem embed_z : embed z = zeta := by simp [embed_formula, z]

@[simp] private theorem embed_star (x : CycloSix) : embed (star x) = star (embed x) := by
  rw [embed_formula, embed_formula, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star]
  simp [star_zeta, star_mul']
  ring

/-- Fourier phase integer array, also used by the 31-row whole-ball checker. -/
def powers (i j : Fin 6) : Nat := (i.val * j.val) % 6

def exactFourier (i j : Fin 6) : CycloSix := z ^ powers i j

noncomputable def fourier : Matrix (Fin 6) (Fin 6) ℂ := fun i j => embed (exactFourier i j)

theorem fourier_entry (i j : Fin 6) : fourier i j = zeta ^ powers i j := by
  simp [fourier, exactFourier]

/-- These are exactly the source's TH0=(1,2,2,4) and PH0=(3,4,5,0,2,4). -/
theorem origin_indices :
    [powers 1 1, powers 1 2, powers 2 1, powers 2 2] = [1, 2, 2, 4] ∧
    [powers 1 3, powers 1 4, powers 1 5, powers 2 3, powers 2 4, powers 2 5] =
      [3, 4, 5, 0, 2, 4] := by decide +kernel

def lo (i : Fin 3) : Fin 6 := i.castAdd 3
def hi (i : Fin 3) : Fin 6 := Fin.natAdd 3 i

/-- The four blocks, in the row and column order of the edge certificate. -/
noncomputable def E : Matrix (Fin 3) (Fin 3) ℂ := fun i j => fourier (lo i) (lo j)
noncomputable def B : Matrix (Fin 3) (Fin 3) ℂ := fun i j => fourier (lo i) (hi j)
noncomputable def C : Matrix (Fin 3) (Fin 3) ℂ := fun i j => fourier (hi i) (lo j)
noncomputable def D : Matrix (Fin 3) (Fin 3) ℂ := fun i j => fourier (hi i) (hi j)

private def bInt : Matrix (Fin 3) (Fin 3) CycloSix := fun i j => exactFourier (lo i) (hi j)

def permanent3 {R : Type*} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R) : R :=
  A 0 0 * A 1 1 * A 2 2 + A 0 0 * A 1 2 * A 2 1 +
  A 0 1 * A 1 0 * A 2 2 + A 0 1 * A 1 2 * A 2 0 +
  A 0 2 * A 1 0 * A 2 1 + A 0 2 * A 1 1 * A 2 0

private def determinant3 {R : Type*} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R) : R :=
  A 0 0 * A 1 1 * A 2 2 - A 0 0 * A 1 2 * A 2 1 -
  A 0 1 * A 1 0 * A 2 2 + A 0 1 * A 1 2 * A 2 0 +
  A 0 2 * A 1 0 * A 2 1 - A 0 2 * A 1 1 * A 2 0

private theorem gram_exact : ∀ i j : Fin 6,
    ∑ k, exactFourier i k * star (exactFourier j k) = if i = j then 6 else 0 := by
  decide +kernel

/-- The 15 off-diagonal row products have zero real and imaginary parts. -/
theorem fourier_row_gram (i j : Fin 6) :
    ∑ k, fourier i k * star (fourier j k) = if i = j then 6 else 0 := by
  simpa [fourier, apply_ite] using congrArg embed (gram_exact i j)

private theorem sides_exact : ∀ i j : Fin 3, i ≠ j →
    (∑ k, bInt i k * star (bInt j k)) +
    (∑ k, exactFourier (lo i) (lo k) * star (exactFourier (lo j) (lo k))) = 0 := by
  decide +kernel

/-- At the origin all three complex moment residuals vanish (six real coordinates). -/
theorem side_moments (i j : Fin 3) (h : i ≠ j) :
    (∑ k, B i k * star (B j k)) + (∑ k, E i k * star (E j k)) = 0 := by
  simpa [E, B, fourier, bInt] using congrArg embed (sides_exact i j h)

theorem sides_transposed (i j : Fin 3) : C i j = B j i := by
  simp [B, C, fourier, exactFourier, powers, Nat.mul_comm]

theorem seed_transposed (i j : Fin 3) : E i j = E j i := by
  simp [E, fourier, exactFourier, powers, Nat.mul_comm]

/-- The vertical variables are evaluated at the same zero parameter. -/
theorem vertical_moments (i j : Fin 3) (h : i ≠ j) :
    (∑ k, C k i * star (C k j)) + (∑ k, E k i * star (E k j)) = 0 := by
  simpa only [sides_transposed, seed_transposed _ i, seed_transposed _ j] using side_moments i j h

private theorem factors :
    permanent3 bInt = 1 ∧ determinant3 bInt = 1 - 2*z ∧
      (∏ i, ∏ j, star (bInt i j)) = 1 := by decide +kernel

noncomputable def psi (X : Matrix (Fin 3) (Fin 3) ℂ) : ℂ :=
  permanent3 X * X.det ^ 2 * ∏ i, ∏ j, star (X i j)

theorem permanent_B : permanent3 B = 1 := by
  simpa [permanent3, B, bInt, fourier] using congrArg embed factors.1

theorem determinant_B : Matrix.det B = 1 - 2*zeta := by
  rw [Matrix.det_fin_three]
  simpa [determinant3, B, bInt, fourier] using congrArg embed factors.2.1

theorem signature_B : psi B = -3 := by
  have hp : (∏ i, ∏ j, star (B i j)) = 1 := by
    simpa [B, bInt, fourier] using congrArg embed factors.2.2
  rw [psi, permanent_B, determinant_B, hp, one_mul, mul_one]
  linear_combination 4*zeta_squared

/-- The displayed lower-right block satisfies the forced completion equation. -/
theorem forced_block (i j : Fin 3) :
    (∑ k, D i k * star (B j k)) = -(∑ k, C i k * star (E j k)) := by
  have h : ∀ a b : Fin 3,
      (∑ k, exactFourier (hi a) (hi k) * star (bInt b k)) =
        -(∑ k, exactFourier (hi a) (lo k) * star (exactFourier (lo b) (lo k))) := by
    decide +kernel
  simpa [B, C, D, E, fourier, bInt] using congrArg embed (h i j)

/-- The block assembly uses the same 0,1,2 / 3,4,5 split on both axes. -/
theorem assembled :
    Matrix.fromBlocks E B C D = fourier.submatrix (finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6)
      (finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6) := by
  ext i j
  cases i <;> cases j <;> rfl

theorem determinant_B_ne_zero : Matrix.det B ≠ 0 := by
  intro h
  have hs := signature_B
  rw [psi, h] at hs
  norm_num at hs

/-- The fourth block is exactly the forced completion used in SPEC §10. -/
theorem forced_completion : D = -(C * Eᴴ) * (Bᴴ)⁻¹ := by
  have hb : IsUnit (Bᴴ).det := by
    rw [Matrix.det_conjTranspose, isUnit_iff_ne_zero]
    simpa using determinant_B_ne_zero
  have hm : D * Bᴴ = -(C * Eᴴ) := by
    ext i j
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using forced_block i j
  calc D = D * Bᴴ * (Bᴴ)⁻¹ := (Matrix.mul_nonsing_inv_cancel_right _ _ hb).symm
       _ = -(C * Eᴴ) * (Bᴴ)⁻¹ := by rw [hm]

/-- Source affine-Fourier order at its two unit parameters, with ordinary indices. -/
def affineAtOne {R : Type*} [CommRing R] (w : R) : Matrix (Fin 6) (Fin 6) R :=
  !![1, 1, 1, 1, 1, 1;
     1, -1, 1, -1, 1, -1;
     1, 1, w, w, w^2, w^2;
     1, -1, w, -w, w^2, -(w^2);
     1, 1, w^2, w^2, w, w;
     1, -1, w^2, -(w^2), w, -w]

def rowOrder : Fin 6 → Fin 6 := ![0, 3, 2, 5, 4, 1]
def colOrder : Fin 6 → Fin 6 := ![0, 3, 4, 1, 2, 5]
noncomputable def affineRows : Equiv.Perm (Fin 6) :=
  Equiv.ofBijective rowOrder (by decide +kernel)
noncomputable def affineCols : Equiv.Perm (Fin 6) :=
  Equiv.ofBijective colOrder (by decide +kernel)

theorem zeta_sq_standard_omega : zeta^2 = (⟨-(1/2), Real.sqrt 3/2⟩ : ℂ) := by
  rw [pow_two, zeta_squared]
  apply Complex.ext <;> simp [zeta]
  ring

/-- The explicit native affine-Fourier representative is a row/column reordering. -/
theorem affine_reordering : fourier.submatrix affineRows affineCols = affineAtOne (zeta^2) := by
  have hk (i j : Fin 6) : exactFourier (rowOrder i) (colOrder j) = (affineAtOne (z^2) i j : CycloSix) := by
    fin_cases i <;> fin_cases j <;> decide +kernel
  ext i j
  have hm : embed (affineAtOne (z^2) i j) = affineAtOne (zeta^2) i j := by
    fin_cases i <;> fin_cases j <;> simp [affineAtOne]
  exact (congrArg embed (hk i j)).trans hm

/-- Canonical radians at the origin of the actual whole-ball lift. -/
noncomputable def q0 (i j : Fin 6) : ℝ := (powers i j : ℝ) * Real.pi / 3

theorem exp_q0 (i j : Fin 6) :
    Complex.exp (((q0 i j : ℝ) : ℂ) * Complex.I) = fourier i j := by
  rw [fourier_entry, zeta_eq_exp, ← Complex.exp_nat_mul]
  congr 1
  simp only [q0, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.ofReal_ofNat]
  ring

/-- At w=0, the 31 whole-ball equations are the real and imaginary parts of
the 15 off-diagonal row Grams and the imaginary side signature. -/
def centreEquations (M : Matrix (Fin 6) (Fin 6) ℂ) : Prop :=
  (∀ i j : Fin 6, i < j → (∑ k, M i k * star (M j k)) = 0) ∧
    (psi (M.submatrix lo hi)).im = 0

theorem fourier_satisfies_centreEquations : centreEquations fourier := by
  constructor
  · intro i j hij
    rw [fourier_row_gram]
    simp [ne_of_lt hij]
  · change (psi B).im = 0
    rw [signature_B]
    norm_num

/-- The row pairs in the exact order of the 31-component published residual. -/
def rowPairs : Fin 15 → Fin 6 × Fin 6 :=
  ![(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),
    (2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]

private theorem rowPairs_lt : ∀ i, (rowPairs i).1 < (rowPairs i).2 := by decide +kernel

/-- Fifteen real Grams, the fifteen imaginary parts, then the imaginary side signature. -/
noncomputable def augmentedResiduals (M : Matrix (Fin 6) (Fin 6) ℂ) (r : Fin 31) : ℝ :=
  let p := rowPairs ⟨r.val % 15, Nat.mod_lt _ (by decide)⟩
  let gram := ∑ k, M p.1 k * star (M p.2 k)
  if r.val < 15 then gram.re else if r.val < 30 then gram.im else (psi (M.submatrix lo hi)).im

theorem fourier_residual_vector : augmentedResiduals fourier = 0 := by
  funext r
  obtain ⟨gram, sig⟩ := fourier_satisfies_centreEquations
  let k : Fin 15 := ⟨r.val % 15, Nat.mod_lt _ (by decide)⟩
  let g : ℂ := ∑ j, fourier (rowPairs k).1 j * star (fourier (rowPairs k).2 j)
  have h : g = 0 := gram _ _ (rowPairs_lt k)
  change (if r.val < 15 then g.re else if r.val < 30 then g.im
    else (psi (fourier.submatrix lo hi)).im) = 0
  rw [h, sig]
  simp

abbrev NormalVector := Fin 22 → ℝ
abbrev PhaseMatrix := Matrix (Fin 6) (Fin 6) ℝ

noncomputable def normalNorm (z : NormalVector) : ℝ := Real.sqrt (∑ i, z i ^ 2)

/-- At w=0 the source lift is q0 + Xz, with 22 normal coordinates. -/
noncomputable def centreLift (X : NormalVector →ₗ[ℝ] PhaseMatrix) (z : NormalVector) :
    Matrix (Fin 6) (Fin 6) ℂ :=
  fun i j => Complex.exp (((q0 i j + X z i j : ℝ) : ℂ) * Complex.I)

@[simp] theorem centreLift_zero (X : NormalVector →ₗ[ℝ] PhaseMatrix) : centreLift X 0 = fourier := by
  ext i j
  simp [centreLift, exp_q0]

/-- The actual contraction uses YΦ=0, with a 31→22 linear preconditioner.
The Fourier point solves the full residual and hence every such projected system. -/
theorem unique_wholeball_origin (X : NormalVector →ₗ[ℝ] PhaseMatrix)
    (Y : (Fin 31 → ℝ) →ₗ[ℝ] NormalVector) (tau : ℝ) (htau : 0 ≤ tau)
    (selected : NormalVector) (hs : normalNorm selected ≤ tau)
    (solution : Y (augmentedResiduals (centreLift X selected)) = 0)
    (unique : ∃! z, normalNorm z ≤ tau ∧ Y (augmentedResiduals (centreLift X z)) = 0) :
    selected = 0 ∧ centreLift X selected = fourier := by
  have inside : normalNorm 0 ≤ tau := by simpa [normalNorm] using htau
  have hzero : Y (augmentedResiduals (centreLift X 0)) = 0 := by
    rw [centreLift_zero, fourier_residual_vector, map_zero]
  have hz : selected = 0 := unique.unique ⟨hs, solution⟩ ⟨inside, hzero⟩
  exact ⟨hz, by rw [hz, centreLift_zero]⟩

#print axioms fourier_satisfies_centreEquations
#print axioms unique_wholeball_origin
#print axioms forced_completion
#print axioms affine_reordering

open Lean in
run_cmd do
  for n in #[``fourier_row_gram, ``side_moments, ``vertical_moments, ``signature_B, ``forced_completion, ``affine_reordering, ``unique_wholeball_origin] do
    for a in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "{n} imports {a}"

end Qatlib.MUB.FourierAnchorOrigin
