module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Normed.Lp.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Subspace
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Logic.Equiv.Fin.Basic
public import Lean.Elab.Tactic.Omega

@[expose] public section

set_option autoImplicit false

open scoped Matrix

namespace QatlibDev.OpenQuestions.MUB6

/-- An actual inverse frame and orthonormal kernel frame give the
complementary projector by a square block inverse identity. -/
theorem column_frame_kernel_complement_of_certificates
    (M G K : Matrix (Fin 4) (Fin 2) ℂ)
    (hG : G = M * (Mᴴ * M)⁻¹)
    (hMG : Mᴴ * G = (1 : Matrix (Fin 2) (Fin 2) ℂ))
    (hKK : Kᴴ * K = (1 : Matrix (Fin 2) (Fin 2) ℂ))
    (hMK : Mᴴ * K = 0) :
    G * Mᴴ = (1 : Matrix (Fin 4) (Fin 4) ℂ) - K * Kᴴ := by
  have hKM : Kᴴ * M = 0 := by
    have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => Aᴴ) hMK
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_zero] using h
  have hKG : Kᴴ * G = 0 := by
    rw [hG, ← Matrix.mul_assoc, hKM, Matrix.zero_mul]
  have hYX : Matrix.fromRows Mᴴ Kᴴ * Matrix.fromCols G K =
      (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) := by
    rw [Matrix.fromRows_mul_fromCols, hMG, hMK, hKG, hKK,
      Matrix.fromBlocks_one]
  have hXY := (Matrix.fromCols_mul_fromRows_eq_one_comm
    (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4).symm G K Mᴴ Kᴴ).mpr hYX
  rw [Matrix.fromCols_mul_fromRows] at hXY
  exact eq_sub_iff_add_eq.mpr hXY

/-- Every actual full-rank complex four-by-two column frame has an
orthonormal kernel frame and the corresponding complementary projector. -/
theorem column_frame_kernel_complement_exists
    (M : Matrix (Fin 4) (Fin 2) ℂ)
    (hUnit : IsUnit (Mᴴ * M).det) :
    ∃ K : Matrix (Fin 4) (Fin 2) ℂ,
      Kᴴ * K = (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      Mᴴ * K = 0 ∧
      (M * (Mᴴ * M)⁻¹) * Mᴴ =
        (1 : Matrix (Fin 4) (Fin 4) ℂ) - K * Kᴴ := by
  classical
  let G : Matrix (Fin 4) (Fin 2) ℂ := M * (Mᴴ * M)⁻¹
  have hMG : Mᴴ * G = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    dsimp only [G]
    rw [← Matrix.mul_assoc]
    exact Matrix.mul_nonsing_inv (Mᴴ * M) hUnit
  let f : EuclideanSpace ℂ (Fin 4) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    Matrix.toLpLin 2 2 Mᴴ
  let g : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 4) :=
    Matrix.toLpLin 2 2 G
  have hComp : f ∘ₗ g = LinearMap.id := by
    dsimp only [f, g]
    rw [← Matrix.toLpLin_mul_same, hMG, Matrix.toLpLin_one]
  have hSurj : Function.Surjective f := by
    intro y
    refine ⟨g y, ?_⟩
    have h := congrArg
      (fun L : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) => L y)
      hComp
    simpa only [LinearMap.comp_apply, LinearMap.id_apply] using h
  have hRange : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr hSurj
  let N : Submodule ℂ (EuclideanSpace ℂ (Fin 4)) := LinearMap.ker f
  have hDim : Module.finrank ℂ N = 2 := by
    have h := LinearMap.finrank_range_add_finrank_ker f
    rw [hRange, finrank_top] at h
    simp only [finrank_euclideanSpace_fin] at h
    change Module.finrank ℂ (LinearMap.ker f) = 2
    omega
  let e : OrthonormalBasis (Fin 2) ℂ N :=
    (stdOrthonormalBasis ℂ N).reindex (finCongr hDim)
  let K : Matrix (Fin 4) (Fin 2) ℂ :=
    fun i j => (e j : EuclideanSpace ℂ (Fin 4)) i
  have hCol (j : Fin 2) :
      WithLp.toLp 2 (Kᵀ j) = (e j : EuclideanSpace ℂ (Fin 4)) := by
    apply PiLp.ext
    intro i
    rfl
  have hKK : Kᴴ * K = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    rw [← inner_matrix_col_col K K i j, hCol i, hCol j,
      ← Submodule.coe_inner]
    simpa only [Matrix.one_apply] using e.inner_eq_ite i j
  have hColumnKernel (j : Fin 2) : Mᴴ *ᵥ Kᵀ j = 0 := by
    have hKernel : f (e j : EuclideanSpace ℂ (Fin 4)) = 0 :=
      LinearMap.mem_ker.mp (e j).property
    rw [← hCol j] at hKernel
    dsimp only [f] at hKernel
    rw [Matrix.toLpLin_apply] at hKernel
    exact (WithLp.toLp_eq_zero 2).mp hKernel
  have hMK : Mᴴ * K = 0 := by
    ext i j
    have h := congrArg (fun v : Fin 2 → ℂ => v i) (hColumnKernel j)
    exact h
  refine ⟨K, hKK, hMK, ?_⟩
  exact column_frame_kernel_complement_of_certificates M G K rfl hMG hKK hMK

end QatlibDev.OpenQuestions.MUB6
