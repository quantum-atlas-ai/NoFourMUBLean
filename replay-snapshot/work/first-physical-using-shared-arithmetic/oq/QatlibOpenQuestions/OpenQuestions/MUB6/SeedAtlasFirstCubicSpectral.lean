module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFirstCubicOperator
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFirstCubicSpectralData
import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# The source cubic predictor proposal has Euclidean operator norm at most three
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open Matrix
namespace QatlibOpenQuestions.MUB6.SeedAtlas.FirstCubicData

private noncomputable def scaled {n : ℕ} (a : Matrix (Fin 21) (Fin n) ℤ) : Matrix (Fin 21) (Fin n) ℝ :=
  fun i j => (a i j:ℝ)/(scale:ℝ)

private noncomputable def defect : Matrix (Fin 21) (Fin 21) ℝ :=
  scaled numerator*(scaled numerator)ᵀ + scaled factor*(scaled factor)ᵀ -
    (191/64:ℝ)^2 • (1 : Matrix (Fin 21) (Fin 21) ℝ)

private theorem dot_scaled {n : ℕ} (a : Matrix (Fin 21) (Fin n) ℤ) (i j : Fin 21) :
    (scaled a*(scaled a)ᵀ) i j = ((∑ k, a i k*a j k:ℤ):ℝ)/(scale:ℝ)^2 := by
  change (∑ k, ((a i k:ℝ)/scale)*((a j k:ℝ)/scale))=_
  simp only [Int.cast_sum,Int.cast_mul,Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ => by ring

private theorem error_entry (i j : Fin 21) : |defect i j| ≤ 1/10000 := by
  have sc : (0:ℝ)<(scale:ℝ)^2 := by norm_num [scale]
  have bound : (|(gramDefect i j:ℝ)|) ≤ 100*(scale:ℝ) := by exact_mod_cast spectral_defect i j
  have eq : defect i j = (gramDefect i j:ℝ)/(scale:ℝ)^2 := by
    simp only [defect,Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
      Matrix.one_apply,dot_scaled,gramDefect,Int.cast_sub,Int.cast_add]
    by_cases ij : i=j <;> simp [ij,spectralCenter,scale] <;> ring
  rw [eq,abs_div,abs_of_pos sc]
  apply (div_le_iff₀ sc).mpr
  exact bound.trans (by norm_num [scale])

private theorem transpose_energy {n : ℕ} (a : Matrix (Fin 21) (Fin n) ℝ) (y : Fin 21 → ℝ) :
    (∑ j, ((aᵀ*ᵥy) j)^2) = y ⬝ᵥ ((a*aᵀ)*ᵥy) := by
  rw [← Matrix.mulVec_mulVec,←Matrix.dotProduct_transpose_mulVec a]
  simp [dotProduct,pow_two]

private theorem transpose_bound (y : Fin 21 → ℝ) :
    (∑ j, (((scaled numerator)ᵀ*ᵥy) j)^2) ≤ 9*∑ i, (y i)^2 := by
  let S : ℝ := ∑ i, |y i|
  have row (i : Fin 21) : |(defect*ᵥy) i| ≤ (1/10000:ℝ)*S := by
    change |∑ j, defect i j*y j| ≤ _
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (error_entry i j) (abs_nonneg _)
  have err : y ⬝ᵥ (defect*ᵥy) ≤ (1/10000:ℝ)*S^2 := by
    calc
      _ ≤ ∑ i, |y i*(defect*ᵥy) i| := Finset.sum_le_sum fun _ _ => le_abs_self _
      _ ≤ ∑ i, |y i| *((1/10000:ℝ)*S) := Finset.sum_le_sum fun i _ => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (row i) (abs_nonneg _)
      _ = S*((1/10000:ℝ)*S) := (Finset.sum_mul ..).symm
      _ = _ := by ring
  have mean : S^2 ≤ 21*∑ i, (y i)^2 := by
    simpa only [S,one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_ofNat,mul_one,sq_abs] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin 21 => (1:ℝ)) (fun i => |y i|)
  have rem : y ⬝ᵥ (defect*ᵥy) =
      (∑ k, (((scaled numerator)ᵀ*ᵥy) k)^2)+(∑ k, (((scaled factor)ᵀ*ᵥy) k)^2)-
      (191/64:ℝ)^2*∑ i,(y i)^2 := by
    simp only [defect,Matrix.sub_mulVec,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
      dotProduct_sub,dotProduct_add,dotProduct_smul,smul_eq_mul,transpose_energy]
    congr 2
    simp [dotProduct,pow_two]
  have pos : 0 ≤ ∑ k, (((scaled factor)ᵀ*ᵥy) k)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have sy : 0 ≤ ∑ i, (y i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith only [err,mean,rem,pos,sy]

theorem spectral_operator (x : EuclideanSpace ℝ (Fin 64)) : ‖action x‖ ≤ 3*‖x‖ := by
  let C := scaled numerator
  let y : Fin 21 → ℝ := fun i => action x i
  have e : (∑ i, (y i)^2) = (Cᵀ*ᵥy) ⬝ᵥ (fun j => x j) := by
    rw [dotProduct_comm (Cᵀ*ᵥy),Matrix.dotProduct_transpose_mulVec]
    change (∑ i, (y i)^2) = ∑ i,y i*(C*ᵥ(fun j => x j)) i
    simp only [show C*ᵥ(fun j => x j)=y from rfl,pow_two]
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (Cᵀ*ᵥy) (fun j => x j)
  change ((Cᵀ*ᵥy) ⬝ᵥ (fun j => x j))^2 ≤ _ at cs
  rw [← e] at cs
  have sy : 0 ≤ ∑ i, (y i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have sx : 0 ≤ ∑ j, (x j)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))).mp
  rw [EuclideanSpace.real_norm_sq_eq,mul_pow,EuclideanSpace.real_norm_sq_eq]
  change (∑ i, (y i)^2) ≤ (3:ℝ)^2*∑ k,(x k)^2
  rcases sy.eq_or_lt with h|h
  · rw [← h]; positivity
  · have g := cs.trans (mul_le_mul_of_nonneg_right (transpose_bound y) sx)
    exact (le_of_mul_le_mul_left (a := ∑ i, (y i)^2) (by nlinarith only [g]) h)

#print axioms spectral_operator
run_cmd do
  for ax in ← Lean.collectAxioms ``spectral_operator do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "{ax}"

end QatlibOpenQuestions.MUB6.SeedAtlas.FirstCubicData
