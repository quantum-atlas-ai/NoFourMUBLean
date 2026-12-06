module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasGenericQuadratic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# A Gram defect gives a Euclidean operator norm bound
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open Matrix
namespace QatlibOpenQuestions.MUB6.SeedAtlas.GenericSpectralDefect
open NormalGram.Seed0 (length square_length length_nonneg)

private theorem transpose_energy {n : ℕ} (a : Matrix (Fin 30) (Fin n) ℝ) (y : Fin 30 → ℝ) :
    (∑ j, ((aᵀ*ᵥy) j)^2) = y ⬝ᵥ ((a*aᵀ)*ᵥy) := by
  rw [← Matrix.mulVec_mulVec,←Matrix.dotProduct_transpose_mulVec a]
  simp [dotProduct,pow_two]

private theorem transpose_bound (A : Matrix (Fin 30) (Fin 64) ℝ)
    (F : Matrix (Fin 30) (Fin 30) ℝ) (s c δ : ℝ) (hδ : 0 ≤ δ)
    (entry : ∀ i j, |(A*Aᵀ+F*Fᵀ-s^2 • (1 : Matrix (Fin 30) (Fin 30) ℝ)) i j| ≤ δ)
    (spectral : s^2+30*δ ≤ c^2) (y : Fin 30 → ℝ) :
    (∑ j, ((Aᵀ*ᵥy) j)^2) ≤ c^2*∑ i, (y i)^2 := by
  let defect : Matrix (Fin 30) (Fin 30) ℝ :=
    A*Aᵀ+F*Fᵀ-s^2 • (1 : Matrix (Fin 30) (Fin 30) ℝ)
  let S : ℝ := ∑ i, |y i|
  have row (i : Fin 30) : |(defect*ᵥy) i| ≤ δ*S := by
    change |∑ j, defect i j*y j| ≤ _
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (entry i j) (abs_nonneg _)
  have err : y ⬝ᵥ (defect*ᵥy) ≤ δ*S^2 := by
    calc
      _ ≤ ∑ i, |y i*(defect*ᵥy) i| := Finset.sum_le_sum fun _ _ => le_abs_self _
      _ ≤ ∑ i, |y i| * (δ*S) := Finset.sum_le_sum fun i _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (row i) (abs_nonneg _)
      _ = S*(δ*S) := (Finset.sum_mul ..).symm
      _ = _ := by ring
  have mean : S^2 ≤ 30*∑ i, (y i)^2 := by
    simpa only [S,one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_ofNat,mul_one,sq_abs] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin 30 => (1:ℝ)) (fun i => |y i|)
  have mean' : δ*S^2 ≤ (30*δ)*∑ i, (y i)^2 := by
    calc
      δ*S^2 ≤ δ*(30*∑ i, (y i)^2) := mul_le_mul_of_nonneg_left mean hδ
      _ = _ := by ring
  have rem : y ⬝ᵥ (defect*ᵥy) =
      (∑ k, ((Aᵀ*ᵥy) k)^2)+(∑ k, ((Fᵀ*ᵥy) k)^2)-s^2*∑ i,(y i)^2 := by
    simp only [defect,Matrix.sub_mulVec,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
      dotProduct_sub,dotProduct_add,dotProduct_smul,smul_eq_mul,transpose_energy]
    congr 2
    simp [dotProduct,pow_two]
  have pos : 0 ≤ ∑ k, ((Fᵀ*ᵥy) k)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have sy : 0 ≤ ∑ i, (y i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have spectral' := mul_le_mul_of_nonneg_right spectral sy
  linarith only [err,mean',rem,pos,spectral']

theorem spectral_operator (A : Matrix (Fin 30) (Fin 64) ℝ)
    (F : Matrix (Fin 30) (Fin 30) ℝ) (s c δ : ℝ) (_hs : 0 ≤ s) (hc : 0 ≤ c) (hδ : 0 ≤ δ)
    (entry : ∀ i j, |(A*Aᵀ+F*Fᵀ-s^2 • (1 : Matrix (Fin 30) (Fin 30) ℝ)) i j| ≤ δ)
    (spectral : s^2+30*δ ≤ c^2) (x : Fin 64 → ℝ) :
    length (A*ᵥx) ≤ c*length x := by
  let y : Fin 30 → ℝ := A*ᵥx
  have e : (∑ i, (y i)^2) = (Aᵀ*ᵥy) ⬝ᵥ x := by
    rw [dotProduct_comm (Aᵀ*ᵥy),Matrix.dotProduct_transpose_mulVec]
    change (∑ i, (y i)^2) = ∑ i,y i*(A*ᵥx) i
    simp only [show A*ᵥx=y from rfl,pow_two]
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (Aᵀ*ᵥy) x
  change ((Aᵀ*ᵥy) ⬝ᵥ x)^2 ≤ _ at cs
  rw [← e] at cs
  have sy : 0 ≤ ∑ i, (y i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have sx : 0 ≤ ∑ j, (x j)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply (sq_le_sq₀ (length_nonneg _) (mul_nonneg hc (length_nonneg _))).mp
  rw [mul_pow,square_length,square_length]
  change (∑ i, (y i)^2) ≤ c^2*∑ k,(x k)^2
  rcases sy.eq_or_lt with h|h
  · rw [← h]
    exact mul_nonneg (sq_nonneg c) sx
  · have g := cs.trans (mul_le_mul_of_nonneg_right
      (transpose_bound A F s c δ hδ entry spectral y) sx)
    exact (le_of_mul_le_mul_left (a := ∑ i, (y i)^2) (by nlinarith only [g]) h)

#print axioms spectral_operator
run_cmd do
  for ax in ← Lean.collectAxioms ``spectral_operator do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "{ax}"

end QatlibOpenQuestions.MUB6.SeedAtlas.GenericSpectralDefect
