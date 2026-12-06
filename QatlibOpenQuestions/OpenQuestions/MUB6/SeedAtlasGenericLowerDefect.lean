module
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasGenericInverseNorm
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Lean.Util.CollectAxioms
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open Matrix
namespace QatlibOpenQuestions.MUB6.SeedAtlas.NormalGram.GenericLowerDefect
open NormalGram (K N)
open NormalGram.Seed0

private theorem transpose_energy {m n : Type*} [Fintype m] [Fintype n]
    (a : Matrix m n ℝ) (y : m → ℝ) :
    (∑ j, ((aᵀ*ᵥy) j)^2) = y ⬝ᵥ ((a*aᵀ)*ᵥy) := by
  rw [← Matrix.mulVec_mulVec,←Matrix.dotProduct_transpose_mulVec a]
  simp [dotProduct,pow_two]

private theorem forward_energy (a : Matrix K N ℝ) (x : N → ℝ) :
    (∑ i, ((a*ᵥx) i)^2) = x ⬝ᵥ ((aᵀ*a)*ᵥx) := by
  simpa only [Matrix.transpose_transpose] using transpose_energy aᵀ x

/-- A rounded Gram factor with a checked uniform entry defect gives the
actual lower singular value bound. No positivity of the proposed factor
or numerical eigenvalue is assumed. -/
theorem expands_of_defect (a : Matrix K N ℝ) (f : Matrix N N ℝ) (s μ δ : ℝ)
    (hμ : 0 ≤ μ) (hδ : 0 ≤ δ)
    (entry : ∀ i j, |(aᵀ*a-f*fᵀ-s^2 • (1:Matrix N N ℝ)) i j| ≤ δ)
    (margin : μ^2+21*δ ≤ s^2) (x : N→ℝ) :
    μ*length x ≤ length (a*ᵥx) := by
  let defect : Matrix N N ℝ := aᵀ*a-f*fᵀ-s^2 • (1:Matrix N N ℝ)
  let S : ℝ := ∑ i, |x i|
  have row (i : N) : |(defect*ᵥx) i| ≤ δ*S := by
    change |∑ j, defect i j*x j| ≤ _
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (entry i j) (abs_nonneg _)
  have err : |x ⬝ᵥ (defect*ᵥx)| ≤ δ*S^2 := by
    calc
      _ ≤ ∑ i, |x i * (defect*ᵥx) i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, |x i| * (δ*S) := Finset.sum_le_sum fun i _ => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (row i) (abs_nonneg _)
      _ = S*(δ*S) := (Finset.sum_mul ..).symm
      _ = _ := by ring
  have lower := (abs_le.mp err).1
  have mean : S^2 ≤ 21*∑ i, (x i)^2 := by
    simpa only [S,one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_ofNat,mul_one,sq_abs] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : N => (1:ℝ)) (fun i => |x i|)
  have mean' : δ*S^2 ≤ (21*δ)*∑ i, (x i)^2 := by
    calc
      _ ≤ δ*(21*∑ i, (x i)^2) := mul_le_mul_of_nonneg_left mean hδ
      _ = _ := by ring
  have rem : x ⬝ᵥ (defect*ᵥx) =
      (∑ i, ((a*ᵥx) i)^2)-(∑ i, ((fᵀ*ᵥx) i)^2)-s^2*∑ i,(x i)^2 := by
    simp only [defect,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
      dotProduct_sub,dotProduct_smul,smul_eq_mul,←forward_energy,←transpose_energy]
    congr 2
    simp [dotProduct,pow_two]
  have pos : 0 ≤ ∑ i, ((fᵀ*ᵥx) i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have sx : 0 ≤ ∑ i,(x i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have spec := mul_le_mul_of_nonneg_right margin sx
  apply (sq_le_sq₀ (mul_nonneg hμ (length_nonneg _)) (length_nonneg _)).mp
  rw [mul_pow,square_length,square_length]
  change μ^2*(∑ i,(x i)^2) ≤ ∑ i,((a*ᵥx) i)^2
  linarith only [lower,mean',rem,pos,spec]

/-- Same canonical-inverse consumer as GenericInverseNorm.inverse_bound,
but the finite certificate may prove expansion directly. -/
theorem inverse_bound_of_expands (ref a : Matrix K N ℝ) (μ δ W : ℝ)
    (δ0 : 0 ≤ δ) (W0 : 0 ≤ W)
    (expand : ∀ x, μ*length x ≤ length (ref*ᵥx))
    (h : ∀ i j, |ref i j-a i j| ≤ δ) (unit : IsUnit (aᵀ*a).det)
    (prod : 1 ≤ W*(μ-26*δ)) (y : K→ℝ) :
    length (canonicalLeft a*ᵥy) ≤ W*length y := by
  let x := canonicalLeft a*ᵥy
  have e : ref*ᵥx = a*ᵥx + (ref-a)*ᵥx := by rw [Matrix.sub_mulVec]; abel
  have t := length_add (a*ᵥx) ((ref-a)*ᵥx)
  rw [← e] at t
  have expands : (μ-26*δ)*length x ≤ length (a*ᵥx) := by
    linarith only [expand x,GenericInverseNorm.perturbation ref a δ δ0 h x,t]
  have proj := (projected_and_residual a unit y).1
  change length (a*ᵥx) ≤ length y at proj
  calc
    _ = 1*length x := by simp [x]
    _ ≤ (W*(μ-26*δ))*length x := mul_le_mul_of_nonneg_right prod (length_nonneg _)
    _ = W*((μ-26*δ)*length x) := by ring
    _ ≤ W*length y := mul_le_mul_of_nonneg_left (expands.trans proj) W0

#print axioms expands_of_defect
#print axioms inverse_bound_of_expands
run_cmd do
  for n in [``expands_of_defect,``inverse_bound_of_expands] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "unexpected axiom {a}"
end QatlibOpenQuestions.MUB6.SeedAtlas.NormalGram.GenericLowerDefect
