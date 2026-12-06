module
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasNormalInverseBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open Matrix
namespace QatlibOpenQuestions.MUB6.SeedAtlas.NormalGram.GenericInverseNorm
open NormalGram.Seed0

private theorem energy_dot {n : Type*} [Fintype n] (v : n → ℝ) : energy v=v ⬝ᵥ v := by
  simp [energy,dotProduct,pow_two]

private theorem trans_pair {m n : Type*} [Fintype n] [Fintype m] (a : Matrix m n ℝ) (x : n → ℝ) (y : m → ℝ) :
    (a *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (aᵀ *ᵥ y) := by
  simp only [Matrix.mulVec,dotProduct,Matrix.transpose_apply,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem gram_expands (m : Matrix K N ℝ) (μ : ℝ) (hμ : 0 ≤ μ)
    (pos : (mᵀ*m-μ^2 • (1 : Matrix N N ℝ)).PosSemidef) (x : N → ℝ) :
    μ*length x ≤ length (m*ᵥ x) := by
  have h := pos.dotProduct_mulVec_nonneg x
  have eq : energy (m*ᵥx) = x ⬝ᵥ ((mᵀ*m)*ᵥx) := by
    rw [energy_dot,trans_pair,Matrix.mulVec_mulVec]
  simp only [star_trivial,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
    dotProduct_sub,dotProduct_smul,smul_eq_mul] at h
  change 0 ≤ x ⬝ᵥ ((mᵀ*m)*ᵥx) - μ^2*(x ⬝ᵥ x) at h
  rw [← eq,← energy_dot] at h
  apply (sq_le_sq₀ (mul_nonneg hμ (length_nonneg _)) (length_nonneg _)).mp
  rw [mul_pow,square_length,square_length]
  linarith only [h]

theorem perturbation (ref a : Matrix K N ℝ) (δ : ℝ) (δ0 : 0 ≤ δ)
    (h : ∀ i j, |ref i j-a i j| ≤ δ) (x : N→ℝ) :
    length ((ref-a)*ᵥx) ≤ (26*δ)*length x := by
  let e := ref-a
  have row (i : K) : ((e*ᵥ x) i)^2 ≤ (21*δ^2)*energy x := by
    have c := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (e i) x
    apply c.trans
    apply mul_le_mul_of_nonneg_right _ (energy_nonneg x)
    calc
      _ ≤ ∑ _ : N, δ^2 := Finset.sum_le_sum fun j _ => by
        apply (sq_le_sq).mpr
        rw [abs_of_nonneg δ0]
        simpa only [e,Matrix.sub_apply] using h i j
      _ = _ := by norm_num
  have hs : energy (e*ᵥx) ≤ 30*((21*δ^2)*energy x) := by
    calc
      _ ≤ ∑ _ : K, ((21:ℝ)*δ^2)*energy x := Finset.sum_le_sum fun i _ => row i
      _ = _ := by simp [K]
  apply (sq_le_sq₀ (length_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) δ0) (length_nonneg _))).mp
  rw [square_length,mul_pow,square_length]
  nlinarith only [hs,mul_nonneg (sq_nonneg δ) (energy_nonneg x)]


theorem inverse_bound (ref a : Matrix K N ℝ) (μ δ W : ℝ)
    (hμ : 0 ≤ μ) (δ0 : 0 ≤ δ) (W0 : 0 ≤ W)
    (pos : (refᵀ*ref-μ^2 • (1 : Matrix N N ℝ)).PosSemidef)
    (h : ∀ i j, |ref i j-a i j| ≤ δ) (unit : IsUnit (aᵀ*a).det)
    (product : 1 ≤ W*(μ-26*δ)) (y : K→ℝ) :
    length (canonicalLeft a*ᵥy) ≤ W*length y := by
  let x := canonicalLeft a*ᵥy
  have e : ref*ᵥx = a*ᵥx + (ref-a)*ᵥx := by rw [Matrix.sub_mulVec]; abel
  have t := length_add (a*ᵥx) ((ref-a)*ᵥx)
  rw [← e] at t
  have expands : (μ-26*δ)*length x ≤ length (a*ᵥx) := by
    linarith only [gram_expands ref μ hμ pos x,perturbation ref a δ δ0 h x,t]
  have proj := (projected_and_residual a unit y).1
  change length (a*ᵥx) ≤ length y at proj
  calc
    _ = 1*length x := by simp [x]
    _ ≤ (W*(μ-26*δ))*length x := mul_le_mul_of_nonneg_right product (length_nonneg _)
    _ = W*((μ-26*δ)*length x) := by ring
    _ ≤ W*length y := mul_le_mul_of_nonneg_left (expands.trans proj) W0

#print axioms inverse_bound
run_cmd do
  for ax in ← Lean.collectAxioms ``inverse_bound do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end QatlibOpenQuestions.MUB6.SeedAtlas.NormalGram.GenericInverseNorm
