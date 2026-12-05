module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasPhysicalHessianVariation
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasHigherVariation
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasProjectedPredictor
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.GCongr
import Lean.Util.CollectAxioms

/-!
# Uniform projected Gram derivative estimates in the actual first-center normal coordinates
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open Matrix Metric
namespace QatlibOpenQuestions.MUB6.SeedAtlas.HigherJets
open QatlibOpenQuestions.MUB6.SeedSide
open Center.Seed0 StoredJacobian GramVariation ProjectedPredictor
open ForcedCompletion.Seed0 (actualH)
open NormalGram.Seed0 (length canonicalLeft)
open ExactCenterGram (normalJac pack pack_length physical_inverse_norm)
open MatchedPhaseError (flatten)

noncomputable def packLinear : (P → ℂ) →ₗ[ℝ] (Fin 30 → ℝ) where
  toFun := pack
  map_add' x y := by ext i; by_cases e : isImag i = true <;> simp [pack,e]
  map_smul' t x := by ext i; by_cases e : isImag i = true <;> simp [pack,e]

noncomputable def project (W : Matrix (Fin 21) (Fin 30) ℝ) : (P → ℂ) →ₗ[ℝ] Normal :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 21 => ℝ)).symm.toLinearEquiv.toLinearMap).comp
    (W.mulVecLin.comp packLinear)

theorem norm_project (W : Matrix (Fin 21) (Fin 30) ℝ) (g : P → ℂ) :
    ‖project W g‖ = length (W *ᵥ pack g) := by
  change ‖project W g‖ = Real.sqrt (∑ i,(project W g i)^2)
  rw [← EuclideanSpace.real_norm_sq_eq (project W g),Real.sqrt_sq (norm_nonneg _)]

noncomputable def tailNorm : List Phase → ℝ
  | [] => 1
  | v::vs => ‖flatten v‖*tailNorm vs

private theorem tail_nonnegative (vs : List Phase) : 0 ≤ tailNorm vs := by
  induction vs with
  | nil => exact zero_le_one
  | cons x xs ih => exact mul_nonneg (norm_nonneg _) ih

private theorem tail_sq (vs : List Phase) : (tailNorm vs)^2=tailEnergy vs := by
  induction vs with
  | nil => simp [tailNorm,tailEnergy]
  | cons x xs ih => rw [tailNorm,tailEnergy,mul_pow,HessianWeights.flat_energy,ih]

/-- For every set of unit-bounded complex phasors including the instantaneous phase of a
quadratic predictor, the physical left inverse contracts mixed derivatives with constants
6, 8, 12 and 16 at orders two through five. -/
theorem mixed_operator (h v : Space)
    (hh : h ∈ closedBall (rationalPoint horizontalCenter) Center.Seed0.horizontal.ε)
    (hv : v ∈ closedBall (rationalPoint verticalCenter) Center.Seed0.vertical.ε)
    (z : P → Fin 6 → ℂ) (hz : ∀ i k, ‖z i k‖ ≤ 1) (A B : Phase) (vs : List Phase)
    (c : ℝ) (hc : 0 ≤ c) (horder : (8/5:ℝ)^2 * (12*2^vs.length) ≤ c^2) :
    ‖project (canonicalLeft (normalJac (actualH h v))) (mixed z A B vs)‖ ≤
      c*‖flatten A‖*‖flatten B‖*tailNorm vs := by
  rw [norm_project]
  apply (physical_inverse_norm h v hh hv _).trans
  rw [pack_length]
  apply (sq_le_sq₀ (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
    (mul_nonneg (mul_nonneg (mul_nonneg hc (norm_nonneg _)) (norm_nonneg _)) (tail_nonnegative _))).mp
  simp only [mul_pow,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),HessianWeights.flat_energy,tail_sq]
  have b := mixed_bound z 1 zero_le_one hz A B vs
  simp only [one_pow,mul_one] at b
  calc
    _ ≤ (8/5:ℝ)^2*(12*2^vs.length*energy A*energy B*tailEnergy vs) := mul_le_mul_of_nonneg_left b (sq_nonneg _)
    _ = ((8/5:ℝ)^2*(12*2^vs.length))*energy A*energy B*tailEnergy vs := by ring
    _ ≤ c^2*energy A*energy B*tailEnergy vs := by
      have nt : 0 ≤ tailEnergy vs := by rw [← tail_sq]; exact sq_nonneg _
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right horder (energy_nonneg A)) (energy_nonneg B)) nt

#print axioms mixed_operator
run_cmd do
  for ax in ← Lean.collectAxioms ``mixed_operator do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "{ax}"

end QatlibOpenQuestions.MUB6.SeedAtlas.HigherJets
