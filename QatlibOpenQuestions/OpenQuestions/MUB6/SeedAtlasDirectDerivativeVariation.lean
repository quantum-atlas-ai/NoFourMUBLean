module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasDirectPhaseVariation
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasHessianWeights
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasProjectedVariation

/-!
# The 28/5 bound for the actual first seed's frozen complex weights and normal inverse
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open Matrix
namespace QatlibOpenQuestions.MUB6.SeedAtlas.DirectDifference
open StoredJacobian GramVariation

theorem squared_derivative_difference {z : P → Fin 6 → ℂ} (hz : ∀ p k, ‖z p k‖≤1001/1000)
    (a u : Phase) :
    (∑ p, ‖rowDerivative z a u p-rowDerivative z 0 u p‖^2) ≤
      (7/2)^2*energy a*energy u := by
  have hv (p k) : ‖differenceWeight z a p k‖≤1001/1000 := by
    rw [differenceWeight,norm_mul,norm_neg]
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_dividedPhase _)).trans (hz p k)
  simp only [raw_difference]
  exact HessianWeights.second_bound hv a u

open Metric
open QatlibOpenQuestions.MUB6.SeedSide
open Center.Seed0
open ForcedCompletion.Seed0 (actualH)
open ExactCenterGram (pack pack_length normalJac)
open NormalGram.Seed0 (length canonicalLeft)

/-- The original left inverse and the original center products give the constant 28/5
on arbitrary raw phase increments and arbitrary physical normal directions. -/
theorem physical_packed_difference (h v : Space)
    (hh : h ∈ closedBall (rationalPoint horizontalCenter) Center.Seed0.horizontal.ε)
    (hv : v ∈ closedBall (rationalPoint verticalCenter) Center.Seed0.vertical.ε)
    (a u : Phase) :
    let z (p : P) (k : Fin 6) := actualH h v (rows p).1 k * star (actualH h v (rows p).2 k)
    length (canonicalLeft (normalJac (actualH h v)) *ᵥ
      pack (fun p => rowDerivative z a u p-rowDerivative z 0 u p)) ≤ (28/5:ℝ)*Real.sqrt (energy a)*Real.sqrt (energy u) := by
  let z (p : P) (k : Fin 6) := actualH h v (rows p).1 k * star (actualH h v (rows p).2 k)
  have hz (p k) : ‖z p k‖ ≤ 1001/1000 := by
    simpa only [z,HessianWeights.physical,neg_mul,norm_neg] using HessianWeights.norm_physical h v hh hv p k
  let out (p : P) := rowDerivative z a u p-rowDerivative z 0 u p
  have b := ExactCenterGram.physical_inverse_norm h v hh hv (pack out)
  have q : length (pack out) ≤ (7/2:ℝ)*Real.sqrt (energy a)*Real.sqrt (energy u) := by
    rw [pack_length]
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))).mp
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),mul_pow,mul_pow,
      Real.sq_sqrt (energy_nonneg a),Real.sq_sqrt (energy_nonneg u)]
    exact squared_derivative_difference hz a u
  apply b.trans
  calc
    (8/5:ℝ)*length (pack out) ≤ (8/5)*((7/2)*Real.sqrt (energy a)*Real.sqrt (energy u)) :=
      mul_le_mul_of_nonneg_left q (by norm_num)
    _ = _ := by ring

end QatlibOpenQuestions.MUB6.SeedAtlas.DirectDifference
