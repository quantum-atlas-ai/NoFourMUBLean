module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasExactCenterGram
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasNormalInverseBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Binding the first exact completed center to the original rectangular Jacobian box
oq_supports: mub6
-/

@[expose] public section

open Matrix Metric

namespace QatlibOpenQuestions.MUB6.SeedAtlas.ExactCenterGram

open QatlibOpenQuestions.MUB6.SeedSide
open Orientation Center Center.Seed0 NormalGram NormalBasis StoredJacobian
open ForcedCompletion.Seed0 (centerBox actualH all_entries)

def frozenQ : Matrix N N ℚ := Matrix.of fun i j => (numerator i j:ℚ)/(denominator:ℚ)

private theorem cast_frozen : lift frozenQ = frozen := by
  ext i j
  simp [lift,frozenQ,frozen,Matrix.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

private theorem tight_weight_test : ∀ i k, |(rawBox i k).m-coeff0 i k| + (rawBox i k).r ≤ 1/32768 := by
  decide +kernel

private theorem col_size : ∀ j, (∑ k, |frozenQ k j|)≤11 := by decide +kernel

private def storedRef : Matrix K N ℚ := Matrix.of StoredJacobian.Seed0.reference

private theorem reference_matching : ∀ i j,
    |NormalGram.Seed0.reference i j-(storedRef*frozenQ) i j|≤1/4096 := by
  decide +kernel

private theorem tight_weights (h : H6) (hv : ∀ i j, (centerBox (1/2^18) i j).Mem (h i j)) :
    ∀ i k, |(coeff0 i k:ℝ)-weighted h i k| ≤ 1/32768 := by
  intro i k
  have m : (rawBox i k).Mem (weighted h i k) :=
    component_mem _ (CBox.mul_mem (hv _ k) (CBox.conj_mem (hv _ k)))
  have row := (Rat.cast_le (K:=ℝ)).mpr (tight_weight_test i k)
  push_cast at row
  change |weighted h i k-((rawBox i k).m:ℝ)| ≤ ((rawBox i k).r:ℝ) at m
  have d := abs_sub_le (weighted h i k) ((rawBox i k).m:ℝ) (coeff0 i k:ℝ)
  rw [abs_sub_comm]
  linarith only [m,row,d]

theorem in_source_jacobian_box (h : H6) (hv : ∀ i j, (centerBox (1/2^18) i j).Mem (h i j)) :
    ∀ i j, |lift NormalGram.Seed0.reference i j - normalJac h i j|≤1/256 := by
  let m := lift storedRef
  have miss (i j) : |m i j-bareJac h i j|≤1/8192 := by
    change |(StoredJacobian.Seed0.reference i j:ℝ)-linearGram (weighted h) i j|≤1/8192
    rw [StoredJacobian.Seed0.reference_ok,linear_cast]
    have b := linearGram_lipschitz _ _ (1/32768) (tight_weights h hv) i j
    simp only [coeff0] at b
    exact b.trans (by norm_num)
  have col (j : N) : (∑ k, |frozen k j|)≤11 := by
    rw [←cast_frozen]
    change (∑ k, |(frozenQ k j:ℝ)|) ≤ 11
    have q := (Rat.cast_le (K:=ℝ)).mpr (col_size j)
    simpa only [Rat.cast_sum,Rat.cast_abs,Rat.cast_ofNat] using q
  have src (i : K) (j : N) : |lift NormalGram.Seed0.reference i j-(m*frozen) i j|≤1/4096 := by
    have q := (Rat.cast_le (K:=ℝ)).mpr (reference_matching i j)
    have product : lift (storedRef*frozenQ) = m*lift frozenQ := by
      ext k l
      change ((storedRef*frozenQ) k l:ℝ) = ∑ t, (storedRef k t:ℝ)*(frozenQ t l:ℝ)
      simp only [Matrix.mul_apply,Rat.cast_sum,Rat.cast_mul]
    rw [←cast_frozen,←product]
    change |(NormalGram.Seed0.reference i j:ℝ)-((storedRef*frozenQ) i j:ℝ)| ≤ 1/4096
    simpa only [Rat.cast_abs,Rat.cast_sub,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using q
  intro i j
  have p : |(m*frozen) i j-normalJac h i j|≤11/8192 := by
    change |(m*frozen) i j-(bareJac h*frozen) i j|≤11/8192
    rw [←Matrix.sub_apply,←Matrix.sub_mul,Matrix.mul_apply]
    calc
      _ ≤ ∑ k, |(m-bareJac h) i k*frozen k j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k, (1/8192)*|frozen k j| := Finset.sum_le_sum fun k _ => by
        rw [abs_mul,Matrix.sub_apply]
        exact mul_le_mul_of_nonneg_right (miss i k) (abs_nonneg _)
      _ = _ := (Finset.mul_sum ..).symm
      _ ≤ _ := by linarith only [col j]
  have t := abs_sub_le (lift NormalGram.Seed0.reference i j) ((m*frozen) i j) (normalJac h i j)
  linarith only [src i j,p,t]

/-- A quantitative bound on the genuine W=(AᵀA)⁻¹Aᵀ at every specified first-center completion. -/
theorem physical_inverse_norm (h v : Space) (hh : h∈closedBall (rationalPoint horizontalCenter) horizontal.ε)
    (hv : v∈closedBall (rationalPoint verticalCenter) vertical.ε) (y : K→ℝ) :
    NormalGram.Seed0.length (NormalGram.Seed0.canonicalLeft (normalJac (actualH h v))*ᵥy) ≤
      (8/5)*NormalGram.Seed0.length y :=
  NormalGram.Seed0.inverse_norm _ (in_source_jacobian_box _ (all_entries h v hh hv)) y

end QatlibOpenQuestions.MUB6.SeedAtlas.ExactCenterGram
