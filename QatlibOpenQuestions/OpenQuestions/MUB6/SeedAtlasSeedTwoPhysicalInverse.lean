module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasExactCenterGram
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasGenericInverseNorm
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeedTwoReferenceLDL
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeedTwoCenterGauge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Lean.Util.CollectAxioms

/-!
# Binding the Seed 2 exact completed center to the original rectangular Jacobian box
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

open Matrix Metric

namespace QatlibOpenQuestions.MUB6.SeedAtlas.ExactCenterGram.Seed2

open QatlibOpenQuestions.MUB6.SeedSide
open Orientation Center Trig.Record0002 NormalGram NormalBasis StoredJacobian
open StoredJacobian.Seed2
open ForcedCompletion.Seed2 (centerBox actualH all_entries)

def rawBox (i : K) (k : Fin 6) : RBall :=
  coBox (isImag i) (centerBox (1/2^18) (rows (rowIndex i)).1 k *
    (centerBox (1/2^18) (rows (rowIndex i)).2 k).conj)

def coeff0 (i : K) (k : Fin 6) : ℚ := (angles (rowIndex i) k).coeff (isImag i)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
def frozenQ : Matrix N N ℚ := Matrix.of fun i j => (numerator i j:ℚ)/(denominator:ℚ)

private theorem cast_frozen : lift frozenQ = frozen := by
  ext i j
  simp [lift,frozenQ,frozen,Matrix.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

private theorem tight_weight_test : ∀ i k, |(rawBox i k).m-coeff0 i k| + (rawBox i k).r ≤ 1/32768 := by
  decide +kernel

private theorem col_size : ∀ j, (∑ k, |frozenQ k j|)≤11 := by decide +kernel

private def storedRef : Matrix K N ℚ := Matrix.of StoredJacobian.Seed2.reference

private theorem reference_matching : ∀ i j,
    |NormalGram.Seed2.reference i j-(storedRef*frozenQ) i j|≤1/4096 := by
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
    ∀ i j, |lift NormalGram.Seed2.reference i j - normalJac h i j|≤1/512 := by
  let m := lift storedRef
  have miss (i j) : |m i j-bareJac h i j|≤1/8192 := by
    change |(StoredJacobian.Seed2.reference i j:ℝ)-linearGram (weighted h) i j|≤1/8192
    rw [StoredJacobian.Seed2.reference_ok,linear_cast]
    have b := linearGram_lipschitz _ _ (1/32768) (tight_weights h hv) i j
    simp only [coeff0] at b
    exact b.trans (by norm_num)
  have col (j : N) : (∑ k, |frozen k j|)≤11 := by
    rw [←cast_frozen]
    change (∑ k, |(frozenQ k j:ℝ)|) ≤ 11
    have q := (Rat.cast_le (K:=ℝ)).mpr (col_size j)
    simpa only [Rat.cast_sum,Rat.cast_abs,Rat.cast_ofNat] using q
  have src (i : K) (j : N) : |lift NormalGram.Seed2.reference i j-(m*frozen) i j|≤1/4096 := by
    have q := (Rat.cast_le (K:=ℝ)).mpr (reference_matching i j)
    have product : lift (storedRef*frozenQ) = m*lift frozenQ := by
      ext k l
      change ((storedRef*frozenQ) k l:ℝ) = ∑ t, (storedRef k t:ℝ)*(frozenQ t l:ℝ)
      simp only [Matrix.mul_apply,Rat.cast_sum,Rat.cast_mul]
    rw [←cast_frozen,←product]
    change |(NormalGram.Seed2.reference i j:ℝ)-((storedRef*frozenQ) i j:ℝ)| ≤ 1/4096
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
  have t := abs_sub_le (lift NormalGram.Seed2.reference i j) ((m*frozen) i j) (normalJac h i j)
  linarith only [src i j,p,t]

/-- Actual completed matrix has the original genuine Gram inverse. -/
theorem physical_left (h v : Space)
    (hh : h∈closedBall (rationalPoint horizontalCenter) horizontal.ε)
    (hv : v∈closedBall (rationalPoint verticalCenter) vertical.ε) :
    NormalGram.Seed0.canonicalLeft (normalJac (actualH h v))*normalJac (actualH h v)=1 := by
  have box := in_source_jacobian_box _ (all_entries h v hh hv)
  exact (NormalGram.Seed2.enclosed_gram _ (fun i j => (box i j).trans (by norm_num))).2.2

theorem physical_inverse_norm (h v : Space)
    (hh : h∈closedBall (rationalPoint horizontalCenter) horizontal.ε)
    (hv : v∈closedBall (rationalPoint verticalCenter) vertical.ε) (y : K→ℝ) :
    NormalGram.Seed0.length (NormalGram.Seed0.canonicalLeft (normalJac (actualH h v))*ᵥy) ≤
      (7/4)*NormalGram.Seed0.length y := by
  let a := normalJac (actualH h v)
  have box := in_source_jacobian_box _ (all_entries h v hh hv)
  have unit : IsUnit (aᵀ*a).det := isUnit_iff_ne_zero.mpr
    (NormalGram.Seed2.enclosed_gram _ (fun i j => (box i j).trans (by norm_num))).2.1
  apply NormalGram.GenericInverseNorm.inverse_bound (lift NormalGram.Seed2.reference)
    a (5/8) (1/512) (7/4) (by norm_num) (by norm_num) (by norm_num) _ box unit (by norm_num) y
  rw [show (5/8:ℝ)^2 = 25/64 by norm_num]
  exact NormalGram.Seed2.reference_pos

#print axioms physical_left
#print axioms physical_inverse_norm
run_cmd do
  for decl in [``physical_left,``physical_inverse_norm] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end QatlibOpenQuestions.MUB6.SeedAtlas.ExactCenterGram.Seed2
