import MUB6Joint.Seed3FineJacobian
import MUB6Joint.FineInverseResidual
import MUB6Joint.FineMatrixNorm
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeed0003PhysicalJacobian
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Matrix Metric
namespace QatlibOpenQuestions.MUB6.SeedAtlas.ExactCenterGram.Seed3.Fine
open QatlibOpenQuestions.MUB6.SeedSide
open NormalGram (K N lift)
open NormalGram.Seed0 (Op canonicalLeft length length_nonneg)
open NormalGram.FineMatrix
open Center Trig Trig.Record0003
open ForcedCompletion.Seed3 (actualH all_entries)
open ExactCenterGram.Seed3.JacobianMass (physical_box true_inverse_norm)

noncomputable def A0 : Matrix K N ℝ := lift ref
noncomputable def W0 : Matrix N K ℝ := lift wRef
private theorem a_entry (i : K) (j : N) : A0 i j=(aNum i j:ℝ)/2^50 := by
  simp [A0,lift,ref]
private theorem w_entry (i : N) (j : K) : W0 i j=(wNum i j:ℝ)/2^50 := by
  simp [W0,lift,wRef]

theorem a_max : ∀ i j, |aNum i j|≤2*(2:ℤ)^50 := by
  intro i; fin_cases i <;> decide +kernel
theorem w_max : ∀ i j, |wNum i j|≤(2:ℤ)^49 := by
  intro i; fin_cases i <;> decide +kernel

theorem a0_op : Op A0 52 := by
  apply of_entries A0 2 52 (by norm_num) (by norm_num) _ (by norm_num [K,N])
  intro i j
  rw [a_entry,abs_div,abs_of_pos (by positivity : (0:ℝ)<(2:ℝ)^50)]
  apply (div_le_iff₀ (by positivity : 0<(2:ℝ)^50)).mpr
  exact_mod_cast a_max i j
theorem w0_op : Op W0 13 := by
  apply of_entries W0 (1/2) 13 (by norm_num) (by norm_num) _ (by norm_num [K,N])
  intro i j
  rw [w_entry,abs_div,abs_of_pos (by positivity : (0:ℝ)<(2:ℝ)^50)]
  apply (div_le_iff₀ (by positivity : 0<(2:ℝ)^50)).mpr
  have t : |(wNum i j:ℝ)|≤(2:ℝ)^49 := by exact_mod_cast w_max i j
  exact t.trans (by norm_num)

private theorem gram_entry (i j : N) : (A0ᵀ*A0) i j =
    ((∑ k : K, aNum k i*aNum k j:ℤ):ℝ)/((2:ℝ)^100) := by
  simp only [Matrix.mul_apply,Matrix.transpose_apply,a_entry,Int.cast_sum,Int.cast_mul,Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ => by ring

private theorem normal_eq (i : N) (j : K) :
    (A0ᵀ-(A0ᵀ*A0)*W0) i j = (normalResidualNum i j:ℝ)/((2:ℝ)^150) := by
  rw [Matrix.sub_apply,Matrix.transpose_apply,a_entry,Matrix.mul_apply]
  have prod : (∑ k : N, (A0ᵀ*A0) i k * W0 k j) =
      (∑ k : N, (∑ l : K,(aNum l i:ℝ)*(aNum l k:ℝ))*(wNum k j:ℝ))/((2:ℝ)^150) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    rw [gram_entry,w_entry]
    push_cast
    ring
  rw [prod]
  simp only [normalResidualNum,Int.cast_sub,Int.cast_mul,Int.cast_sum,Int.cast_pow,Int.cast_ofNat]
  ring

theorem residual_op : Op (A0ᵀ-(A0ᵀ*A0)*W0) ((1:ℝ)/2^40) := by
  apply of_entries _ ((1:ℝ)/2^45) ((1:ℝ)/2^40) (by positivity) (by positivity) _ (by norm_num [K,N])
  intro i j
  rw [normal_eq,abs_div,abs_of_pos (by positivity : (0:ℝ)<(2:ℝ)^150)]
  apply (div_le_iff₀ (by positivity : 0<(2:ℝ)^150)).mpr
  have t : |(normalResidualNum i j:ℝ)|≤(2:ℝ)^105 := by exact_mod_cast residual_checked i j
  exact t.trans (by norm_num)

/-- The actual canonical left inverse of the real original center is close
to the high-precision reference; no replacement of the physical matrix. -/
theorem actual_left_error (h v : Space)
    (hh : h∈closedBall (rationalPoint horizontalCenter) horizontal.ε)
    (hv : v∈closedBall (rationalPoint verticalCenter) vertical.ε) :
    Op (canonicalLeft (normalJac (actualH h v))-W0) ((1:ℝ)/10^9) := by
  let A := normalJac (actualH h v)
  have box := all_entries h v hh hv
  have unit : IsUnit (Aᵀ*A).det := isUnit_iff_ne_zero.mpr
    (NormalGram.Seed3.enclosed_gram A (fun i j => (physical_box _ box i j).trans (by norm_num))).2.1
  have inv : Op (canonicalLeft A) (141/100) := by
    simpa only [Rat.cast_div,Rat.cast_ofNat] using true_inverse_norm _ box
  have hrev : Op (A0-A) ((1:ℝ)/2^43) := actual_jacobian_error h v hh hv
  have diff : Op (A-A0) ((1:ℝ)/2^43) := by
    rw [show A-A0=-(A0-A) by abel]
    exact neg hrev
  have opA : Op A 53 := by
    have t := add a0_op diff
    rw [show A0+(A-A0)=A by abel] at t
    intro x
    exact (t x).trans (mul_le_mul_of_nonneg_right (by norm_num) (length_nonneg _))
  have gram := inverse_gram A unit (141/100) (by norm_num) inv
  have res := residual_perturbation A A0 W0 53 52 13 (1/2^43) (1/2^40)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    opA a0_op w0_op diff residual_op
  have bound := NormalGram.Seed0.Fine.inverse_residual A W0 unit _ _ (by norm_num) gram res
  intro x
  exact (bound x).trans (mul_le_mul_of_nonneg_right (by norm_num) (length_nonneg _))

#print axioms actual_left_error
run_cmd do
  for ax in ← Lean.collectAxioms ``actual_left_error do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end QatlibOpenQuestions.MUB6.SeedAtlas.ExactCenterGram.Seed3.Fine
