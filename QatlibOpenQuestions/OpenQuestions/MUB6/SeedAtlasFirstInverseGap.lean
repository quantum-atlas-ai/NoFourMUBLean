module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasInversePerturbation
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasInverseProposalGeometry
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFirstTangent
import Mathlib.Tactic.NormNum
import Lean.Util.CollectAxioms

/-!
# The physical canonical left inverse is close to the dyadic seed-zero inverse
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open Matrix Metric

namespace QatlibOpenQuestions.MUB6.SeedAtlas.InverseProposal

open QatlibOpenQuestions.MUB6.SeedSide
open Center.Seed0
open ForcedCompletion.Seed0 (actualH all_entries)
open NormalBasis (frame frame_int)
open NormalGram (lift N K)
open NormalGram.Seed0 (Op length length_nonneg square_length canonicalLeft reference dyadic_inverse_error)
open ExactCenterGram (weighted rawBox component_mem normalJac in_source_jacobian_box)
open StoredJacobian (rows rowIndex isImag)
open FirstTangent (jac jac_frame jac_mul)

private theorem difference_representation (i : K) (k : Fin 6) (j : N) :
    frame ((rows (rowIndex i)).1,k) j - frame ((rows (rowIndex i)).2,k) j = (diffQ i k j : ℝ) := by
  rw [frame_int,frame_int]
  simp [diffQ,normalDiff,sub_div]

/-- Each of the 630 source intervals contains the corresponding coefficient of the true Jacobian. -/
theorem physical_entry_error (h v : Space)
    (hh : h ∈ closedBall (rationalPoint horizontalCenter) horizontal.ε)
    (hv : v ∈ closedBall (rationalPoint verticalCenter) vertical.ε) (i : K) (j : N) :
    |normalJac (actualH h v) i j - (aq i j : ℝ)| ≤ (rq i j : ℝ) := by
  let H := actualH h v
  have entries := all_entries h v hh hv
  have weight (k : Fin 6) : |weighted H i k-((rawBox i k).m:ℝ)|≤((rawBox i k).r:ℝ) :=
    component_mem _ (Orientation.CBox.mul_mem (entries _ k) (Orientation.CBox.conj_mem (entries _ k)))
  have a : normalJac H i j = ∑ k, weighted H i k*(diffQ i k j:ℝ) := by
    rw [← jac_frame,jac_mul]
    simp only [difference_representation]
  have mid := congrArg (fun q : ℚ => (q:ℝ)) (source_geometry i j).1
  have rad := congrArg (fun q : ℚ => (q:ℝ)) (source_geometry i j).2
  push_cast at mid rad
  change |normalJac H i j-_|≤_
  rw [a,mid,rad,←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro k _
  rw [←sub_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right (weight k) (abs_nonneg _)

private theorem op_of_square {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (c : ℝ) (hc : 0 ≤ c) (hf : (∑ i, ∑ j, (A i j)^2) ≤ c^2) : Op A c := by
  intro x
  apply (sq_le_sq₀ (length_nonneg _) (mul_nonneg hc (length_nonneg x))).mp
  rw [mul_pow,square_length,square_length]
  change (∑ i, (∑ j, A i j*x j)^2) ≤ c^2*(∑ j, (x j)^2)
  calc
    _ ≤ ∑ i, (∑ j, (A i j)^2)*(∑ j, (x j)^2) :=
      Finset.sum_le_sum fun i _ => Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A i) x
    _ = (∑ i, ∑ j, (A i j)^2)*(∑ j, (x j)^2) := (Finset.sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hf (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem physical_jacobian_gap (h v : Space)
    (hh : h ∈ closedBall (rationalPoint horizontalCenter) horizontal.ε)
    (hv : v ∈ closedBall (rationalPoint verticalCenter) vertical.ε) :
    Op (normalJac (actualH h v) - lift aq) (301/10^6) := by
  apply op_of_square _ _ (by norm_num)
  calc
    _ ≤ ∑ i, ∑ j, (rq i j:ℝ)^2 := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      have e := physical_entry_error h v hh hv i j
      change (normalJac (actualH h v) i j-(aq i j:ℝ))^2 ≤ _
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) e 2
    _ ≤ _ := by
      have q := (Rat.cast_le (K:=ℝ)).mpr source_radius
      simpa only [Rat.cast_sum,Rat.cast_pow,Rat.cast_div,Rat.cast_ofNat] using q

private theorem lift_mul {m n f : Type*} [Fintype n] (a : Matrix m n ℚ) (b : Matrix n f ℚ) :
    lift (a*b)=lift a*lift b := by ext i j; simp [lift,Matrix.mul_apply]
private theorem lift_trans {m n : Type*} (a : Matrix m n ℚ) : lift aᵀ=(lift a)ᵀ := rfl
private theorem lift_sub {m n : Type*} (a b : Matrix m n ℚ) : lift (a-b)=lift a-lift b := by
  ext i j
  simp [lift]

theorem dyadic_equation_gap : Op ((lift aq)ᵀ-((lift aq)ᵀ*(lift aq))*lift wq) (15/10^9) := by
  have e : (lift aq)ᵀ-((lift aq)ᵀ*(lift aq))*lift wq=lift residualQ := by
    calc
      _ = lift (aqᵀ-(aqᵀ*aq)*wq) := by simp only [lift_sub,lift_mul,lift_trans]
      _ = _ := by rw [rational_gram,rational_normal_equation]
  rw [e]
  apply op_of_square _ _ (by norm_num)
  change (∑ i, ∑ j, (residualQ i j:ℝ)^2) ≤ _
  have q := (Rat.cast_le (K:=ℝ)).mpr normal_equation_square
  simpa only [Rat.cast_sum,Rat.cast_pow,Rat.cast_div,Rat.cast_ofNat] using q

/-- The canonical inverse of the actual 30 by 21 Jacobian, uniformly throughout both real root tubes. -/
theorem physical_inverse_gap (h v : Space)
    (hh : h ∈ closedBall (rationalPoint horizontalCenter) horizontal.ε)
    (hv : v ∈ closedBall (rationalPoint verticalCenter) vertical.ε) :
    Op (canonicalLeft (normalJac (actualH h v))-lift wq) (31/20000) := by
  apply dyadic_inverse_error _ (lift aq) _
  · exact in_source_jacobian_box _ (all_entries h v hh hv)
  · intro i j
    change |(reference i j:ℝ)-(aq i j:ℝ)|≤_
    have q := (Rat.cast_le (K:=ℝ)).mpr (midpoint_in_box i j)
    simpa only [Rat.cast_abs,Rat.cast_sub,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using q
  · exact physical_jacobian_gap h v hh hv
  · exact dyadic_equation_gap

#print axioms physical_inverse_gap
open Lean in
run_cmd do
  for n in #[``physical_entry_error,``physical_jacobian_gap,``dyadic_equation_gap,``physical_inverse_gap] do
    for a in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "{n} imports {a}"

end QatlibOpenQuestions.MUB6.SeedAtlas.InverseProposal
