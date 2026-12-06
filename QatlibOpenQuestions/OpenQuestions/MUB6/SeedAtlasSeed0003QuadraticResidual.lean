module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeed0003QuadraticData
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasPackedHessianTensor
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasPhysicalQuadraticResidual
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Lean.Util.CollectAxioms

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open Matrix Metric
namespace QatlibOpenQuestions.MUB6.SeedAtlas.FirstHessian.Seed3
open QatlibOpenQuestions.MUB6.SeedSide
open NormalBasis (Cell frame)
open NormalGram (K N)
open StoredJacobian (P rows rowIndex isImag)
open Orientation
open ExactCenterGram (H6 weighted component_mem)
open ExactCenterGram.Seed3.JacobianMass (rawBox)
open ForcedCompletion.Seed3 (centerBox actualH all_entries)
open Center Trig.Record0003
open QuadraticProposal (secondWeight)
open FirstTangent (jac jac_mul magnitude)
open FirstTangent.Seed3 (proposalFrame u0)
open HessianTensorTransport (order dyad)

def scale : ℤ := 2^62*uDen^2

private def complexBox (i : K) (k : Fin 6) :=
  centerBox (1/2^18) (rows (rowIndex i)).1 k * (centerBox (1/2^18) (rows (rowIndex i)).2 k).conj

private def secondBox (i : K) (k : Fin 6) : RBall :=
  if isImag i then -(complexBox i k).im else -(complexBox i k).re

private def boxesCheck (i : K) (k : Fin 6) : Bool := decide
  ((rawBox i k).m=(weightNum i k:ℚ)/2^62 ∧ (rawBox i k).r=(radiusNum i k:ℚ)/2^49 ∧
   (secondBox i k).m=(secondNum i k:ℚ)/2^62 ∧ (secondBox i k).r=(radiusNum i k:ℚ)/2^49)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem boxesOk : ∀ i k, boxesCheck i k = true := by decide +kernel

private theorem neg_mem {b : RBall} {v : ℝ} (h : b.Mem v) : (-b).Mem (-v) := by
  change |-v-((-b.m:ℚ):ℝ)| ≤ (b.r:ℝ)
  change |v-(b.m:ℝ)| ≤ (b.r:ℝ) at h
  simpa only [Rat.cast_neg,neg_sub_neg,abs_sub_comm (b.m:ℝ)] using h

private theorem scaled_box {v : ℝ} {m r : ℤ} {b : RBall} (h : b.Mem v)
    (hm : b.m=(m:ℚ)/2^62) (hr : b.r=(r:ℚ)/2^49) :
    |(2:ℝ)^62*v-m| ≤ 2^13*(r:ℝ) := by
  change |v-(b.m:ℝ)| ≤ (b.r:ℝ) at h
  rw [hm,hr] at h
  push_cast at h
  rw [show (2:ℝ)^62*v-m = (v-(m:ℝ)/2^62)*2^62 by ring,abs_mul,
    abs_of_nonneg (show (0:ℝ)≤2^62 by positivity)]
  calc _ ≤ ((r:ℝ)/2^49)*2^62 := mul_le_mul_of_nonneg_right h (by positivity)
       _ = _ := by ring

theorem scaled_weights (h : H6) (box : ∀ i j, (centerBox (1/2^18) i j).Mem (h i j)) (i : K) (k : Fin 6) :
    |(2:ℝ)^62*secondWeight h i k - secondNum i k| ≤ 2^13*(radiusNum i k:ℝ) ∧
    |(2:ℝ)^62*weighted h i k - weightNum i k| ≤ 2^13*(radiusNum i k:ℝ) := by
  have mem : (complexBox i k).Mem (h (rows (rowIndex i)).1 k * star (h (rows (rowIndex i)).2 k)) :=
    CBox.mul_mem (box _ _) (CBox.conj_mem (box _ _))
  have m1 : (rawBox i k).Mem (weighted h i k) := component_mem _ mem
  have m2 : (secondBox i k).Mem (secondWeight h i k) := by
    cases e : isImag i
    · simpa only [secondBox,secondWeight,e,Bool.false_eq_true,ite_false] using neg_mem mem.1
    · simpa only [secondBox,secondWeight,e,ite_true] using neg_mem mem.2
  have check : (rawBox i k).m=(weightNum i k:ℚ)/2^62 ∧ (rawBox i k).r=(radiusNum i k:ℚ)/2^49 ∧
      (secondBox i k).m=(secondNum i k:ℚ)/2^62 ∧ (secondBox i k).r=(radiusNum i k:ℚ)/2^49 :=
    of_decide_eq_true (boxesOk i k)
  exact ⟨scaled_box m2 check.2.2.1 check.2.2.2,scaled_box m1 check.1 check.2.1⟩

private theorem sum_box {n : Type*} [Fintype n] (s w sm wm a b e : n → ℝ)
    (hs : ∀ k, |s k-sm k| ≤ e k) (hw : ∀ k, |w k-wm k| ≤ e k) :
    |∑ k, (s k*a k+w k*b k)| ≤ |∑ k, (sm k*a k+wm k*b k)| + ∑ k, e k*(|a k| + |b k|) := by
  let t k := s k*a k+w k*b k
  let m k := sm k*a k+wm k*b k
  have d (k : n) : |t k-m k| ≤ e k*(|a k| + |b k|) := by
    have reduced : t k-m k=(s k-sm k)*a k+(w k-wm k)*b k := by dsimp [t,m]; ring
    rw [reduced,mul_add]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right (hs k) (abs_nonneg _))
      (mul_le_mul_of_nonneg_right (hw k) (abs_nonneg _))
  have delta : |(∑ k,t k)-(∑ k,m k)| ≤ ∑ k,e k*(|a k| + |b k|) := by
    rw [←Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => d k)
  have tri := abs_add_le ((∑ k,t k)-(∑ k,m k)) (∑ k,m k)
  rw [sub_add_cancel] at tri
  change |∑ k,t k| ≤ |∑ k,m k| + _
  linarith only [tri,delta]

noncomputable def scaledResidual (h : H6) (i : K) (j : Fin 16) : ℝ :=
  ∑ k, (((2:ℝ)^62*secondWeight h i k)*(quadraticTerm i k j:ℝ) +
    ((2:ℝ)^62*weighted h i k)*((hDiff i k j:ℝ)*(uDen:ℝ)))

noncomputable def physicalResidual (h : H6) (i : K) (j : Fin 16) : ℝ :=
  scaledResidual h i j / ((2:ℝ)^62*(uDen:ℝ)^2)

/-- The residual is the second derivative weight times the two first phase differences,
plus the first derivative weight times the proposed second phase difference. -/
theorem residual_terms (h : H6) (i : K) (j : Fin 16) :
    physicalResidual h i j = ∑ k,
      (secondWeight h i k*((uDiff i k (leftParam j):ℝ)/(uDen:ℝ))*
        ((uDiff i k (rightParam j):ℝ)/(uDen:ℝ)) +
      weighted h i k*((hDiff i k j:ℝ)/(uDen:ℝ))) := by
  rw [physicalResidual,scaledResidual,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  rw [quadraticTerm,Int.cast_mul]
  have den : (uDen:ℝ)≠0 := by norm_num [uDen]
  field_simp

theorem row_bound (h : H6) (box : ∀ i j, (centerBox (1/2^18) i j).Mem (h i j))
    (i : K) (j : Fin 16) : |scaledResidual h i j| ≤ (absNum i j:ℝ) := by
  have c := sum_box (fun k => (2:ℝ)^62*secondWeight h i k) (fun k => (2:ℝ)^62*weighted h i k)
    (fun k => (secondNum i k:ℝ)) (fun k => (weightNum i k:ℝ)) (fun k => (quadraticTerm i k j:ℝ))
    (fun k => (hDiff i k j:ℝ)*(uDen:ℝ)) (fun k => (2:ℝ)^13*(radiusNum i k:ℝ))
    (fun k => (scaled_weights h box i k).1) (fun k => (scaled_weights h box i k).2)
  have eqn : absNum i j=|∑ k, (secondNum i k*quadraticTerm i k j + weightNum i k*hDiff i k j*uDen)| +
    2^13*∑ k, radiusNum i k*(|quadraticTerm i k j| + |hDiff i k j| * uDen) :=
    of_decide_eq_true (binds_residual i j)
  have realEq := congrArg (Int.cast : ℤ→ℝ) eqn
  push_cast at realEq
  have up : (0:ℝ) ≤ uDen := by norm_num [uDen]
  rw [realEq,Finset.mul_sum]
  have two13 : (2:ℝ)^13=8192 := by norm_num
  simpa only [scaledResidual,abs_mul,abs_of_nonneg up,mul_assoc,two13] using c

theorem entry_bound (h : H6) (box : ∀ i j, (centerBox (1/2^18) i j).Mem (h i j))
    (i : K) (j : Fin 16) :
    |physicalResidual h i j| ≤ (absNum i j:ℝ)/(scale:ℝ) := by
  have sc : (scale:ℝ) = (2:ℝ)^62*(uDen:ℝ)^2 := by norm_num [scale]
  have den : (0:ℝ)<2^62*(uDen:ℝ)^2 := by norm_num [uDen]
  rw [physicalResidual,abs_div,abs_of_pos den,sc]
  exact div_le_div_of_nonneg_right (row_bound h box i j) den.le

theorem physical_residual_frob (h : H6) (box : ∀ i j, (centerBox (1/2^18) i j).Mem (h i j)) :
    magnitude (physicalResidual h) ≤ (13/62500) := by
  have sc : (0:ℝ) < scale := by norm_num [scale,uDen]
  have integer := squared_residual
  have real : (∑ i, ∑ j, (absNum i j:ℝ)^2)*(62500:ℝ)^2 ≤ 13^2*(scale:ℝ)^2 := by
    exact_mod_cast (show (∑ i, ∑ j, absNum i j^2)*(62500:ℤ)^2 ≤ 13^2*scale^2 from integer)
  apply Real.sqrt_le_iff.mpr
  refine ⟨by norm_num,?_⟩
  calc
    (∑ j, ∑ i, (physicalResidual h i j)^2) ≤ ∑ j, ∑ i, ((absNum i j:ℝ)/(scale:ℝ))^2 := by
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro i _
      have h := entry_bound h box i j
      exact (sq_le_sq).mpr (by simpa only [abs_of_nonneg ((abs_nonneg _).trans h)] using h)
    _ = (∑ i, ∑ j, (absNum i j:ℝ)^2)/(scale:ℝ)^2 := by
      rw [Finset.sum_comm]
      simp only [div_pow,Finset.sum_div]
    _ ≤ ((13/62500):ℝ)^2 := by
      apply (div_le_iff₀ (sq_pos_of_pos sc)).mpr
      linarith only [real]

noncomputable def physicalWeights (h : H6) (p : P) (k : Fin 6) : ℂ :=
  -h (rows p).1 k * star (h (rows p).2 k)

private theorem scalar_source (h : H6) (i : K) (k : Fin 6) :
    scalarWeight (physicalWeights h) i k = secondWeight h i k := by
  simp [scalarWeight,secondWeight,physicalWeights,neg_mul]

private theorem first_difference (i : K) (k : Fin 6) (j : Fin 4) :
    (uDiff i k j:ℝ)/(uDen:ℝ)=
      proposalFrame ((rows (rowIndex i)).1,k) j-proposalFrame ((rows (rowIndex i)).2,k) j := by
  simp only [uDiff,proposalFrame,u_binding,Int.cast_sub,Rat.cast_div,Rat.cast_intCast,sub_div]

private theorem hessian_difference (i : K) (k : Fin 6) (j : Fin 16) :
    (hDiff i k j:ℝ)/(uDen:ℝ)=
      (frame*proposal) ((rows (rowIndex i)).1,k) j-(frame*proposal) ((rows (rowIndex i)).2,k) j := by
  simp only [hDiff,frame_proposal_lookup,h0,Int.cast_sub,Rat.cast_div,Rat.cast_intCast,sub_div]

/-- The checked residual is the actual second Gram tensor plus the first
Jacobian on the proposed physical Hessian. -/
theorem tensor_residual_identity (h : H6) :
    physicalResidual h =
      secondTensor (physicalWeights h) proposalFrame proposalFrame + jac h*(frame*proposal) := by
  ext i j
  have first : secondTensor (physicalWeights h) proposalFrame proposalFrame i j =
      ∑ k, secondWeight h i k*((uDiff i k (leftParam j):ℝ)/(uDen:ℝ))*
        ((uDiff i k (rightParam j):ℝ)/(uDen:ℝ)) := by
    rw [secondTensor,packed_bilinear]
    simp only [scalar_source,leftParam,rightParam,first_difference,GramVariation.delta,columnPhases]
  have last : (jac h*(frame*proposal)) i j =
      ∑ k, weighted h i k*((hDiff i k j:ℝ)/(uDen:ℝ)) := by
    rw [jac_mul]
    simp only [hessian_difference]
  rw [residual_terms,Matrix.add_apply,first,last,←Finset.sum_add_distrib]

#print axioms tensor_residual_identity
run_cmd do
  for decl in [``physical_residual_frob,``tensor_residual_identity] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end QatlibOpenQuestions.MUB6.SeedAtlas.FirstHessian.Seed3
