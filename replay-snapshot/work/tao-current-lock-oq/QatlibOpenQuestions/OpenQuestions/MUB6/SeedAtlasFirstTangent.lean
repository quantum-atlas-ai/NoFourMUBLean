module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFirstTangentData
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFrozenFrameNorm
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasPhysicalInverse
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The prescribed first center's actual tangent frame and stored-frame error
oq_supports: mub6
-/

@[expose] public section

open Matrix Metric
namespace QatlibOpenQuestions.MUB6.SeedAtlas.FirstTangent

open QatlibOpenQuestions.MUB6.SeedSide
open Center.Seed0 Neighborhood.Seed0 NormalBasis NormalGram StoredJacobian ExactCenterGram
open ForcedCompletion.Seed0 (actualH all_entries centerBox)

noncomputable def jac (h : H6) : Matrix K Cell ℝ := fun i p =>
  (if p.1=(rows (rowIndex i)).1 then weighted h i p.2 else 0) -
    (if p.1=(rows (rowIndex i)).2 then weighted h i p.2 else 0)

theorem jac_mul {n : Type*} (h : H6) (m : Matrix Cell n ℝ) (i : K) (j : n) :
    (jac h*m) i j = ∑ k, weighted h i k*(m ((rows (rowIndex i)).1,k) j-m ((rows (rowIndex i)).2,k) j) := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  simp [jac,sub_mul,Finset.sum_sub_distrib,ite_mul,mul_sub]

theorem jac_frame (h : H6) : jac h*frame = normalJac h := by
  ext i j
  rw [jac_mul]
  change (∑ k, weighted h i k*(normalColumn j (rows (rowIndex i)).1 k-normalColumn j (rows (rowIndex i)).2 k))=_
  simp only [normalJac,bareJac,Matrix.of_apply,Matrix.mul_apply,frozen_row_difference,Finset.mul_sum,←mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [←Finset.sum_mul,sum_variation_general]

noncomputable def seedFrame : Matrix Cell Param ℝ := fun p j => coordinate (seedCell j) p.1 p.2
noncomputable def parameterPart : Matrix Cell Param ℝ := seedFrame * lift originalFrame
noncomputable def proposalFrame : Matrix Cell Param ℝ := fun i j => (u0 i j:ℝ)
noncomputable def sourceFrame : Matrix Cell Param ℝ := fun i j => (storedU i j:ℝ)
noncomputable def normalCorrection : Matrix NormalBasis.I Param ℝ := fun i j => (z0 i j:ℝ)

theorem proposal_binding : proposalFrame=parameterPart+frame*normalCorrection := by
  ext p j
  have r := congrArg (fun z : ℚ => (z:ℝ)) (source_tangent_binding p j)
  change (u0 p j:ℝ) = _
  simp only [parameterPart,Matrix.add_apply,Matrix.mul_apply,seedFrame,coordinate_int,frame_int]
  simpa [vcoeff,xcoeff,normalCorrection,lift,Matrix.map_apply] using r

noncomputable def tangent (h : H6) : Matrix Cell Param ℝ :=
  (seedFrame-frame*(NormalGram.Seed0.canonicalLeft (normalJac h)*(jac h*seedFrame))) * lift originalFrame

private theorem correction (h : H6) (left : NormalGram.Seed0.canonicalLeft (normalJac h)*normalJac h=1) :
    tangent h-proposalFrame = -(frame*(NormalGram.Seed0.canonicalLeft (normalJac h)*(jac h*proposalFrame))) := by
  let w := NormalGram.Seed0.canonicalLeft (normalJac h)
  have wx : w*(jac h*frame)=1 := by rw [jac_frame]; exact left
  have proj : w*(jac h*proposalFrame)=w*(jac h*parameterPart)+normalCorrection := by
    rw [proposal_binding,Matrix.mul_add,Matrix.mul_add]
    congr 1
    rw [← Matrix.mul_assoc (jac h) frame normalCorrection,← Matrix.mul_assoc w (jac h*frame) normalCorrection,wx,Matrix.one_mul]
  change tangent h-proposalFrame = -(frame*(w*(jac h*proposalFrame)))
  rw [proj,Matrix.mul_add,proposal_binding]
  simp only [tangent,parameterPart,Matrix.sub_mul,Matrix.mul_assoc,w]
  abel

noncomputable def magnitude {m n : Type*} [Fintype m] [Fintype n] (a : Matrix m n ℝ) : ℝ :=
  Real.sqrt (∑ j, ∑ i, (a i j)^2)

private theorem mag_add {m n : Type*} [Fintype m] [Fintype n] (a b : Matrix m n ℝ) :
    magnitude (a+b)≤magnitude a+magnitude b := by
  have q := NormalGram.Seed0.length_add (fun p : n × m => a p.2 p.1) (fun p : n × m => b p.2 p.1)
  simpa only [NormalGram.Seed0.length,NormalGram.Seed0.energy,Fintype.sum_prod_type,Pi.add_apply,
    magnitude,Matrix.add_apply] using q

private theorem mag_neg {m n : Type*} [Fintype m] [Fintype n] (a : Matrix m n ℝ) :
    magnitude (-a) = magnitude a := by simp [magnitude]

private theorem mag_mul {m n s : Type*} [Fintype m] [Fintype n] [Fintype s]
    (a : Matrix m n ℝ) (b : Matrix n s ℝ) (c : ℝ) (hc : 0≤c)
    (op : ∀ x, NormalGram.Seed0.length (a*ᵥx) ≤ c*NormalGram.Seed0.length x) :
    magnitude (a*b) ≤ c*magnitude b := by
  have row (j : s) : (∑ i, ((a*b) i j)^2) ≤ c^2*(∑ k, (b k j)^2) := by
    let x := fun k => b k j
    have p := op x
    have sq := pow_le_pow_left₀ (NormalGram.Seed0.length_nonneg _) p 2
    rw [mul_pow,NormalGram.Seed0.square_length,NormalGram.Seed0.square_length] at sq
    exact sq
  have hl : 0≤∑ j, ∑ i, ((a*b) i j)^2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hr : 0≤∑ j, ∑ i, (b i j)^2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hc (Real.sqrt_nonneg _))).mp
  rw [mul_pow,Real.sq_sqrt hl,Real.sq_sqrt hr]
  calc
    _ ≤ ∑ j, c^2 * (∑ i, (b i j)^2) := Finset.sum_le_sum fun j _ => row j
    _ = _ := (Finset.mul_sum ..).symm

private theorem stored_gap : magnitude (proposalFrame-sourceFrame)≤1/2^28 := by
  apply Real.sqrt_le_iff.mpr
  constructor
  · norm_num
  · have t := (Rat.cast_le (K:=ℝ)).mpr source_tangent_gap
    simpa only [proposalFrame,sourceFrame,Matrix.sub_apply,
      Rat.cast_sum,Rat.cast_pow,Rat.cast_sub,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using t

private theorem residual_in_box (h : H6) (hv : ∀ i j, (centerBox (1/2^18) i j).Mem (h i j)) (i : K) (j : Param) :
    |(jac h*proposalFrame) i j|≤(residualAbs i j:ℝ) := by
  have coeff (k : Fin 6) : |weighted h i k-((rawBox i k).m:ℝ)|≤((rawBox i k).r:ℝ) :=
    component_mem _ (Orientation.CBox.mul_mem (hv _ k) (Orientation.CBox.conj_mem (hv _ k)))
  have delta (k : Fin 6) : proposalFrame ((rows (rowIndex i)).1,k) j-proposalFrame ((rows (rowIndex i)).2,k) j =
      (changeU i k j:ℝ) := by simp only [proposalFrame,changeU,Rat.cast_sub]
  have mid : (jac h*proposalFrame) i j - (residualMid i j:ℝ) =
      ∑ k, (weighted h i k-((rawBox i k).m:ℝ))*(changeU i k j:ℝ) := by
    simp only [jac_mul,delta,residualMid,Rat.cast_sum,Rat.cast_mul,sub_mul,Finset.sum_sub_distrib]
  have er : |(jac h*proposalFrame) i j-(residualMid i j:ℝ)|≤(residualRad i j:ℝ) := by
    rw [mid]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    simp only [residualRad,Rat.cast_sum,Rat.cast_mul,Rat.cast_abs,abs_mul]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (coeff k) (abs_nonneg _)
  have tr := abs_sub_abs_le_abs_sub ((jac h*proposalFrame) i j) (residualMid i j:ℝ)
  simp only [residualAbs,Rat.cast_add,Rat.cast_abs]
  linarith only [er,tr]

private theorem residual_gap (h : H6) (hv : ∀ i j, (centerBox (1/2^18) i j).Mem (h i j)) :
    magnitude (jac h*proposalFrame)≤69/500000 := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by norm_num,?_⟩
  have t := (Rat.cast_le (K:=ℝ)).mpr source_residual_bound
  push_cast at t
  apply le_trans _ t
  apply Finset.sum_le_sum
  intro j _
  apply Finset.sum_le_sum
  intro i _
  have b := residual_in_box h hv i j
  exact (sq_le_sq).mpr (by simpa only [abs_of_nonneg ((abs_nonneg _).trans b)] using b)

/-- Error against the actual dyadic tangent used in the quadratic residual interval data. -/
theorem true_tangent_proposal_error (h v : Space) (hh : h∈closedBall (rationalPoint horizontalCenter) Center.Seed0.horizontal.ε)
    (hv : v∈closedBall (rationalPoint verticalCenter) vertical.ε) :
    magnitude (tangent (actualH h v)-proposalFrame) ≤ 221/10^6 := by
  let h0 := actualH h v
  let w := NormalGram.Seed0.canonicalLeft (normalJac h0)
  have b := all_entries h v hh hv
  have left : w*normalJac h0=1 := (exact_center_gram h v hh hv).2.2
  have hw := mag_mul w (jac h0*proposalFrame) (8/5) (by norm_num) (physical_inverse_norm h v hh hv)
  have eps : (0:ℝ)≤frameBound := by norm_num [frameBound]
  have hx := mag_mul frame (w*(jac h0*proposalFrame)) (frameBound:ℝ) eps frame_operator_bound
  have corrected := correction h0 left
  change magnitude (tangent h0-proposalFrame) ≤ _
  rw [corrected,mag_neg]
  have up := residual_gap h0 b
  norm_num [frameBound] at hx
  linarith only [hx,hw,up]

theorem true_tangent_error (h v : Space) (hh : h∈closedBall (rationalPoint horizontalCenter) Center.Seed0.horizontal.ε)
    (hv : v∈closedBall (rationalPoint verticalCenter) vertical.ε) :
    magnitude (tangent (actualH h v)-sourceFrame) ≤ 1/4000 := by
  let h0 := actualH h v
  have tri := mag_add (tangent h0-proposalFrame) (proposalFrame-sourceFrame)
  rw [show tangent h0-proposalFrame+(proposalFrame-sourceFrame)=tangent h0-sourceFrame by abel] at tri
  have hprop := true_tangent_proposal_error h v hh hv
  change magnitude (tangent h0-proposalFrame) ≤ _ at hprop
  change magnitude (tangent h0-sourceFrame) ≤ _
  linarith only [tri,hprop,stored_gap]

end QatlibOpenQuestions.MUB6.SeedAtlas.FirstTangent
