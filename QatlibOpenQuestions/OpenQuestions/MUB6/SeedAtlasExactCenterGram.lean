module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasActualCenterBlocks
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasStoredJacobianFirst
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The full 30 by 21 normal derivative at the prescribed exact two-root completion
oq_supports: mub6
-/

@[expose] public section

namespace QatlibOpenQuestions.MUB6.SeedAtlas.ExactCenterGram

open Metric Matrix
open QatlibOpenQuestions.MUB6.SeedSide
open Center Center.Seed0 Orientation
open NormalGram NormalBasis StoredJacobian StoredJacobian.Seed0
open ForcedCompletion
open ForcedCompletion.Seed0 (centerBox actualH all_entries)
abbrev H6 := Matrix (Fin 6) (Fin 6) ℂ

def component (b : Bool) (z : ℂ) : ℝ := if b then z.re else -z.im
def coBox (b : Bool) (a : CBox) : RBall := if b then a.re else -a.im

theorem component_mem (b : Bool) {a : CBox} {z : ℂ} (hz : a.Mem z) :
    (coBox b a).Mem (component b z) := by
  cases b
  · change |-z.im-((-a.im.m : ℚ):ℝ)|≤(a.im.r:ℝ)
    simpa only [Rat.cast_neg,neg_sub_neg,abs_sub_comm (a.im.m:ℝ)] using (show |z.im-(a.im.m:ℝ)| ≤ (a.im.r:ℝ) from hz.2)
  · exact hz.1

noncomputable def weighted (h : H6) (i : K) (k : Fin 6) : ℝ :=
  component (isImag i) (h (rows (rowIndex i)).1 k * star (h (rows (rowIndex i)).2 k))

def rawBox (i : K) (k : Fin 6) : RBall :=
  coBox (isImag i) (centerBox (1/2^18) (rows (rowIndex i)).1 k *
    (centerBox (1/2^18) (rows (rowIndex i)).2 k).conj)

def coeff0 (i : K) (k : Fin 6) : ℚ := (angles (rowIndex i) k).coeff (isImag i)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem weight_test : ∀ i k, |(rawBox i k).m-coeff0 i k| + (rawBox i k).r ≤ 1/1024 := by
  decide +kernel

private theorem h_weights (h : H6) (hv : ∀ i j, (centerBox (1/2^18) i j).Mem (h i j)) :
    ∀ i k, |(coeff0 i k:ℝ)-weighted h i k| ≤ 1/1024 := by
  intro i k
  have m : (rawBox i k).Mem (weighted h i k) := component_mem _ (CBox.mul_mem (hv _ k) (CBox.conj_mem (hv _ k)))
  have row := (Rat.cast_le (K:=ℝ)).mpr (weight_test i k)
  push_cast at row
  change |weighted h i k-((rawBox i k).m:ℝ)| ≤ ((rawBox i k).r:ℝ) at m
  have d := abs_sub_le (weighted h i k) ((rawBox i k).m:ℝ) (coeff0 i k:ℝ)
  rw [abs_sub_comm]
  linarith only [m,row,d]

noncomputable def bareJac (h : H6) : Matrix K N ℝ := Matrix.of (linearGram (weighted h))
noncomputable def normalJac (h : H6) : Matrix K N ℝ := bareJac h * frozen

/-- The real source Jacobian at the specified completion exists directly from products of
entries in its two rows, without choosing any complex argument branches. -/
theorem normal_gram_of_box (h : H6) (hv : ∀ i j, (centerBox (1/2^18) i j).Mem (h i j)) :
    let a := normalJac h
    (aᵀ*a).PosDef ∧ (aᵀ*a).det ≠ 0 ∧ ((aᵀ*a)⁻¹*aᵀ)*a=1 :=
  frozen_gram_of_entry_bound (bareJac h) (entry_box_of_coefficients reference coeff0 (weighted h) reference_ok (h_weights h hv))

noncomputable def rotate (b : Bool) (z : ℂ) (a : ℝ) : ℝ :=
  if b then z.re*Real.sin a+z.im*Real.cos a else z.re*Real.cos a-z.im*Real.sin a

theorem rotate_as_complex (b : Bool) (z : ℂ) (a : ℝ) :
    rotate b z a = if b then (z*Complex.exp ((a:ℂ)*Complex.I)).im else (z*Complex.exp ((a:ℂ)*Complex.I)).re := by
  cases b <;> simp [rotate,Complex.mul_im,Complex.mul_re,Complex.exp_im,Complex.exp_re]

noncomputable def physicalGramCurve (h : H6) (i : K) (j : N) (t : ℝ) : ℝ :=
  ∑ k, rotate (isImag i) (h (rows (rowIndex i)).1 k*star (h (rows (rowIndex i)).2 k))
    (t*(normalColumn j (rows (rowIndex i)).1 k-normalColumn j (rows (rowIndex i)).2 k))

private theorem rotate_deriv (b : Bool) (z : ℂ) (a : ℝ) :
    HasDerivAt (fun t : ℝ => rotate b z (t*a)) (component b z*a) 0 := by
  have lin : HasDerivAt (fun t : ℝ => t*a) a 0 := by simpa using (hasDerivAt_id (0:ℝ)).mul_const a
  cases b
  · convert ((lin.cos.const_mul z.re).sub (lin.sin.const_mul z.im)) using 1 <;> simp [rotate,component,Pi.sub_def,mul_comm]
  · convert ((lin.sin.const_mul z.re).add (lin.cos.const_mul z.im)) using 1 <;> simp [rotate,component,Pi.add_def,mul_comm]

theorem physical_derivative (h : H6) (i : K) (j : N) :
    HasDerivAt (physicalGramCurve h i j) (normalJac h i j) 0 := by
  let v : Fin 6 → ℝ := fun k =>
    normalColumn j (rows (rowIndex i)).1 k-normalColumn j (rows (rowIndex i)).2 k
  have d : HasDerivAt (physicalGramCurve h i j) (∑ k, weighted h i k*v k) 0 := by
    apply HasDerivAt.fun_sum
    intro k _
    exact rotate_deriv (isImag i) _ (v k)
  convert d using 1
  simp only [normalJac,bareJac,Matrix.of_apply,Matrix.mul_apply,v,frozen_row_difference,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.sum_mul]
  congr 1
  have c := sum_variation_general (weighted h) i a
  exact c.symm

theorem exact_center_gram (h v : Space) (hh : h∈closedBall (rationalPoint horizontalCenter) horizontal.ε)
    (hv : v∈closedBall (rationalPoint verticalCenter) vertical.ε) :
    let a := normalJac (actualH h v)
    (aᵀ*a).PosDef ∧ (aᵀ*a).det ≠ 0 ∧ ((aᵀ*a)⁻¹*aᵀ)*a=1 :=
  normal_gram_of_box _ (all_entries h v hh hv)

theorem exact_two_roots_normal_gram :
    ∃ h v : Space, h ∈ closedBall (rationalPoint horizontalCenter) horizontal.ε ∧
      v ∈ closedBall (rationalPoint verticalCenter) vertical.ε ∧
      equations (rationalPoint horizontalTheta) h=0 ∧ equations (rationalPoint verticalTheta) v=0 ∧
      (let a := normalJac (actualH h v)
       (aᵀ*a).PosDef ∧ (aᵀ*a).det ≠ 0 ∧ ((aᵀ*a)⁻¹*aᵀ)*a=1) := by
  obtain ⟨⟨h,hs,_⟩,⟨v,vs,_⟩⟩ := Orientation.Seed0.oriented_center_roots
  exact ⟨h,v,hs.1,vs.1,hs.2.1,vs.2.1,exact_center_gram h v hs.1 vs.1⟩

end QatlibOpenQuestions.MUB6.SeedAtlas.ExactCenterGram
