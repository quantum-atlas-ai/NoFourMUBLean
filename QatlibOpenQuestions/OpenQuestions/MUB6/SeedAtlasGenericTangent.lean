module
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFirstTangent
import Mathlib.Tactic.Abel
import Lean.Util.CollectAxioms
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open Matrix
namespace QatlibOpenQuestions.MUB6.SeedAtlas.GenericTangent
open NormalBasis NormalGram ExactCenterGram
open FirstTangent (jac jac_frame seedFrame magnitude)
open FirstTangent (Param)

noncomputable def proposal (m : Matrix Param Param ℝ) (z : Matrix N Param ℝ) : Matrix Cell Param ℝ :=
  seedFrame*m+frame*z

noncomputable def tangent (h : H6) (m : Matrix Param Param ℝ) (w : Matrix N K ℝ) : Matrix Cell Param ℝ :=
  (seedFrame-frame*(w*(jac h*seedFrame)))*m

/-- Original tangent correction identity under a genuine left inverse,
independent of the published seed and its phase frame. -/
theorem correction (h : H6) (m : Matrix Param Param ℝ) (z : Matrix N Param ℝ)
    (w : Matrix N K ℝ) (left : w*normalJac h=1) :
    tangent h m w-proposal m z = -(frame*(w*(jac h*proposal m z))) := by
  have wx : w*(jac h*frame)=1 := by rw [jac_frame]; exact left
  have proj : w*(jac h*proposal m z)=w*(jac h*(seedFrame*m))+z := by
    rw [proposal,Matrix.mul_add,Matrix.mul_add]
    congr 1
    rw [← Matrix.mul_assoc (jac h) frame z,← Matrix.mul_assoc w (jac h*frame) z,wx,Matrix.one_mul]
  rw [proj,Matrix.mul_add,proposal]
  simp only [tangent,Matrix.sub_mul,Matrix.mul_assoc]
  abel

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

/-- The original Frobenius tangent budget follows from a checked proposal
residual and genuine inverse operator bound. -/
theorem proposal_error (h : H6) (m : Matrix Param Param ℝ) (z : Matrix N Param ℝ)
    (w : Matrix N K ℝ) (left : w*normalJac h=1) (wBound residualBound : ℝ)
    (nonneg : 0 ≤ wBound)
    (op : ∀ x, NormalGram.Seed0.length (w*ᵥx) ≤ wBound*NormalGram.Seed0.length x)
    (res : magnitude (jac h*proposal m z) ≤ residualBound) :
    magnitude (tangent h m w-proposal m z) ≤ (frameBound:ℝ)*wBound*residualBound := by
  rw [correction h m z w left]
  have neg : magnitude (-(frame*(w*(jac h*proposal m z)))) = magnitude (frame*(w*(jac h*proposal m z))) := by simp [magnitude]
  rw [neg]
  have eps : (0:ℝ) ≤ frameBound := by norm_num [frameBound]
  calc
    _ ≤ (frameBound:ℝ)*magnitude (w*(jac h*proposal m z)) := mag_mul frame _ _ eps frame_operator_bound
    _ ≤ (frameBound:ℝ)*(wBound*magnitude (jac h*proposal m z)) :=
      mul_le_mul_of_nonneg_left (mag_mul w _ _ nonneg op) eps
    _ ≤ (frameBound:ℝ)*(wBound*residualBound) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left res nonneg) eps
    _ = _ := by ring

#print axioms proposal_error
run_cmd do
  for ax in ← Lean.collectAxioms ``proposal_error do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end QatlibOpenQuestions.MUB6.SeedAtlas.GenericTangent
