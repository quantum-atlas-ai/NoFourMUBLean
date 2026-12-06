module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasGenericTangent
import Lean.Util.CollectAxioms

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open Matrix

namespace QatlibOpenQuestions.MUB6.SeedAtlas.GenericProjectionCancellation
open NormalBasis NormalGram ExactCenterGram
open FirstTangent (jac jac_frame seedFrame Param)

/-- Every true tangent column is annihilated by the projected Jacobian. -/
theorem tangent_cancel (h : H6) (m : Matrix Param Param ℝ)
    (W : Matrix N K ℝ) (left : W * normalJac h = 1) :
    W * jac h * GenericTangent.tangent h m W = 0 := by
  have hi : (W * jac h) * frame = 1 := by
    rw [Matrix.mul_assoc,jac_frame]
    exact left
  rw [GenericTangent.tangent,← Matrix.mul_assoc,Matrix.mul_sub,
    ← Matrix.mul_assoc (W * jac h) frame,hi,Matrix.one_mul,
    Matrix.mul_assoc W (jac h),sub_self,Matrix.zero_mul]

/-- A true acceleration given as the negative projected second derivative
has zero projected total second derivative, along every direction. -/
theorem acceleration_cancel (h : H6) (W : Matrix N K ℝ)
    (left : W * normalJac h = 1) (s : K → ℝ) :
    W *ᵥ (jac h *ᵥ (-(frame *ᵥ (W *ᵥ s))) + s) = 0 := by
  have hi : (W * jac h) * frame = 1 := by
    rw [Matrix.mul_assoc,jac_frame]
    exact left
  have cancel : W *ᵥ (jac h *ᵥ (frame *ᵥ (W *ᵥ s))) = W *ᵥ s := by
    calc
      _ = ((W * jac h) * frame) *ᵥ (W *ᵥ s) := by
        rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
      _ = _ := by rw [hi,Matrix.one_mulVec]
  rw [Matrix.mulVec_add,Matrix.mulVec_neg,Matrix.mulVec_neg,cancel,neg_add_cancel]

/-- Evaluation at one parameter vector of the true tangent matrix. -/
theorem tangent_direction_cancel (h : H6) (m : Matrix Param Param ℝ)
    (W : Matrix N K ℝ) (left : W * normalJac h = 1) (p : Param → ℝ) :
    W *ᵥ (jac h *ᵥ (GenericTangent.tangent h m W *ᵥ p)) = 0 := by
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,
    tangent_cancel h m W left,Matrix.zero_mulVec]

#print axioms tangent_direction_cancel
#print axioms acceleration_cancel
run_cmd do
  for n in [``tangent_cancel,``acceleration_cancel,``tangent_direction_cancel] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do
        throwError "unexpected axiom {a}"
end QatlibOpenQuestions.MUB6.SeedAtlas.GenericProjectionCancellation
