module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeed0003QuadraticDataNumeric
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasGenericQuadratic
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasPackedHessianTensor
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasPhysicalQuadraticResidual
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Field
import Lean.Util.CollectAxioms

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 7000000
open Matrix Metric
namespace QatlibOpenQuestions.MUB6.SeedAtlas.FirstHessian.Seed3
open NormalBasis (Cell frame frame_int xnum xscale)
open NormalGram (K N lift)
open NormalGram.Seed0 (length)
open StoredJacobian (P rows rowIndex isImag)
open ExactCenterGram (H6 weighted component_mem)
open ExactCenterGram.Seed3.JacobianMass (rawBox)
open ForcedCompletion.Seed3 (centerBox)
open Orientation
open HessianTensorTransport (order)
open QuadraticProposal (secondWeight)
open FirstTangent.Seed3 (u0)
open FirstTangent (xcoeff magnitude)

private theorem lift_apply {m n : Type*} (a : Matrix m n ℚ) (i : m) (j : n) :
    lift a i j = (a i j:ℝ) := rfl

theorem spectral_identity :
    ((77841/40000):ℝ) • (1:Matrix (Fin 16) (Fin 16) ℝ)-proposalᵀ*proposal =
      lift lower * Matrix.diagonal (fun k => (pivots k:ℝ)) * (lift lower)ᵀ := by
  ext i j
  have r := congrArg (fun v : ℚ => (v:ℝ)) (gram_ldl i j)
  have gp : (proposalᵀ*proposal) i j = ∑ k : N, (hQ k i:ℝ)*(hQ k j:ℝ) := rfl
  rw [Matrix.sub_apply,gp]
  by_cases e : i=j <;>
    simpa [lift_apply,Matrix.mul_apply,Matrix.transpose_apply,Matrix.smul_apply,Matrix.one_apply,
      Matrix.mul_diagonal,Matrix.diagonal_apply,e,smul_eq_mul] using r

theorem spectral_pos :
    (((279/200):ℝ)^2 • (1:Matrix (Fin 16) (Fin 16) ℝ)-proposalᵀ*proposal).PosSemidef := by
  rw [show ((279/200):ℝ)^2 = (77841/40000) by norm_num,spectral_identity]
  have diag : (Matrix.diagonal fun k => (pivots k:ℝ)).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun k => Rat.cast_nonneg.mpr (pivots_positive k).le
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using diag.mul_mul_conjTranspose_same (lift lower)

theorem proposal_op (x : Fin 16 → ℝ) : length (proposal*ᵥx) ≤ ((279/200):ℝ)*length x :=
  GenericQuadratic.spectral_upper proposal _ (by norm_num) spectral_pos x

theorem frame_proposal_lookup (p : Cell) (j : Fin 16) : (frame*proposal) p j = (h0 p j:ℝ) := by
  have hnum : (hNum p j:ℝ) = ∑ k, (xnum p k:ℝ)*(hRaw k j:ℝ) := by exact_mod_cast h_binding p j
  have d : (uDen:ℝ) = (xscale:ℝ)*2^32 := by exact_mod_cast den_binding
  rw [h0]
  push_cast
  rw [hnum,Finset.sum_div,d,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [frame_int]
  change (xnum p k:ℝ)/(xscale:ℝ) * ((hQ k j:ℚ):ℝ) = _
  rw [hQ]
  push_cast
  exact div_mul_div_comm _ _ _ _

theorem proposal_frob : magnitude FirstTangent.Seed3.proposalFrame ≤ 2001/1000 := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by norm_num,?_⟩
  have t := (Rat.cast_le (K:=ℝ)).mpr proposal_frob_check
  simpa only [FirstTangent.Seed3.proposalFrame,Rat.cast_sum,Rat.cast_pow,Rat.cast_div,Rat.cast_ofNat] using t

#print axioms squared_residual
run_cmd do
  for decl in [``proposal_op,``frame_proposal_lookup,``binds_residual,``squared_residual,``proposal_frob] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end QatlibOpenQuestions.MUB6.SeedAtlas.FirstHessian.Seed3
