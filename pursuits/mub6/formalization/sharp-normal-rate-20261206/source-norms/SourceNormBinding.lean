import MUB6Joint.Seed3SharpSourceNorm.U
import MUB6Joint.Seed3SharpSourceNorm.H2
import MUB6Joint.Seed3FineHessian
import MUB6Joint.FineMatrixNorm
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open Matrix Metric
namespace QatlibOpenQuestions.MUB6.SeedAtlas.SharpSourceNorm
open QatlibOpenQuestions.MUB6.SeedSide
open Center Trig.Record0003 NormalBasis NormalGram
open NormalGram.Seed0
open FirstTangent (Param magnitude)
open FirstTangent.Seed3.FineTight (uRef U0 actual_tangent_error)
open FirstHessian.Seed3.Fine (h2Ref H20 actual_hessian_error)
open FirstHessian.Seed3 (trueNormalTensor)
open ForcedCompletion.Seed3 (actualH)
open RoundedGramCertificate

def cellOrder : Cell ≃ Fin 36 := finProdFinEquiv

theorem order_length (x : Cell→ℝ) :
    length (fun i=>x (cellOrder.symm i))=length x := by
  unfold length energy
  rw [cellOrder.symm.sum_comp]

/-- The checked transposed Gram uses the same 36 source cells in row-major order. -/
theorem transpose_binding {n : ℕ} (A : Matrix Cell (Fin n) ℝ) (R : Matrix (Fin n) (Fin 36) ℝ)
    (c : ℝ) (hc : 0≤c) (h : Op R c)
    (eq : ∀ i j, R j i=A (cellOrder.symm i) j) : Op A c := by
  have o := NormalGram.FineMatrix.transpose hc h
  intro x
  have e : Rᵀ*ᵥx=(fun i=> (A*ᵥx) (cellOrder.symm i)) := by
    funext i
    simp only [Matrix.mulVec,dotProduct,Matrix.transpose_apply,eq]
  have b := o x
  rw [e,order_length] at b
  exact b

local notation "uc" => MUB6Joint.Seed3SharpSourceNorm.U.cert
local notation "hc" => MUB6Joint.Seed3SharpSourceNorm.H2.cert

theorem u_entry (i : Fin 4) : ∀ j : Fin 36,
    (((uc).toCert.numerator i j:ℤ):ℚ)/((uc).toCert.denominator:ℚ)=uRef (cellOrder.symm j) i := by
  fin_cases i <;> decide +kernel

theorem h2_entry (i : Fin 16) : ∀ j : Fin 36,
    (((hc).toCert.numerator i j:ℤ):ℚ)/((hc).toCert.denominator:ℚ)=h2Ref (cellOrder.symm j) i := by
  fin_cases i <;> decide +kernel

theorem u0_op : Op U0 ((uc).c:ℝ) := by
  apply transpose_binding U0 _ _ (Rat.cast_nonneg.mpr (by decide +kernel))
    MUB6Joint.Seed3SharpSourceNorm.U.rounded_bound
  intro i j
  have t := congrArg (fun q : ℚ=>(q:ℝ)) (u_entry j i)
  simpa only [U0,lift,Matrix.map_apply,Rat.coe_castHom,realMatrix,Rat.cast_div,Rat.cast_intCast] using t

theorem h20_op : Op H20 ((hc).c:ℝ) := by
  apply transpose_binding H20 _ _ (Rat.cast_nonneg.mpr (by decide +kernel))
    MUB6Joint.Seed3SharpSourceNorm.H2.rounded_bound
  intro i j
  have t := congrArg (fun q : ℚ=>(q:ℝ)) (h2_entry j i)
  simpa only [H20,lift,Matrix.map_apply,Rat.coe_castHom,realMatrix,Rat.cast_div,Rat.cast_intCast] using t

/-- The tangent/Frobenius error already certified on the actual root gives an
operator error, then the exact reference Gram budget controls the true tangent. -/
theorem true_u_op (h v : Space)
    (hh : h∈closedBall (rationalPoint horizontalCenter) horizontal.ε)
    (hv : v∈closedBall (rationalPoint verticalCenter) vertical.ε) :
    Op (FirstTangent.Seed3.tangent (actualH h v)) (1000000001/1000000000) := by
  let U := FirstTangent.Seed3.tangent (actualH h v)
  have gap : Op (U-U0) ((1:ℝ)/2^41) := by
    intro x
    exact (GenericQuadratic.matrix_directions _ x).trans
      (mul_le_mul_of_nonneg_right (actual_tangent_error h v hh hv) (length_nonneg _))
  have t := NormalGram.FineMatrix.add u0_op gap
  rw [show U0+(U-U0)=U by abel] at t
  have cost : ((uc).c:ℝ)+(1:ℝ)/2^41=1000000001/1000000000 := by
    have h : (uc).c+(1:ℚ)/2^41=1000000001/1000000000 := by decide +kernel
    have t := congrArg (fun q : ℚ=>(q:ℝ)) h
    simpa only [Rat.cast_add,Rat.cast_div,Rat.cast_pow,Rat.cast_one,Rat.cast_ofNat] using t
  rw [cost] at t
  exact t

theorem true_h2_op (h v : Space)
    (hh : h∈closedBall (rationalPoint horizontalCenter) horizontal.ε)
    (hv : v∈closedBall (rationalPoint verticalCenter) vertical.ε) :
    Op (frame*trueNormalTensor h v) (348607/250000) := by
  have t := NormalGram.FineMatrix.add h20_op (actual_hessian_error h v hh hv)
  rw [show H20+(frame*trueNormalTensor h v-H20)=frame*trueNormalTensor h v by abel] at t
  have cost : ((hc).c:ℝ)+(1:ℝ)/2^32=348607/250000 := by
    have h : (hc).c+(1:ℚ)/2^32=348607/250000 := by decide +kernel
    have t := congrArg (fun q : ℚ=>(q:ℝ)) h
    simpa only [Rat.cast_add,Rat.cast_div,Rat.cast_pow,Rat.cast_one,Rat.cast_ofNat] using t
  rw [cost] at t
  exact t

theorem true_frame_op : Op frame (1000000001/1000000000) := by
  intro x
  exact (frame_operator_bound x).trans
    (mul_le_mul_of_nonneg_right (by norm_num [frameBound]) (length_nonneg _))

run_cmd do
  for n in [``transpose_binding,``u0_op,``h20_op,``true_u_op,``true_h2_op,``true_frame_op] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end QatlibOpenQuestions.MUB6.SeedAtlas.SharpSourceNorm
