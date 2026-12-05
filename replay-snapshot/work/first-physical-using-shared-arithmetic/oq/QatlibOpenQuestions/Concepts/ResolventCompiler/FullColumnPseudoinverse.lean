module

public import Qatlib.Concepts.CoherentSim.CoherentOAA.Pseudoinverse
public import Qatlib.Concepts.BlockEncoding.EncodingCore.AncillaErrorLaws

@[expose] public section

open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.OperatorErrors.Robustness
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.RandCompile.ChannelBudget
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open Qatlib.Concepts.WalkSearch.Spectral
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.QueryWordCore.Circuit
/-! OQ source-PR candidate. An explicit bounded left inverse of a
rectangular full-column matrix certifies its Moore-Penrose inverse and
all singular values. The left inverse is proof evidence, not an oracle. -/
set_option autoImplicit false
namespace Qatlib.FullColumnPseudoinverseCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
open scoped Matrix.Norms.L2Operator

omit [DecidableEq O] in
theorem pseudoinverse_left (C : Matrix O I ℂ) (L : Matrix I O ℂ) (hLC : L*C=1) :
    matrixPseudoinverse C*C=1 := by
  calc
    _ = (L*C)*(matrixPseudoinverse C*C) := by rw [hLC,Matrix.one_mul]
    _ = L*(C*matrixPseudoinverse C*C) := by simp only [Matrix.mul_assoc]
    _ = L*C := by rw [mul_matrixPseudoinverse_mul]
    _ = 1 := hLC

theorem pseudoinverse_norm (C : Matrix O I ℂ) (L : Matrix I O ℂ) (hLC : L*C=1) :
    ‖matrixPseudoinverse C‖ ≤ ‖L‖ := by
  have he : matrixPseudoinverse C=L*(C*matrixPseudoinverse C) := by
    rw [← Matrix.mul_assoc,hLC,Matrix.one_mul]
  have hp : ‖C*matrixPseudoinverse C‖ ≤ 1 :=
    orthogonalProjector_spectralNorm_le_one (matrixPseudoinverse_projectors C).1
  rw [he]
  calc
    _ ≤ ‖L‖*‖C*matrixPseudoinverse C‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ‖L‖ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hp (norm_nonneg L)

theorem singular_gap (C : Matrix O I ℂ) (L : Matrix I O ℂ) (hLC : L*C=1)
    (r : ℝ) (hr : 0 < r) (hL : ‖L‖ ≤ r) (i : Fin (Fintype.card I)) :
    0 < matrixSingularValues C i ∧ r⁻¹ ≤ matrixSingularValues C i := by
  let v := rightSingularBasis C i
  have hv : ‖v‖=1 := norm_rightSingularBasis C i
  have hleft := pseudoinverse_left C L hLC
  have hn := (pseudoinverse_norm C L hLC).trans hL
  have hact : (matrixPseudoinverse C).toEuclideanLin (C.toEuclideanLin v)=v := by
    change WithLp.toLp 2 (matrixPseudoinverse C *ᵥ (C *ᵥ WithLp.ofLp v))=v
    rw [Matrix.mulVec_mulVec,hleft,Matrix.one_mulVec]
  have hnorm : ‖(matrixPseudoinverse C).toEuclideanLin (C.toEuclideanLin v)‖ ≤
      ‖matrixPseudoinverse C‖*‖C.toEuclideanLin v‖ :=
    Matrix.l2_opNorm_mulVec (matrixPseudoinverse C) (C.toEuclideanLin v)
  rw [hact,hv,norm_apply_rightSingularBasis] at hnorm
  have hprod : 1 ≤ r*matrixSingularValues C i := hnorm.trans
    (mul_le_mul_of_nonneg_right hn (matrixSingularValues_nonneg C i))
  refine ⟨by nlinarith only [hprod,hr],?_⟩
  apply (inv_le_iff_one_le_mul₀ hr).2
  simpa only [mul_comm] using hprod

#print axioms pseudoinverse_left
#print axioms pseudoinverse_norm
#print axioms singular_gap
end Qatlib.FullColumnPseudoinverseCandidate
