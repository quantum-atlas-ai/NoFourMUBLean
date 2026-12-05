module

public import QatlibOpenQuestions.Concepts.ResolventCompiler.FullColumnPseudoinverse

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

/-! OQ source-PR candidate. Nonzero real scaling of a rectangular
Moore--Penrose inverse follows from its four equations. This identity
does not implement a free rescaling of a source encoding. -/
set_option autoImplicit false
namespace Qatlib.PseudoinverseScalingCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
open scoped Matrix.Norms.L2Operator

omit [DecidableEq O] in
theorem pseudoinverse_smul (A : Matrix O I ℂ) (a : ℝ) (ha : a ≠ 0) :
    matrixPseudoinverse (a • A)=a⁻¹ • matrixPseudoinverse A := by
  have hab : (a • A)*(a⁻¹ • matrixPseudoinverse A)=A*matrixPseudoinverse A := by
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_inv_cancel₀ ha,one_smul]
  have hba : (a⁻¹ • matrixPseudoinverse A)*(a • A)=matrixPseudoinverse A*A := by
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,inv_mul_cancel₀ ha,one_smul]
  apply Eq.symm
  apply matrixPseudoinverse_unique (a • A) (a⁻¹ • matrixPseudoinverse A)
  · rw [hab,Matrix.mul_smul,mul_matrixPseudoinverse_mul]
  · rw [hba,Matrix.mul_smul,matrixPseudoinverse_mul_self]
  · rw [hab]
    exact mul_matrixPseudoinverse_adjoint A
  · rw [hba]
    exact matrixPseudoinverse_mul_adjoint A

omit [DecidableEq O] in
theorem normalized_product (A B : Matrix O I ℂ) (γ : ℝ) (hγ : γ ≠ 0) :
    matrixPseudoinverse (γ⁻¹ • A)*(γ⁻¹ • B)=matrixPseudoinverse A*B := by
  rw [pseudoinverse_smul A γ⁻¹ (inv_ne_zero hγ),inv_inv,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_inv_cancel₀ hγ,one_smul]

theorem normalized_left_inverse (A : Matrix O I ℂ) (γ : ℝ) (hγ : 0 < γ)
    (hleft : matrixPseudoinverse A*A=1) (r : ℝ) (hbound : ‖matrixPseudoinverse A‖ ≤ r) :
    matrixPseudoinverse (γ⁻¹ • A)*(γ⁻¹ • A)=1 ∧
      ‖matrixPseudoinverse (γ⁻¹ • A)‖ ≤ γ*r := by
  refine ⟨(normalized_product A A γ hγ.ne').trans hleft,?_⟩
  rw [pseudoinverse_smul A γ⁻¹ (inv_ne_zero hγ.ne'),inv_inv,norm_smul,Real.norm_of_nonneg hγ.le]
  exact mul_le_mul_of_nonneg_left hbound hγ.le

#print axioms pseudoinverse_smul
#print axioms normalized_product
end Qatlib.PseudoinverseScalingCandidate
