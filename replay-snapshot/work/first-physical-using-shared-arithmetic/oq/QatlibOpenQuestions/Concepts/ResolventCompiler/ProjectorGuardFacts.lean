import QatlibOpenQuestions.Concepts.ResolventCompiler.ActualSkewPinch
open Qatlib.Concepts.AmplitudeCore.InvFreePhase
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.LinearCombination
open Qatlib.Concepts.BlockEncoding.Postselection
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LcuPostselect.ScaledLCU
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.MatrixAccess.FrameFilterProd
open Qatlib.Concepts.MpsAdaptation.MpsTransfer
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open Qatlib.Concepts.OperatorErrors.Robustness
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QspSimulation.WordModel
open Qatlib.Concepts.QsvtCore.LinearSystems
open Qatlib.Concepts.QsvtCore.PhaseExistence.PhaseSynthesis
open Qatlib.Concepts.QsvtCore.PolyApprox
open Qatlib.Concepts.QsvtCore.QsVtMain
open Qatlib.Concepts.QsvtCore.QueryLowerBound
open Qatlib.Concepts.QueryWordCore.AdjointCircuits
open Qatlib.Concepts.RandCompile.ChannelBudget
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.SharedAncilla.AncillaProduct
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open Qatlib.Concepts.WalkSearch.Spectral
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.QueryWordCore.Circuit
/-!
OQ source-PR candidate: actual matrix-macro words retain the original supplied
controlled-source interface and all work. Public frame/guard production,
known-gate synthesis and later CARE consumers are separate obligations.
-/
set_option autoImplicit false
namespace Qatlib.ProjectorGuardFactsCandidate
open Matrix Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral ActualSkewPinchCandidate

variable {I : Type} [Fintype I] [DecidableEq I]
open scoped Matrix.Norms.L2Operator

theorem reflection_invariant (P A : Matrix I I ℂ) (hP : IsOrthogonalProjector P)
    (hPA : P*A=A*P) : (ReflectionAbout P)ᴴ*A*ReflectionAbout P=A := by
  have hr : ReflectionAbout P*A=A*ReflectionAbout P := by
    simp only [ReflectionAbout,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.one_mul,Matrix.mul_one,hPA]
  rw [reflectionAbout_conjTranspose hP,hr,Matrix.mul_assoc,reflectionAbout_mul_self hP,Matrix.mul_one]

theorem commute_of_reflection (P N : Matrix I I ℂ)
    (hN : ReflectionAbout P*N=N*ReflectionAbout P) : P*N=N*P := by
  simp only [ReflectionAbout,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,Matrix.mul_one] at hN
  have hh := congrArg (fun M : Matrix I I ℂ => M+N) hN
  try dsimp only at hh
  simp only [sub_add_cancel] at hh
  ext i j
  have he := congrArg (fun M : Matrix I I ℂ => M i j) hh
  change (2 : ℂ)*(P*N) i j=2*(N*P) i j at he
  exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) he

theorem pinch_commutes_projector (P A : Matrix I I ℂ) (hP : IsOrthogonalProjector P) :
    P*pinch (ReflectionAbout P) A=pinch (ReflectionAbout P) A*P :=
  commute_of_reflection P _ (pinch_commute _ A (reflectionAbout_conjTranspose hP)
    (reflectionAbout_mul_self hP))

theorem rescale_error (a : ℝ) (ha : 0 < a) (N A : Matrix I I ℂ) (η : ℝ)
    (he : ‖N-a⁻¹ • A‖ ≤ η) : ‖a • N-A‖ ≤ a*η := by
  have hid : a • N-A=a • (N-a⁻¹ • A) := by
    rw [smul_sub,smul_smul,mul_inv_cancel₀ ha.ne',one_smul]
  rw [hid,norm_smul,Real.norm_eq_abs,abs_of_pos ha]
  exact mul_le_mul_of_nonneg_left he ha.le

#print axioms reflection_invariant
#print axioms pinch_commutes_projector
end Qatlib.ProjectorGuardFactsCandidate
