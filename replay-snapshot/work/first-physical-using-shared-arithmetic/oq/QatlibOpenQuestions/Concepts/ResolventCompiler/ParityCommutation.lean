import QatlibOpenQuestions.Concepts.ResolventCompiler.CrossUnitaryTransport
import QatlibOpenQuestions.Concepts.ResolventCompiler.ParityBlockNorm
open Qatlib.Concepts.AEMeanReadout.LayeredMeanLaw
open Qatlib.Concepts.AmplitudeCore.InvFreePhase
open Qatlib.Concepts.AmplitudeCore.PayoffMedian
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.LinearCombination
open Qatlib.Concepts.BlockEncoding.Postselection
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.HspRecovery.RecordExtract
open Qatlib.Concepts.LchsSimulation.Quadrature
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LcuPostselect.ScaledLCU
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.MatrixAccess.FrameFilterProd
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.PayoffEncoding
open Qatlib.Concepts.MonteCarloMean.PayoffRotation
open Qatlib.Concepts.MpsAdaptation.MpsTransfer
open Qatlib.Concepts.NativeNumerics.PhaseSynthesis
open Qatlib.Concepts.NonNormalSpec.ResolventWord
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open Qatlib.Concepts.OperatorErrors.Robustness
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QspSimulation.WordModel
open Qatlib.Concepts.QsvtCore.LinearSystems
open Qatlib.Concepts.QsvtCore.PhaseExistence.PhaseSynthesis
open Qatlib.Concepts.QsvtCore.PolyApprox
open Qatlib.Concepts.QsvtCore.QsVtMain
open Qatlib.Concepts.QsvtCore.QueryLowerBound
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Qatlib.Concepts.QueryWordCore.AdjointCircuits
open Qatlib.Concepts.RandCompile.ChannelBudget
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.SharedAncilla.AncillaProduct
open Qatlib.Concepts.SignalPrimitive.PhaseFrontend
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.SpectralReadout.PhaseReadout
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open Qatlib.Concepts.WalkSearch.Spectral
open Qatlib.Concepts.WalshMoment.Forrelation
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.QueryWordCore.Circuit

/-! OQ local candidate. A matrix commuting with physical parity is
exactly its two diagonal parity blocks. Full-space commutation can then
be checked by the four corresponding block intertwining identities. -/
set_option autoImplicit false
namespace Qatlib.ParityCommutationCandidate
open Matrix Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.NonNormalSpec.ResolventWord Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SignalPrimitive.PhaseFrontend Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral Qatlib.Concepts.WalshMoment.Forrelation CrossUnitaryTransportCandidate
open DirectRawHamiltonianCandidate

variable {I : Type} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem select_mul_block (U : Bool → Matrix I I ℂ) (M : Matrix (Bool × I) (Bool × I) ℂ) (b d : Bool) :
    blockEntry (select U*M) b d=U b*blockEntry M b d := by
  ext i j
  simp [blockEntry,Matrix.mul_apply,Fintype.sum_prod_type,select,ite_mul]

omit [DecidableEq I] in
theorem mul_select_block (U : Bool → Matrix I I ℂ) (M : Matrix (Bool × I) (Bool × I) ℂ) (b d : Bool) :
    blockEntry (M*select U) b d=blockEntry M b d*U d := by
  ext i j
  simp [blockEntry,Matrix.mul_apply,Fintype.sum_prod_type,select,mul_ite]

omit [DecidableEq I] in
theorem commute_of_blocks (U : Bool → Matrix I I ℂ) (M : Matrix (Bool × I) (Bool × I) ℂ)
    (h : ∀ b d, U b*blockEntry M b d=blockEntry M b d*U d) : select U*M=M*select U := by
  ext ⟨b,i⟩ ⟨d,j⟩
  have he : blockEntry (select U*M) b d=blockEntry (M*select U) b d := by
    rw [select_mul_block,mul_select_block]
    exact h b d
  exact congrFun (congrFun he i) j

theorem off_diagonal_zero (P : Matrix (Bool × I) (Bool × I) ℂ)
    (hPZ : P*paritySign Prod.fst=paritySign Prod.fst*P) (b d : Bool) (hbd : b ≠ d) (i j : I) : P (b,i) (d,j)=0 := by
  have he := congrFun (congrFun hPZ (b,i)) (d,j)
  simp only [paritySign,Matrix.mul_diagonal,Matrix.diagonal_mul] at he
  cases b <;> cases d
  · contradiction
  · simp only [Bool.false_eq_true,ite_false,ite_true,mul_neg,mul_one,one_mul] at he
    linear_combination (-(1/2 : ℂ))*he
  · simp only [Bool.false_eq_true,ite_false,ite_true,mul_one,one_mul,neg_mul] at he
    linear_combination (1/2 : ℂ)*he
  · contradiction

theorem diagonal_of_parity (P : Matrix (Bool × I) (Bool × I) ℂ)
    (hPZ : P*paritySign Prod.fst=paritySign Prod.fst*P) :
    P=select (fun b : Bool => blockEntry P b b) := by
  ext ⟨b,i⟩ ⟨d,j⟩
  by_cases hbd : b=d
  · subst d
    simp [select,blockEntry]
  · rw [off_diagonal_zero P hPZ b d hbd i j]
    simp [select,hbd]

omit [Fintype I] [DecidableEq I] in
theorem diagonal_hermitian (P : Matrix (Bool × I) (Bool × I) ℂ) (hP : P.IsHermitian) (b : Bool) :
    (blockEntry P b b).IsHermitian := by
  change (blockEntry P b b)ᴴ=blockEntry P b b
  rw [← ParityBlockNormCandidate.block_adjoint,hP.eq]

theorem block_intertwines (P A : Matrix (Bool × I) (Bool × I) ℂ)
    (hPZ : P*paritySign Prod.fst=paritySign Prod.fst*P) (hPA : P*A=A*P) (b d : Bool) :
    blockEntry P b b*blockEntry A b d=blockEntry A b d*blockEntry P d d := by
  let U := fun x : Bool => blockEntry P x x
  have hd : P=select U := diagonal_of_parity P hPZ
  calc
    _ = blockEntry (select U*A) b d := (select_mul_block U A b d).symm
    _ = blockEntry (P*A) b d := congrArg (fun M : Matrix (Bool × I) (Bool × I) ℂ => blockEntry (M*A) b d) hd.symm
    _ = blockEntry (A*P) b d := congrArg (fun M : Matrix (Bool × I) (Bool × I) ℂ => blockEntry M b d) hPA
    _ = blockEntry (A*select U) b d := congrArg (fun M : Matrix (Bool × I) (Bool × I) ℂ => blockEntry (A*M) b d) hd
    _ = _ := mul_select_block U A b d

#print axioms commute_of_blocks
#print axioms diagonal_of_parity
#print axioms diagonal_hermitian
#print axioms block_intertwines
end Qatlib.ParityCommutationCandidate
