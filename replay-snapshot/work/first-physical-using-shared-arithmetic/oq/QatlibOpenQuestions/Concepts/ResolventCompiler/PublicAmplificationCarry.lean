import QatlibOpenQuestions.Concepts.ResolventCompiler.CoherentFrameTransport
import QatlibOpenQuestions.Concepts.ResolventCompiler.FramedFreshKnownFactor
open Qatlib.Concepts.AEMeanReadout.LayeredMeanLaw
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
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
open Qatlib.Concepts.FairRandomBits.FiniteCoinExecution
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.HspRecovery.RecordExtract
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LcuPostselect.ScaledLCU
open Qatlib.Concepts.LinearLearning.ConcisePipeline
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.MatrixAccess.FrameFilterProd
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.PayoffEncoding
open Qatlib.Concepts.MonteCarloMean.PayoffRotation
open Qatlib.Concepts.MpsAdaptation.MpsTransfer
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open Qatlib.Concepts.OperatorErrors.Robustness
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
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.SpectralReadout.PhaseReadout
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

/-! OQ local candidate. The actual AA success carrier preserves the
entire old workspace. Its explicit spectator query satisfies covariance
on all states, so old failed branches cannot enter the next frame. -/
set_option autoImplicit false
namespace Qatlib.PublicAmplificationCarryCandidate
open Matrix Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral WiredAdjointWordCandidate TwoFrameBridgeCandidate

variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]

noncomputable def carryFrame (H : Type) [Fintype H] [DecidableEq H] :
    Matrix (PublicFramedAmplificationCandidate.Work H) H ℂ :=
  (dilationRight (I := Bool × H) (O := Bool × H))ᴴ*encodingFiber false

theorem carry_isometry : IsIsometry (carryFrame H) :=
  Qatlib.Concepts.BlockEncoding.EncodingCore.IsIsometry.mul dilationRight_adjoint_isIsometry (encodingFiber_isIsometry false)

theorem fiber_tag (F : Matrix H I ℂ) : encodingFiber (I := H) false*F=tagFrame false F := by
  have he : prepareLift (I := H) (Qatlib.Foundations.PureStateMath.Ket false)=encodingFiber (I := H) false := by
    ext ⟨b,h⟩ i
    by_cases hi : h=i <;> cases b <;> simp [prepareLift,Qatlib.Foundations.PureStateMath.Ket,encodingFiber,hi]
  erw [← he]
  exact (tagFrame_eq false F).symm

theorem output_frame (F : Matrix H I ℂ) :
    PublicFramedAmplificationCandidate.outputFrame F=carryFrame H*F := by
  unfold carryFrame
  erw [Matrix.mul_assoc,fiber_tag]
  rfl

theorem carry_support :
    (carryFrame H)ᴴ*Projector (PublicFramedAmplificationCandidate.successSet H)=(carryFrame H)ᴴ := by
  unfold carryFrame
  erw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
  have hd : dilationRight (I := Bool × H) (O := Bool × H)*
      Projector (PublicFramedAmplificationCandidate.successSet H)=dilationRight := by
    change dilationRight*Projector (FrameSuccessFlagCandidate.successSet (Bool × H))=dilationRight
    rw [FrameSuccessFlagCandidate.success_projector]
    simp [dilationRight,Matrix.fromCols_mul_fromBlocks]
  rw [hd]

theorem carry_covariance (U : Matrix H H ℂ) :
    (carryFrame H)ᴴ*PublicFramedAmplificationCandidate.query U=U*(carryFrame H)ᴴ := by
  have hd : dilationRight (I := Bool × H) (O := Bool × H)*
      PublicFramedAmplificationCandidate.query U=parallelOracle (J := Bool) U*dilationRight := by
    simp only [PublicFramedAmplificationCandidate.query,doubledWiring,dilationRight,
      Matrix.fromCols_mul_fromBlocks,Matrix.zero_mul,Matrix.one_mul,add_zero,zero_add]
    erw [Matrix.mul_fromCols]
    simp
  unfold carryFrame
  erw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc,hd,
    ← Matrix.mul_assoc,FramedFreshKnownFactorCandidate.fiber_left,Matrix.mul_assoc]

theorem next_decoded (U : Matrix H H ℂ) (L R : Matrix H I ℂ)
    (ψ : QState (PublicFramedAmplificationCandidate.Work H)) (d : QState I) (b : ℂ)
    (hray : ProjectiveBranch (Projector (PublicFramedAmplificationCandidate.successSet H)) true ψ=
      b • (PublicFramedAmplificationCandidate.outputFrame R *ᵥ d)) :
    (PublicFramedAmplificationCandidate.outputFrame L)ᴴ *ᵥ
      (PublicFramedAmplificationCandidate.query U *ᵥ ψ)=b • (compress L U R *ᵥ d) := by
  rw [output_frame] at hray ⊢
  exact CoherentFrameTransportCandidate.decoded_transport (carryFrame H) carry_isometry _ carry_support
    _ U (carry_covariance U) L R ψ d b hray

theorem rejected_decodes_zero (U : Matrix H H ℂ) :
    (carryFrame H)ᴴ*PublicFramedAmplificationCandidate.query U*
      (1-Projector (PublicFramedAmplificationCandidate.successSet H))=0 :=
  CoherentFrameTransportCandidate.rejected_decodes_zero (carryFrame H) _ carry_support _ U (carry_covariance U)

#print axioms output_frame
#print axioms carry_support
#print axioms carry_covariance
#print axioms next_decoded
#print axioms rejected_decodes_zero
end Qatlib.PublicAmplificationCarryCandidate
