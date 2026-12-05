import QatlibOpenQuestions.Concepts.ResolventCompiler.PublicAmplificationRay
import QatlibOpenQuestions.Concepts.ResolventCompiler.PublicAmplificationCarry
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

/-! OQ local candidate. On every actual amplified record, the binary
success mass equals the mass of the decoded output-frame vector. The
proof includes zero records and does not perform a conditional reset. -/
set_option autoImplicit false
namespace Qatlib.PublicAmplificationDecodedMassCandidate
open Matrix Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral

variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]

theorem output_isometry (F : Matrix H I ℂ) (hF : IsIsometry F) :
    IsIsometry (PublicFramedAmplificationCandidate.outputFrame F) := by
  rw [PublicAmplificationCarryCandidate.output_frame]
  exact Qatlib.Concepts.BlockEncoding.EncodingCore.IsIsometry.mul PublicAmplificationCarryCandidate.carry_isometry hF

theorem output_support (F : Matrix H I ℂ) :
    (PublicFramedAmplificationCandidate.outputFrame F)ᴴ*
      Projector (PublicFramedAmplificationCandidate.successSet H)=
        (PublicFramedAmplificationCandidate.outputFrame F)ᴴ := by
  rw [PublicAmplificationCarryCandidate.output_frame,Matrix.conjTranspose_mul,Matrix.mul_assoc,
    PublicAmplificationCarryCandidate.carry_support]

theorem decode_ray (E : Matrix H I ℂ) (hE : IsIsometry E) (P : Matrix H H ℂ) (hEP : Eᴴ*P=Eᴴ)
    (ψ : QState H) (z : QState I) (hray : ProjectiveBranch P true ψ=E *ᵥ z) : Eᴴ *ᵥ ψ=z := by
  have hp : P *ᵥ ψ=E *ᵥ z := hray
  calc
    _ = Eᴴ *ᵥ (P *ᵥ ψ) := by rw [Matrix.mulVec_mulVec,hEP]
    _ = z := by rw [hp,Matrix.mulVec_mulVec,show Eᴴ*E=1 from hE,Matrix.one_mulVec]

theorem mass_of_ray (E : Matrix H I ℂ) (hE : IsIsometry E) (P : Matrix H H ℂ) (hEP : Eᴴ*P=Eᴴ)
    (ψ : QState H) (z : QState I) (hray : ProjectiveBranch P true ψ=E *ᵥ z) :
    ProjectiveBranchMass P true ψ=MeasureProb (Eᴴ *ᵥ ψ) Finset.univ := by
  rw [decode_ray E hE P hEP ψ z hray,ProjectiveBranchMass,hray,
    Qatlib.Concepts.BlockEncoding.Postselection.Encoding.IsIsometry.measureProb_mulVec hE]

theorem mass_eq_decoded (F : Matrix H I ℂ) (hF : IsIsometry F)
    (U B : Matrix H H ℂ) (hU : U ∈ Matrix.unitaryGroup H ℂ) (hB : B ∈ Matrix.unitaryGroup H ℂ)
    (body : List (PreparedStep H)) (hb : PreparedCircuitValid body) (j : H) (k : ℕ) :
    let ψ := ApplyGate (evaluatePrepared (PublicFramedAmplificationCandidate.query U) (PublicFramedAmplificationCandidate.query B)
      (PublicFramedAmplificationCandidate.program F body j k)) (Qatlib.Foundations.PureStateMath.Ket (Sum.inl (false,j)))
    ProjectiveBranchMass (Projector (PublicFramedAmplificationCandidate.successSet H)) true ψ=
      MeasureProb ((PublicFramedAmplificationCandidate.outputFrame F)ᴴ *ᵥ ψ) Finset.univ := by
  try dsimp only
  obtain ⟨b,hray⟩ := PublicAmplificationRayCandidate.public_ray F hF U B hU hB body hb j k
  apply mass_of_ray (PublicFramedAmplificationCandidate.outputFrame F) (output_isometry F hF) _ (output_support F) _
    (b • (Fᴴ *ᵥ preparedAAState (evaluatePrepared U B body) j))
  simpa only [Matrix.mulVec_smul] using! hray

#print axioms output_isometry
#print axioms output_support
#print axioms decode_ray
#print axioms mass_of_ray
#print axioms mass_eq_decoded
end Qatlib.PublicAmplificationDecodedMassCandidate
