import QatlibOpenQuestions.Concepts.ResolventCompiler.PublicAmplificationDecodedMass
import QatlibOpenQuestions.Concepts.ResolventCompiler.CountedPublicAmplification
import QatlibOpenQuestions.Concepts.ResolventCompiler.PreparedFreshKnownFactor
import QatlibOpenQuestions.Concepts.ResolventCompiler.BalanceFactorMass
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

/-! OQ local candidate. Append a paid fresh known factor after the
whole amplified prefix. Actual binary success mass and decoded mass
agree on every earlier record, yielding the last-stage floor without
an intermediate measurement or reset. -/
set_option autoImplicit false
namespace Qatlib.AmplifiedKnownFactorStageCandidate
open Matrix Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral WiredAdjointWordCandidate TwoFrameBridgeCandidate

abbrev Work (H : Type) := Bool × PublicFramedAmplificationCandidate.Work H
variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]

noncomputable def program (F : Matrix H I ℂ) (G : Matrix (Bool × I) (Bool × I) ℂ)
    (body : List (PreparedStep H)) (j : H) (k : ℕ) :=
  PreparedFreshKnownFactorCandidate.program (PublicFramedAmplificationCandidate.outputFrame F) G
    (PublicFramedAmplificationCandidate.program F body j k)
noncomputable def query (U : Matrix H H ℂ) : Matrix (Work H) (Work H) ℂ :=
  parallelOracle (J := Bool) (PublicFramedAmplificationCandidate.query U)
noncomputable def frame (F : Matrix H I ℂ) : Matrix (Work H) I ℂ :=
  tagFrame false (PublicFramedAmplificationCandidate.outputFrame F)
def initial (j : H) : Work H := (false,Sum.inl (false,j))

theorem query_unitary (U : Matrix H H ℂ) (hU : U ∈ Matrix.unitaryGroup H ℂ) :
    query U ∈ Matrix.unitaryGroup (Work H) ℂ :=
  parallelOracle_unitary (doubledWiring.unitary _ (parallelOracle_unitary hU))

theorem frame_isometry (F : Matrix H I ℂ) (hF : IsIsometry F) : IsIsometry (frame F) :=
  tagFrame_isIsometry false _ (PublicAmplificationDecodedMassCandidate.output_isometry F hF)

theorem program_contract (F : Matrix H I ℂ) (hF : IsIsometry F)
    (G : Matrix (Bool × I) (Bool × I) ℂ) (hG : G ∈ Matrix.unitaryGroup (Bool × I) ℂ)
    (U B : Matrix H H ℂ) (hU : U ∈ Matrix.unitaryGroup H ℂ) (hB : B ∈ Matrix.unitaryGroup H ℂ)
    (body : List (PreparedStep H)) (hb : PreparedCircuitValid body) (q v g : ℕ)
    (hc : preparedDataQueries body=q ∧ preparedInputQueries body=v ∧ preparedFixedGates body=g)
    (j : H) (k : ℕ) :
    PreparedCircuitValid (program F G body j k) ∧
      preparedDataQueries (program F G body j k)=(2*k+1)*q ∧
      preparedInputQueries (program F G body j k)=(2*k+1)*v ∧
      preparedFixedGates (program F G body j k)=(2*k+1)*(g+3) := by
  have ha := CountedPublicAmplificationCandidate.consumer F hF U B hU hB body hb q v g hc j k
  have hf := PreparedFreshKnownFactorCandidate.program_counts (PublicFramedAmplificationCandidate.outputFrame F) G
    (PublicFramedAmplificationCandidate.program F body j k)
  exact ⟨PreparedFreshKnownFactorCandidate.program_valid _ (PublicAmplificationDecodedMassCandidate.output_isometry F hF)
    G hG _ ha.1,hf.1.trans ha.2.1,hf.2.1.trans ha.2.2.1,hf.2.2.trans ha.2.2.2⟩

theorem decoded_vector (F : Matrix H I ℂ) (hF : IsIsometry F)
    (G : Matrix (Bool × I) (Bool × I) ℂ) (U B : Matrix H H ℂ)
    (body : List (PreparedStep H)) (j : H) (k : ℕ) :
    (frame F)ᴴ *ᵥ ApplyGate (evaluatePrepared (query U) (query B) (program F G body j k)) (Qatlib.Foundations.PureStateMath.Ket (initial j))=
      compress (encodingFiber (I := I) false) G (encodingFiber false) *ᵥ
        ((PublicFramedAmplificationCandidate.outputFrame F)ᴴ *ᵥ
          ApplyGate (evaluatePrepared (PublicFramedAmplificationCandidate.query U) (PublicFramedAmplificationCandidate.query B)
            (PublicFramedAmplificationCandidate.program F body j k)) (Qatlib.Foundations.PureStateMath.Ket (Sum.inl (false,j)))) :=
  PreparedFreshKnownFactorCandidate.decoded_vector _ (PublicAmplificationDecodedMassCandidate.output_isometry F hF)
    G _ _ _ _

theorem raw_mass_lower (F : Matrix H I ℂ) (hF : IsIsometry F)
    (G : Matrix (Bool × I) (Bool × I) ℂ) (c : ℚ) (hc : 0 ≤ (c : ℝ)) (hc1 : (c : ℝ) ≤ 1)
    (pick : I → Bool)
    (hcorner : compress (encodingFiber (I := I) false) G (encodingFiber false)=FiniteBalanceFactorsCandidate.diagonalFactor c pick)
    (U B : Matrix H H ℂ) (hU : U ∈ Matrix.unitaryGroup H ℂ) (hB : B ∈ Matrix.unitaryGroup H ℂ)
    (body : List (PreparedStep H)) (hb : PreparedCircuitValid body) (j : H) (k : ℕ) :
    (c : ℝ)^2*ProjectiveBranchMass (Projector (PublicFramedAmplificationCandidate.successSet H)) true
      (ApplyGate (evaluatePrepared (PublicFramedAmplificationCandidate.query U) (PublicFramedAmplificationCandidate.query B)
        (PublicFramedAmplificationCandidate.program F body j k)) (Qatlib.Foundations.PureStateMath.Ket (Sum.inl (false,j)))) ≤
      MeasureProb ((frame F)ᴴ *ᵥ ApplyGate (evaluatePrepared (query U) (query B) (program F G body j k))
        (Qatlib.Foundations.PureStateMath.Ket (initial j))) Finset.univ := by
  rw [PublicAmplificationDecodedMassCandidate.mass_eq_decoded F hF U B hU hB body hb j k,
    decoded_vector F hF G U B body j k,hcorner]
  exact BalanceFactorMassCandidate.diagonal_mass_lower c hc hc1 pick _

#print axioms query_unitary
#print axioms frame_isometry
#print axioms program_contract
#print axioms decoded_vector
#print axioms raw_mass_lower
end Qatlib.AmplifiedKnownFactorStageCandidate
