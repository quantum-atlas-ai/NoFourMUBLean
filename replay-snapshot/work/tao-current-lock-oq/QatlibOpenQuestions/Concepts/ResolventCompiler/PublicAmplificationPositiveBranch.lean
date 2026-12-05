import QatlibOpenQuestions.Concepts.ResolventCompiler.PublicFramedAmplification
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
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
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.PayoffRotation
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open Qatlib.Concepts.OperatorErrors.Robustness
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.QspSimulation.Achievability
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

/-! OQ local candidate. Positive output branches preserve the decoded
density without any public amplitude floor. Such a floor is needed for
the window's success guarantee, not for correctness of a positive
branch. The actual zero-mass endpoint is kept explicitly. -/
set_option autoImplicit false
namespace Qatlib.PublicAmplificationPositiveBranchCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral TwoFrameBridgeCandidate

variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]

theorem expanded_zero_success (U B : Matrix H H ℂ)
    (hU : U ∈ Matrix.unitaryGroup H ℂ) (hB : B ∈ Matrix.unitaryGroup H ℂ)
    (body : List (PreparedStep H)) (hb : PreparedCircuitValid body) (j : H) (S : Finset H) (k : ℕ)
    (hz : MeasureProb (preparedAAState (evaluatePrepared U B body) j) S=0) :
    ProjectiveBranchMass (Projector S) true
      (ApplyGate (evaluatePrepared U B (ExpandedPreparedAmplificationCandidate.program j S k body)) (Ket j))=0 := by
  rw [(ExpandedPreparedAmplificationCandidate.consumer U B hU hB body hb j S k).2.1]
  change ProjectiveBranchMass (Projector S) true
    (PreparedBinaryBranchCandidate.state (evaluatePrepared U B body) j S k)=0
  rw [PreparedBinaryBranchCandidate.state_eq_run _ j S k (hb.evaluate_unitary hU hB),
    (prepared_aa_endpoint_states _ j S k (hb.evaluate_unitary hU hB)).1 hz,
    PreparedBinaryBranchCandidate.binary_mass]
  exact hz

theorem framed_zero_success (F : Matrix H I ℂ) (hF : IsIsometry F)
    (U B : Matrix H H ℂ) (hU : U ∈ Matrix.unitaryGroup H ℂ) (hB : B ∈ Matrix.unitaryGroup H ℂ)
    (body : List (PreparedStep H)) (hb : PreparedCircuitValid body) (j : H) (k : ℕ)
    (hz : MeasureProb (Fᴴ *ᵥ preparedAAState (evaluatePrepared U B body) j) Finset.univ=0) :
    ProjectiveBranchMass (Projector (FrameSuccessFlagCandidate.successSet H)) true
      (ApplyGate (evaluatePrepared (doubledWiring.apply U) (doubledWiring.apply B)
        (FramedBinaryAmplificationCandidate.program F body j k)) (Ket (Sum.inl j)))=0 := by
  exact expanded_zero_success _ _ (doubledWiring.unitary U hU) (doubledWiring.unitary B hB)
    (FrameSuccessFlagCandidate.program F body) (FrameSuccessFlagCandidate.program_valid F hF body hb)
    (Sum.inl j) (FrameSuccessFlagCandidate.successSet H) k
    ((FramedBinaryAmplificationCandidate.initial_probability F hF U B body j).trans hz)

theorem raw_zero_success_zero (F : Matrix H I ℂ) (hF : IsIsometry F)
    (U B : Matrix H H ℂ) (hU : U ∈ Matrix.unitaryGroup H ℂ) (hB : B ∈ Matrix.unitaryGroup H ℂ)
    (body : List (PreparedStep H)) (hb : PreparedCircuitValid body) (j : H) (k : ℕ)
    (hz : MeasureProb (Fᴴ *ᵥ preparedAAState (evaluatePrepared U B body) j) Finset.univ=0) :
    ProjectiveBranchMass (Projector (PublicFramedAmplificationCandidate.successSet H)) true
      (ApplyGate (evaluatePrepared (PublicFramedAmplificationCandidate.query U) (PublicFramedAmplificationCandidate.query B)
        (PublicFramedAmplificationCandidate.program F body j k)) (Ket (Sum.inl (false,j))))=0 := by
  have ha := RationalFlagAttenuationCandidate.decoded_mass F U B body j
  simp only [preparedAAState] at hz
  rw [hz,mul_zero] at ha
  exact framed_zero_success (tagFrame false F) (tagFrame_isIsometry false F hF)
    (parallelOracle (J := Bool) U) (parallelOracle (J := Bool) B) (parallelOracle_unitary hU) (parallelOracle_unitary hB)
    (RationalFlagAttenuationCandidate.program body) (RationalFlagAttenuationCandidate.program_valid body hb) (false,j) k ha

theorem decoded_output_of_positive_branch (F : Matrix H I ℂ) (hF : IsIsometry F)
    (U B : Matrix H H ℂ) (hU : U ∈ Matrix.unitaryGroup H ℂ) (hB : B ∈ Matrix.unitaryGroup H ℂ)
    (body : List (PreparedStep H)) (hb : PreparedCircuitValid body) (j : H) (k : ℕ)
    (hs : 0 < ProjectiveBranchMass (Projector (PublicFramedAmplificationCandidate.successSet H)) true
      (ApplyGate (evaluatePrepared (PublicFramedAmplificationCandidate.query U) (PublicFramedAmplificationCandidate.query B)
        (PublicFramedAmplificationCandidate.program F body j k)) (Ket (Sum.inl (false,j))))) :
    ∃ φ : QState I, ProjectiveConditionalState (Projector (PublicFramedAmplificationCandidate.successSet H)) true
        (ApplyGate (evaluatePrepared (PublicFramedAmplificationCandidate.query U) (PublicFramedAmplificationCandidate.query B)
          (PublicFramedAmplificationCandidate.program F body j k)) (Ket (Sum.inl (false,j))))=
            some (PublicFramedAmplificationCandidate.outputFrame F *ᵥ φ) ∧ Normalized φ ∧
      outerProduct φ=staticLchsOutputDensity (Fᴴ *ᵥ preparedAAState (evaluatePrepared U B body) j) := by
  let p := MeasureProb (Fᴴ *ᵥ preparedAAState (evaluatePrepared U B body) j) Finset.univ
  have hp : 0 < p := by
    by_contra h
    have hz : p=0 := le_antisymm (le_of_not_gt h) (measureProb_nonneg _ _)
    have hz' := raw_zero_success_zero F hF U B hU hB body hb j k hz
    linarith
  have hw := PublicAmplificationWindowCandidate.attenuated_angle p (Real.sqrt p) (Real.sqrt_pos.mpr hp)
    (Real.sq_sqrt hp.le).le (PublicFramedAmplificationCandidate.raw_probability_le_one F hF U B hU hB body hb j)
  have hm : MeasureProb ((tagFrame false F)ᴴ *ᵥ preparedAAState
      (evaluatePrepared (parallelOracle (J := Bool) U) (parallelOracle (J := Bool) B)
        (RationalFlagAttenuationCandidate.program body)) (false,j)) Finset.univ=
        (Real.sin (PublicAmplificationWindowCandidate.angle p))^2 :=
    (RationalFlagAttenuationCandidate.decoded_mass F U B body j).trans hw.2.2.1.symm
  obtain ⟨φ,hout,hnorm,hden⟩ := FramedBinaryAmplificationCandidate.decoded_output
    (tagFrame false F) (tagFrame_isIsometry false F hF)
    (parallelOracle (J := Bool) U) (parallelOracle (J := Bool) B) (parallelOracle_unitary hU) (parallelOracle_unitary hB)
    (RationalFlagAttenuationCandidate.program body) (RationalFlagAttenuationCandidate.program_valid body hb) (false,j)
    (PublicAmplificationWindowCandidate.angle p) k hw.1 hw.2.1 hm hs
  refine ⟨φ,hout,hnorm,?_⟩
  change outerProduct φ=staticLchsOutputDensity
    ((tagFrame false F)ᴴ *ᵥ ApplyGate _ (Ket (false,j))) at hden
  rw [RationalFlagAttenuationCandidate.decoded_vector F U B body j,
    static_lchs_output_density_smul _ (3/5 : ℂ) (by norm_num)] at hden
  exact hden

#print axioms expanded_zero_success
#print axioms framed_zero_success
#print axioms raw_zero_success_zero
#print axioms decoded_output_of_positive_branch
end Qatlib.PublicAmplificationPositiveBranchCandidate
