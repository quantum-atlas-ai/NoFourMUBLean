import QatlibOpenQuestions.Concepts.ResolventCompiler.FramedBinaryAmplification
import QatlibOpenQuestions.Concepts.ResolventCompiler.RationalFlagAttenuation
import QatlibOpenQuestions.Concepts.ResolventCompiler.PublicAmplificationWindow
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

/-! OQ local candidate. Actual rational attenuation and public power-of-two
windows feed the complete framed AA word. Unknown probabilities and angles
are proof data only; the raw decoded density is retained on every positive
binary branch. Classical sampling of the finite window remains explicit. -/
set_option autoImplicit false
namespace Qatlib.PublicFramedAmplificationCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral TwoFrameBridgeCandidate

variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]

abbrev Work (H : Type) := (Bool × H) ⊕ (Bool × H)
noncomputable def query (U : Matrix H H ℂ) : Matrix (Work H) (Work H) ℂ :=
  doubledWiring.apply (parallelOracle (J := Bool) U)
noncomputable def program (F : Matrix H I ℂ) (body : List (PreparedStep H)) (j : H) (k : ℕ) :=
  FramedBinaryAmplificationCandidate.program (tagFrame false F) (RationalFlagAttenuationCandidate.program body) (false,j) k
noncomputable def outputFrame (F : Matrix H I ℂ) : Matrix (Work H) I ℂ :=
  FramedBinaryAmplificationCandidate.outputFrame (tagFrame false F)
def successSet (H : Type) [Fintype H] := FrameSuccessFlagCandidate.successSet (Bool × H)

theorem raw_probability_le_one (F : Matrix H I ℂ) (hF : IsIsometry F)
    (U B : Matrix H H ℂ) (hU : U ∈ Matrix.unitaryGroup H ℂ) (hB : B ∈ Matrix.unitaryGroup H ℂ)
    (body : List (PreparedStep H)) (hb : PreparedCircuitValid body) (j : H) :
    MeasureProb (Fᴴ *ᵥ preparedAAState (evaluatePrepared U B body) j) Finset.univ ≤ 1 := by
  have hv := (FrameSuccessFlagCandidate.program_valid F hF body hb).evaluate_unitary
    (doubledWiring.unitary U hU) (doubledWiring.unitary B hB)
  have h := measureProb_le_one (normalized_applyGate hv (normalized_ket (Sum.inl j)))
    (FrameSuccessFlagCandidate.successSet H)
  change MeasureProb (preparedAAState _ (Sum.inl j)) _ ≤ 1 at h
  rwa [FramedBinaryAmplificationCandidate.initial_probability F hF U B body j] at h

theorem consumer (F : Matrix H I ℂ) (hF : IsIsometry F)
    (U B : Matrix H H ℂ) (hU : U ∈ Matrix.unitaryGroup H ℂ) (hB : B ∈ Matrix.unitaryGroup H ℂ)
    (body : List (PreparedStep H)) (hb : PreparedCircuitValid body) (j : H) (k : ℕ) :
    let cs := program F body j k
    PreparedCircuitValid cs ∧
      preparedDataQueries cs=(2*k+1)*preparedDataQueries body ∧
      preparedInputQueries cs=(2*k+1)*preparedInputQueries body ∧
      preparedFixedGates cs=(2*k+1)*(preparedFixedGates body+2)+2*k ∧
      evaluatePrepared (query U) (query B) (PreparedWordExpansionCandidate.adjointWord cs)=(evaluatePrepared (query U) (query B) cs)ᴴ := by
  have h := FramedBinaryAmplificationCandidate.consumer (tagFrame false F) (tagFrame_isIsometry false F hF)
    (parallelOracle (J := Bool) U) (parallelOracle (J := Bool) B) (parallelOracle_unitary hU) (parallelOracle_unitary hB)
    (RationalFlagAttenuationCandidate.program body) (RationalFlagAttenuationCandidate.program_valid body hb) (false,j) k
  dsimp only at h ⊢
  have hn := RationalFlagAttenuationCandidate.program_counts body
  rw [hn.1,hn.2.1,hn.2.2] at h
  refine ⟨h.1,h.2.1,h.2.2.1,?_,h.2.2.2.2.1⟩
  simpa [Nat.add_assoc] using! h.2.2.2.1

theorem uniform_success (F : Matrix H I ℂ) (hF : IsIsometry F)
    (U B : Matrix H H ℂ) (hU : U ∈ Matrix.unitaryGroup H ℂ) (hB : B ∈ Matrix.unitaryGroup H ℂ)
    (body : List (PreparedStep H)) (hb : PreparedCircuitValid body) (j : H)
    (a : ℚ) (ha : 0 < a) (ha1 : a ≤ 1)
    (hlow : (a : ℝ)^2 ≤ MeasureProb (Fᴴ *ᵥ preparedAAState (evaluatePrepared U B body) j) Finset.univ) :
    (1/4 : ℝ) ≤ (∑ k : Fin (PublicAmplificationWindowCandidate.size a),
      ProjectiveBranchMass (Projector (successSet H)) true
        (ApplyGate (evaluatePrepared (query U) (query B) (program F body j k.val)) (Ket (Sum.inl (false,j)))))/
      (PublicAmplificationWindowCandidate.size a : ℝ) := by
  let p := MeasureProb (Fᴴ *ᵥ preparedAAState (evaluatePrepared U B body) j) Finset.univ
  have hw := PublicAmplificationWindowCandidate.window_budget a ha ha1 p hlow
    (raw_probability_le_one F hF U B hU hB body hb j)
  have hm : MeasureProb ((tagFrame false F)ᴴ *ᵥ preparedAAState
      (evaluatePrepared (parallelOracle (J := Bool) U) (parallelOracle (J := Bool) B)
        (RationalFlagAttenuationCandidate.program body)) (false,j)) Finset.univ=
        (Real.sin (PublicAmplificationWindowCandidate.angle p))^2 :=
    (RationalFlagAttenuationCandidate.decoded_mass F U B body j).trans hw.2.2.1.symm
  exact FramedBinaryAmplificationCandidate.uniform_success (tagFrame false F) (tagFrame_isIsometry false F hF)
    (parallelOracle (J := Bool) U) (parallelOracle (J := Bool) B) (parallelOracle_unitary hU) (parallelOracle_unitary hB)
    (RationalFlagAttenuationCandidate.program body) (RationalFlagAttenuationCandidate.program_valid body hb) (false,j)
    (PublicAmplificationWindowCandidate.angle p) (PublicAmplificationWindowCandidate.size a)
    (PublicAmplificationWindowCandidate.size_bounds a ha ha1).1 hw.1 hw.2.1 hm hw.2.2.2

theorem decoded_output (F : Matrix H I ℂ) (hF : IsIsometry F)
    (U B : Matrix H H ℂ) (hU : U ∈ Matrix.unitaryGroup H ℂ) (hB : B ∈ Matrix.unitaryGroup H ℂ)
    (body : List (PreparedStep H)) (hb : PreparedCircuitValid body) (j : H)
    (a : ℚ) (ha : 0 < a) (ha1 : a ≤ 1)
    (hlow : (a : ℝ)^2 ≤ MeasureProb (Fᴴ *ᵥ preparedAAState (evaluatePrepared U B body) j) Finset.univ)
    (k : ℕ) (hs : 0 < ProjectiveBranchMass (Projector (successSet H)) true
      (ApplyGate (evaluatePrepared (query U) (query B) (program F body j k)) (Ket (Sum.inl (false,j))))) :
    ∃ φ : QState I, ProjectiveConditionalState (Projector (successSet H)) true
        (ApplyGate (evaluatePrepared (query U) (query B) (program F body j k)) (Ket (Sum.inl (false,j))))=
          some (outputFrame F *ᵥ φ) ∧ Normalized φ ∧
      outerProduct φ=staticLchsOutputDensity (Fᴴ *ᵥ preparedAAState (evaluatePrepared U B body) j) := by
  let p := MeasureProb (Fᴴ *ᵥ preparedAAState (evaluatePrepared U B body) j) Finset.univ
  have hw := PublicAmplificationWindowCandidate.window_budget a ha ha1 p hlow
    (raw_probability_le_one F hF U B hU hB body hb j)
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
  have hv := RationalFlagAttenuationCandidate.decoded_vector F U B body j
  change outerProduct φ=staticLchsOutputDensity
    ((tagFrame false F)ᴴ *ᵥ ApplyGate _ (Ket (false,j))) at hden
  rw [hv,static_lchs_output_density_smul _ (3/5 : ℂ) (by norm_num)] at hden
  exact hden

#print axioms raw_probability_le_one
#print axioms consumer
#print axioms uniform_success
#print axioms decoded_output
end Qatlib.PublicFramedAmplificationCandidate
