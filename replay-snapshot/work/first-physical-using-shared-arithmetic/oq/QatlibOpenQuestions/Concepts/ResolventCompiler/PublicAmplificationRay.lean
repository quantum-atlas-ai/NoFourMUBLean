import QatlibOpenQuestions.Concepts.ResolventCompiler.PublicAmplificationPositiveBranch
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

/-! OQ local candidate. Every finite AA record has an exact unnormalized
successful ray, including zero records. This permits a later coherent
word to act on the full old workspace without replacing a conditional
state by a free preparation oracle. -/
set_option autoImplicit false
namespace Qatlib.PublicAmplificationRayCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral TwoFrameBridgeCandidate Qatlib.Concepts.BlockEncoding.Postselection

variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]

omit [DecidableEq H] in
theorem mass_zero_vector (ψ : QState H) (hz : MeasureProb ψ Finset.univ=0) : ψ=0 := by
  apply (stateVector_eq_zero_iff ψ).mp
  apply norm_eq_zero.mp
  apply (sq_eq_zero_iff).mp
  rw [stateVector_norm_sq,hz]

theorem framed_ray (F : Matrix H I ℂ) (hF : IsIsometry F)
    (U B : Matrix H H ℂ) (hU : U ∈ Matrix.unitaryGroup H ℂ) (hB : B ∈ Matrix.unitaryGroup H ℂ)
    (body : List (PreparedStep H)) (hb : PreparedCircuitValid body) (j : H) (θ : ℝ) (k : ℕ)
    (hθ : 0 < θ) (hθ1 : θ < Real.pi/2)
    (hprob : MeasureProb (Fᴴ *ᵥ preparedAAState (evaluatePrepared U B body) j) Finset.univ=(Real.sin θ)^2) :
    ProjectiveBranch (Projector (FrameSuccessFlagCandidate.successSet H)) true
      (ApplyGate (evaluatePrepared (doubledWiring.apply U) (doubledWiring.apply B)
        (FramedBinaryAmplificationCandidate.program F body j k)) (Ket (Sum.inl j)))=
      ((Real.sin ((2*(k : ℝ)+1)*θ)/Real.sin θ : ℝ) : ℂ) •
        (FramedBinaryAmplificationCandidate.outputFrame F *ᵥ
          (Fᴴ *ᵥ preparedAAState (evaluatePrepared U B body) j)) := by
  let dU := doubledWiring.apply U
  let dB := doubledWiring.apply B
  let S := FrameSuccessFlagCandidate.successSet H
  let A := evaluatePrepared dU dB (FrameSuccessFlagCandidate.program F body)
  have hp := FrameSuccessFlagCandidate.program_valid F hF body hb
  have hA : A ∈ Matrix.unitaryGroup (H ⊕ H) ℂ := hp.evaluate_unitary (doubledWiring.unitary U hU) (doubledWiring.unitary B hB)
  have he := (ExpandedPreparedAmplificationCandidate.consumer dU dB (doubledWiring.unitary U hU)
    (doubledWiring.unitary B hB) _ hp (Sum.inl j) S k).2.1
  have hstate : ApplyGate (evaluatePrepared dU dB (FramedBinaryAmplificationCandidate.program F body j k))
      (Ket (Sum.inl j))=PreparedBinaryBranchCandidate.state A (Sum.inl j) S k :=
    congrArg (fun M => ApplyGate M (Ket (Sum.inl j))) he
  have hprob' : MeasureProb (preparedAAState A (Sum.inl j)) S=(Real.sin θ)^2 :=
    (FramedBinaryAmplificationCandidate.initial_probability F hF U B body j).trans hprob
  have hcol : Collapse (preparedAAState A (Sum.inl j)) S=
      FramedBinaryAmplificationCandidate.outputFrame F *ᵥ (Fᴴ *ᵥ preparedAAState (evaluatePrepared U B body) j) :=
    FrameSuccessFlagCandidate.program_branch F U B body j
  have hr := PreparedBinaryBranchCandidate.successful_ray A (Sum.inl j) S θ k hA hθ hθ1 hprob'
  rw [hcol] at hr
  rw [hstate]
  exact hr

theorem public_ray (F : Matrix H I ℂ) (hF : IsIsometry F)
    (U B : Matrix H H ℂ) (hU : U ∈ Matrix.unitaryGroup H ℂ) (hB : B ∈ Matrix.unitaryGroup H ℂ)
    (body : List (PreparedStep H)) (hb : PreparedCircuitValid body) (j : H) (k : ℕ) :
    ∃ b : ℂ, ProjectiveBranch (Projector (PublicFramedAmplificationCandidate.successSet H)) true
      (ApplyGate (evaluatePrepared (PublicFramedAmplificationCandidate.query U) (PublicFramedAmplificationCandidate.query B)
        (PublicFramedAmplificationCandidate.program F body j k)) (Ket (Sum.inl (false,j))))=
      b • (PublicFramedAmplificationCandidate.outputFrame F *ᵥ
        (Fᴴ *ᵥ preparedAAState (evaluatePrepared U B body) j)) := by
  let p := MeasureProb (Fᴴ *ᵥ preparedAAState (evaluatePrepared U B body) j) Finset.univ
  by_cases hz : p=0
  · refine ⟨0,?_⟩
    rw [zero_smul]
    exact mass_zero_vector _ (PublicAmplificationPositiveBranchCandidate.raw_zero_success_zero F hF U B hU hB body hb j k hz)
  · have hp : 0 < p := lt_of_le_of_ne (measureProb_nonneg _ _) (Ne.symm hz)
    have hw := PublicAmplificationWindowCandidate.attenuated_angle p (Real.sqrt p) (Real.sqrt_pos.mpr hp)
      (Real.sq_sqrt hp.le).le (PublicFramedAmplificationCandidate.raw_probability_le_one F hF U B hU hB body hb j)
    have hm : MeasureProb ((tagFrame false F)ᴴ *ᵥ preparedAAState
        (evaluatePrepared (parallelOracle (J := Bool) U) (parallelOracle (J := Bool) B)
          (RationalFlagAttenuationCandidate.program body)) (false,j)) Finset.univ=
          (Real.sin (PublicAmplificationWindowCandidate.angle p))^2 :=
      (RationalFlagAttenuationCandidate.decoded_mass F U B body j).trans hw.2.2.1.symm
    have hr := framed_ray (tagFrame false F) (tagFrame_isIsometry false F hF)
      (parallelOracle (J := Bool) U) (parallelOracle (J := Bool) B) (parallelOracle_unitary hU) (parallelOracle_unitary hB)
      (RationalFlagAttenuationCandidate.program body) (RationalFlagAttenuationCandidate.program_valid body hb) (false,j)
      (PublicAmplificationWindowCandidate.angle p) k hw.1 hw.2.1 hm
    let gain : ℂ := ((Real.sin ((2*(k : ℝ)+1)*PublicAmplificationWindowCandidate.angle p)/
      Real.sin (PublicAmplificationWindowCandidate.angle p) : ℝ) : ℂ)
    refine ⟨gain*(3/5),?_⟩
    change _=gain • (FramedBinaryAmplificationCandidate.outputFrame (tagFrame false F) *ᵥ
      ((tagFrame false F)ᴴ *ᵥ ApplyGate _ (Ket (false,j)))) at hr
    rw [RationalFlagAttenuationCandidate.decoded_vector F U B body j,Matrix.mulVec_smul,smul_smul] at hr
    exact hr

#print axioms mass_zero_vector
#print axioms framed_ray
#print axioms public_ray
end Qatlib.PublicAmplificationRayCandidate
