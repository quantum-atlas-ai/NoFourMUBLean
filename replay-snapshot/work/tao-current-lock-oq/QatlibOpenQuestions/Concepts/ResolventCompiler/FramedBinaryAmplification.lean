import QatlibOpenQuestions.Concepts.ResolventCompiler.FrameSuccessFlag
import QatlibOpenQuestions.Concepts.ResolventCompiler.ExpandedPreparedAmplification
import QatlibOpenQuestions.Concepts.ResolventCompiler.IsometricBinaryDecode
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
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
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LcuPostselect.ScaledLCU
open Qatlib.Concepts.LinearLearning.ConcisePipeline
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open Qatlib.Concepts.OperatorErrors.Robustness
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QueryWordCore.AdjointCircuits
open Qatlib.Concepts.RandCompile.ChannelBudget
open Qatlib.Concepts.ReferenceError.RefTraceError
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

/-! OQ local candidate. Route an actual public output frame to a binary
flag, then expand prepared AA around the entire routed prefix. The bridge
is paid inside every forward/inverse prefix call. Successful data density
is decoded along the explicit isometry, not by a free inverse gate. -/
set_option autoImplicit false
namespace Qatlib.FramedBinaryAmplificationCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral TwoFrameBridgeCandidate

variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]

noncomputable def program (F : Matrix H I ℂ) (body : List (PreparedStep H)) (j : H) (k : ℕ) :=
  ExpandedPreparedAmplificationCandidate.program (Sum.inl j) (FrameSuccessFlagCandidate.successSet H) k
    (FrameSuccessFlagCandidate.program F body)
noncomputable def outputFrame (F : Matrix H I ℂ) : Matrix (H ⊕ H) I ℂ :=
  (dilationRight (I := H) (O := H))ᴴ*F

theorem initial_probability (F : Matrix H I ℂ) (hF : IsIsometry F) (U B : Matrix H H ℂ)
    (body : List (PreparedStep H)) (j : H) :
    MeasureProb (preparedAAState
      (evaluatePrepared (doubledWiring.apply U) (doubledWiring.apply B) (FrameSuccessFlagCandidate.program F body))
      (Sum.inl j)) (FrameSuccessFlagCandidate.successSet H)=
      MeasureProb (Fᴴ *ᵥ preparedAAState (evaluatePrepared U B body) j) Finset.univ := by
  rw [← PreparedBinaryBranchCandidate.binary_mass,ProjectiveBranchMass]
  simp only [preparedAAState]
  rw [FrameSuccessFlagCandidate.program_branch]
  exact IsIsometry.measureProb_mulVec (Qatlib.Concepts.BlockEncoding.EncodingCore.IsIsometry.mul dilationRight_adjoint_isIsometry hF) _

theorem consumer (F : Matrix H I ℂ) (hF : IsIsometry F)
    (U B : Matrix H H ℂ) (hU : U ∈ Matrix.unitaryGroup H ℂ) (hB : B ∈ Matrix.unitaryGroup H ℂ)
    (body : List (PreparedStep H)) (hb : PreparedCircuitValid body) (j : H) (k : ℕ) :
    let cs := program F body j k
    PreparedCircuitValid cs ∧
      preparedDataQueries cs=(2*k+1)*preparedDataQueries body ∧
      preparedInputQueries cs=(2*k+1)*preparedInputQueries body ∧
      preparedFixedGates cs=(2*k+1)*(preparedFixedGates body+1)+2*k ∧
      evaluatePrepared (doubledWiring.apply U) (doubledWiring.apply B) (PreparedWordExpansionCandidate.adjointWord cs)=
        (evaluatePrepared (doubledWiring.apply U) (doubledWiring.apply B) cs)ᴴ ∧
      preparedDataQueries (PreparedWordExpansionCandidate.adjointWord cs)=(2*k+1)*preparedDataQueries body ∧
      preparedInputQueries (PreparedWordExpansionCandidate.adjointWord cs)=(2*k+1)*preparedInputQueries body ∧
      preparedFixedGates (PreparedWordExpansionCandidate.adjointWord cs)=(2*k+1)*(preparedFixedGates body+1)+2*k := by
  dsimp only
  have hc := ExpandedPreparedAmplificationCandidate.consumer (doubledWiring.apply U) (doubledWiring.apply B)
    (doubledWiring.unitary U hU) (doubledWiring.unitary B hB) (FrameSuccessFlagCandidate.program F body)
    (FrameSuccessFlagCandidate.program_valid F hF body hb) (Sum.inl j) (FrameSuccessFlagCandidate.successSet H) k
  dsimp only at hc
  have hn := FrameSuccessFlagCandidate.program_counts F body
  rw [hn.1,hn.2.1,hn.2.2] at hc
  exact ⟨hc.1,hc.2.2⟩

theorem decoded_output (F : Matrix H I ℂ) (hF : IsIsometry F)
    (U B : Matrix H H ℂ) (hU : U ∈ Matrix.unitaryGroup H ℂ) (hB : B ∈ Matrix.unitaryGroup H ℂ)
    (body : List (PreparedStep H)) (hb : PreparedCircuitValid body) (j : H) (θ : ℝ) (k : ℕ)
    (hθ : 0 < θ) (hθ1 : θ < Real.pi/2)
    (hprob : MeasureProb (Fᴴ *ᵥ preparedAAState (evaluatePrepared U B body) j) Finset.univ=(Real.sin θ)^2)
    (hs : 0 < ProjectiveBranchMass (Projector (FrameSuccessFlagCandidate.successSet H)) true
      (ApplyGate (evaluatePrepared (doubledWiring.apply U) (doubledWiring.apply B) (program F body j k)) (Ket (Sum.inl j)))) :
    ∃ φ : QState I, ProjectiveConditionalState (Projector (FrameSuccessFlagCandidate.successSet H)) true
        (ApplyGate (evaluatePrepared (doubledWiring.apply U) (doubledWiring.apply B) (program F body j k)) (Ket (Sum.inl j)))=
          some (outputFrame F *ᵥ φ) ∧
      Normalized φ ∧ outerProduct φ=staticLchsOutputDensity (Fᴴ *ᵥ preparedAAState (evaluatePrepared U B body) j) := by
  let dU := doubledWiring.apply U
  let dB := doubledWiring.apply B
  let S := FrameSuccessFlagCandidate.successSet H
  let A := evaluatePrepared dU dB (FrameSuccessFlagCandidate.program F body)
  have hp := FrameSuccessFlagCandidate.program_valid F hF body hb
  have hA : A ∈ Matrix.unitaryGroup (H ⊕ H) ℂ := hp.evaluate_unitary (doubledWiring.unitary U hU) (doubledWiring.unitary B hB)
  have he := (ExpandedPreparedAmplificationCandidate.consumer dU dB (doubledWiring.unitary U hU)
    (doubledWiring.unitary B hB) _ hp (Sum.inl j) S k).2.1
  have hstate : ApplyGate (evaluatePrepared dU dB (program F body j k)) (Ket (Sum.inl j))=
      PreparedBinaryBranchCandidate.state A (Sum.inl j) S k := congrArg (fun M => ApplyGate M (Ket (Sum.inl j))) he
  have hprob' : MeasureProb (preparedAAState A (Sum.inl j)) S=(Real.sin θ)^2 :=
    (initial_probability F hF U B body j).trans hprob
  have hcol : Collapse (preparedAAState A (Sum.inl j)) S=
      outputFrame F *ᵥ (Fᴴ *ᵥ preparedAAState (evaluatePrepared U B body) j) :=
    FrameSuccessFlagCandidate.program_branch F U B body j
  have hr := PreparedBinaryBranchCandidate.successful_ray A (Sum.inl j) S θ k hA hθ hθ1 hprob'
  rw [hcol] at hr
  have hE : IsIsometry (outputFrame F) := Qatlib.Concepts.BlockEncoding.EncodingCore.IsIsometry.mul dilationRight_adjoint_isIsometry hF
  rw [hstate] at hs ⊢
  exact IsometricBinaryDecodeCandidate.conditional_density _ _ _ hE _ _ hr hs

theorem uniform_success (F : Matrix H I ℂ) (hF : IsIsometry F)
    (U B : Matrix H H ℂ) (hU : U ∈ Matrix.unitaryGroup H ℂ) (hB : B ∈ Matrix.unitaryGroup H ℂ)
    (body : List (PreparedStep H)) (hb : PreparedCircuitValid body) (j : H) (θ : ℝ) (m : ℕ)
    (hm : 0 < m) (hθ : 0 < θ) (hθ1 : θ < Real.pi/2)
    (hprob : MeasureProb (Fᴴ *ᵥ preparedAAState (evaluatePrepared U B body) j) Finset.univ=(Real.sin θ)^2)
    (hwindow : 1 ≤ (m : ℝ)*Real.sin (2*θ)) :
    (1/4 : ℝ) ≤ (∑ k : Fin m, ProjectiveBranchMass (Projector (FrameSuccessFlagCandidate.successSet H)) true
      (ApplyGate (evaluatePrepared (doubledWiring.apply U) (doubledWiring.apply B) (program F body j k.val))
        (Ket (Sum.inl j))))/(m : ℝ) := by
  let A := evaluatePrepared (doubledWiring.apply U) (doubledWiring.apply B) (FrameSuccessFlagCandidate.program F body)
  have hp := FrameSuccessFlagCandidate.program_valid F hF body hb
  have hA : A ∈ Matrix.unitaryGroup (H ⊕ H) ℂ := hp.evaluate_unitary (doubledWiring.unitary U hU) (doubledWiring.unitary B hB)
  have hprob' := (initial_probability F hF U B body j).trans hprob
  have h := PreparedBinaryBranchCandidate.uniform_success A (Sum.inl j) (FrameSuccessFlagCandidate.successSet H)
    θ m hA hm hθ hθ1 hprob' hwindow
  have he (k : ℕ) : ApplyGate
      (evaluatePrepared (doubledWiring.apply U) (doubledWiring.apply B) (program F body j k)) (Ket (Sum.inl j))=
      PreparedBinaryBranchCandidate.state A (Sum.inl j) (FrameSuccessFlagCandidate.successSet H) k :=
    congrArg (fun M => ApplyGate M (Ket (Sum.inl j)))
      (ExpandedPreparedAmplificationCandidate.consumer _ _ (doubledWiring.unitary U hU) (doubledWiring.unitary B hB)
        _ hp (Sum.inl j) (FrameSuccessFlagCandidate.successSet H) k).2.1
  simpa only [he] using h

#print axioms initial_probability
#print axioms consumer
#print axioms decoded_output
#print axioms uniform_success
end Qatlib.FramedBinaryAmplificationCandidate
