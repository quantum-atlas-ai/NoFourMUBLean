import QatlibOpenQuestions.Concepts.ResolventCompiler.TwoFrameBridge
import QatlibOpenQuestions.Concepts.ResolventCompiler.PreparedWordWiring
import QatlibOpenQuestions.Concepts.ResolventCompiler.PreparedBinaryBranch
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

/-! OQ local candidate. The explicit public frame bridge converts an
arbitrary output-frame projection into a single right-summand success
flag. No complementary basis is selected, and no data label is measured. -/
set_option autoImplicit false
namespace Qatlib.FrameSuccessFlagCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral Qatlib.Concepts.BlockEncoding.Postselection TwoFrameBridgeCandidate

variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]

def successSet (H : Type) [Fintype H] : Finset (H ⊕ H) :=
  Finset.univ.filter (fun x => x.isRight)

omit [Fintype I] [DecidableEq I] in
theorem success_projector : Projector (successSet H)=
    (Matrix.fromBlocks 0 0 0 1 : Matrix (H ⊕ H) (H ⊕ H) ℂ) := by
  ext x y
  cases x <;> cases y <;> simp [Projector,successSet,Matrix.one_apply,Matrix.diagonal_apply]

omit [Fintype I] [DecidableEq I] in
theorem left_embed (ψ : QState H) : (dilationLeft (I := H) (O := H))ᴴ *ᵥ ψ=Sum.elim ψ (0 : QState H) := by
  simp [dilationLeft,Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose]

omit [Fintype I] [DecidableEq I] in
theorem right_embed (ψ : QState H) : (dilationRight (I := H) (O := H))ᴴ *ᵥ ψ=Sum.elim (0 : QState H) ψ := by
  simp [dilationRight,Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose]

omit [DecidableEq I] in
theorem successful_branch (F : Matrix H I ℂ) (ψ : QState H) :
    ProjectiveBranch (Projector (successSet H)) true
      (bridge F F *ᵥ ((dilationLeft (I := H) (O := H))ᴴ *ᵥ ψ))=
      (dilationRight (I := H) (O := H))ᴴ *ᵥ (rangeProjector F *ᵥ ψ) := by
  rw [left_embed,right_embed]
  simp [ProjectiveBranch,ApplyGate,success_projector,bridge,Matrix.fromBlocks_mulVec,rangeProjector]

omit [DecidableEq I] in
theorem success_mass (F : Matrix H I ℂ) (ψ : QState H) :
    ProjectiveBranchMass (Projector (successSet H)) true
      (bridge F F *ᵥ ((dilationLeft (I := H) (O := H))ᴴ *ᵥ ψ))=
      ProjectiveBranchMass (rangeProjector F) true ψ := by
  rw [ProjectiveBranchMass,successful_branch]
  rw [IsIsometry.measureProb_mulVec dilationRight_adjoint_isIsometry]
  rfl

omit [DecidableEq I] in
theorem decoded_branch (F R : Matrix H I ℂ) (U : Matrix H H ℂ) (ψ : QState I) :
    ProjectiveBranch (Projector (successSet H)) true
      (bridge F F *ᵥ ((dilationLeft (I := H) (O := H))ᴴ *ᵥ (U *ᵥ (R *ᵥ ψ))))=
      ((dilationRight (I := H) (O := H))ᴴ*F) *ᵥ postselectionVector U F R ψ := by
  rw [successful_branch]
  simp only [rangeProjector,postselectionVector,compress,Matrix.mulVec_mulVec,Matrix.mul_assoc]

noncomputable def program (F : Matrix H I ℂ) (body : List (PreparedStep H)) :=
  ([.gate (bridge F F)] : List (PreparedStep (H ⊕ H))) ++
    PreparedWordWiringCandidate.word doubledWiring body

omit [DecidableEq I] in
theorem program_evaluate (F : Matrix H I ℂ) (U B : Matrix H H ℂ) (body : List (PreparedStep H)) :
    evaluatePrepared (doubledWiring.apply U) (doubledWiring.apply B) (program F body)=
      bridge F F*doubledWiring.apply (evaluatePrepared U B body) := by
  rw [program,evaluatePrepared_append,PreparedWordWiringCandidate.evaluate_word]
  simp only [evaluatePrepared,preparedInstruction,Matrix.mul_one]

theorem program_valid (F : Matrix H I ℂ) (hF : IsIsometry F) (body : List (PreparedStep H))
    (hb : PreparedCircuitValid body) : PreparedCircuitValid (program F body) := by
  have hw := PreparedWordWiringCandidate.word_valid doubledWiring body hb
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · have he : c=PreparedStep.gate (bridge F F) := List.mem_singleton.mp hc
    subst c
    exact bridge_unitary F F hF hF
  · exact hw c hc

omit [DecidableEq I] in
theorem program_counts (F : Matrix H I ℂ) (body : List (PreparedStep H)) :
    preparedDataQueries (program F body)=preparedDataQueries body ∧
      preparedInputQueries (program F body)=preparedInputQueries body ∧
      preparedFixedGates (program F body)=preparedFixedGates body+1 := by
  have hw := PreparedWordWiringCandidate.word_counts (doubledWiring (H := H)) body
  obtain ⟨hq,hb,hg⟩ := preparedCounts_append ([.gate (bridge F F)] : List (PreparedStep (H ⊕ H)))
    (PreparedWordWiringCandidate.word doubledWiring body)
  simp only [program,hq,hb,hg,preparedDataQueries,preparedInputQueries,preparedFixedGates,hw.1,hw.2.1,hw.2.2]
  omega

omit [Fintype I] [DecidableEq I] in
theorem doubled_ket (A : Matrix H H ℂ) (j : H) :
    doubledWiring.apply A *ᵥ Ket (Sum.inl j)=
      (dilationLeft (I := H) (O := H))ᴴ *ᵥ (A *ᵥ Ket j) := by
  have hk : (Ket (Sum.inl j) : QState (H ⊕ H))=Sum.elim (Ket j) (0 : QState H) := by
    ext x
    cases x <;> simp [Qatlib.Foundations.PureStateMath.Ket]
  rw [hk,left_embed]
  simp [doubledWiring,Matrix.fromBlocks_mulVec]

omit [DecidableEq I] in
theorem program_state (F : Matrix H I ℂ) (U B : Matrix H H ℂ) (body : List (PreparedStep H)) (j : H) :
    ApplyGate (evaluatePrepared (doubledWiring.apply U) (doubledWiring.apply B) (program F body)) (Ket (Sum.inl j))=
      bridge F F *ᵥ ((dilationLeft (I := H) (O := H))ᴴ *ᵥ (evaluatePrepared U B body *ᵥ Ket j)) := by
  rw [program_evaluate]
  change (bridge F F*doubledWiring.apply (evaluatePrepared U B body)) *ᵥ Ket (Sum.inl j)=_
  rw [← Matrix.mulVec_mulVec,doubled_ket]

omit [DecidableEq I] in
theorem program_branch (F : Matrix H I ℂ) (U B : Matrix H H ℂ) (body : List (PreparedStep H)) (j : H) :
    ProjectiveBranch (Projector (successSet H)) true
      (ApplyGate (evaluatePrepared (doubledWiring.apply U) (doubledWiring.apply B) (program F body)) (Ket (Sum.inl j)))=
      ((dilationRight (I := H) (O := H))ᴴ*F) *ᵥ (Fᴴ *ᵥ (evaluatePrepared U B body *ᵥ Ket j)) := by
  rw [program_state,successful_branch]
  simp only [rangeProjector,Matrix.mulVec_mulVec,Matrix.mul_assoc]

#print axioms successful_branch
#print axioms success_mass
#print axioms decoded_branch
#print axioms program_evaluate
#print axioms program_valid
#print axioms program_counts
#print axioms program_branch
end Qatlib.FrameSuccessFlagCandidate
