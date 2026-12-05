import QatlibOpenQuestions.Concepts.ResolventCompiler.PublicAmplificationCarry
import QatlibOpenQuestions.Concepts.ResolventCompiler.SharedSourceLayout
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

/-! OQ local candidate. A fresh known factor acts on a public frame
after a complete two-oracle prefix. Its decoded action is valid on the
entire old state, including failure components, and its macro is paid. -/
set_option autoImplicit false
namespace Qatlib.PreparedFreshKnownFactorCandidate
open Matrix Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral WiredAdjointWordCandidate WholeWalkSourceLiftCandidate
open FramedKnownConjugationCandidate FramedFreshKnownFactorCandidate

variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]

noncomputable def program (F : Matrix H I ℂ) (G : Matrix (Bool × I) (Bool × I) ℂ)
    (body : List (PreparedStep H)) : List (PreparedStep (Bool × H)) :=
  .gate (frameUnitary (parallelFrame Bool F) G) :: PreparedWordWiringCandidate.word (parallelWiring Bool) body

theorem program_valid (F : Matrix H I ℂ) (hF : IsIsometry F)
    (G : Matrix (Bool × I) (Bool × I) ℂ) (hG : G ∈ Matrix.unitaryGroup (Bool × I) ℂ)
    (body : List (PreparedStep H)) (hb : PreparedCircuitValid body) : PreparedCircuitValid (program F G body) := by
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact frameUnitary_unitary _ (parallelFrame_isometry Bool F hF) G hG
  · exact PreparedWordWiringCandidate.word_valid (parallelWiring Bool) body hb c hc

omit [DecidableEq I] in
theorem program_counts (F : Matrix H I ℂ) (G : Matrix (Bool × I) (Bool × I) ℂ)
    (body : List (PreparedStep H)) :
    preparedDataQueries (program F G body)=preparedDataQueries body ∧
      preparedInputQueries (program F G body)=preparedInputQueries body ∧
      preparedFixedGates (program F G body)=preparedFixedGates body+1 := by
  exact PreparedWordWiringCandidate.word_counts (parallelWiring Bool) body |>.imp_right
    (fun h => ⟨h.1,congrArg (·+1) h.2⟩)

omit [DecidableEq I] in
theorem program_evaluate (F : Matrix H I ℂ) (G : Matrix (Bool × I) (Bool × I) ℂ)
    (U B : Matrix H H ℂ) (body : List (PreparedStep H)) :
    evaluatePrepared (parallelOracle (J := Bool) U) (parallelOracle (J := Bool) B) (program F G body)=
      frameUnitary (parallelFrame Bool F) G*parallelOracle (J := Bool) (evaluatePrepared U B body) := by
  change _ * evaluatePrepared ((parallelWiring Bool).apply U) ((parallelWiring Bool).apply B)
    (PreparedWordWiringCandidate.word (parallelWiring Bool) body)=_
  rw [PreparedWordWiringCandidate.evaluate_word]
  rfl

theorem factor_decode (F : Matrix H I ℂ) (hF : IsIsometry F)
    (G : Matrix (Bool × I) (Bool × I) ℂ) :
    (tagFrame false F)ᴴ*frameUnitary (parallelFrame Bool F) G*encodingFiber (I := H) false=
      compress (encodingFiber (I := I) false) G (encodingFiber false)*Fᴴ := by
  have hf : (parallelFrame Bool F)ᴴ*encodingFiber (I := H) false=encodingFiber (I := I) false*Fᴴ := by
    have ha : (parallelFrame Bool F)ᴴ=parallelFrame Bool Fᴴ := by
      simp [parallelFrame,Matrix.conjTranspose_kronecker]
    rw [ha]
    erw [parallel_fiber,PublicAmplificationCarryCandidate.fiber_tag]
  erw [← parallel_fiber F false,Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]
  erw [← Matrix.mul_assoc ((parallelFrame Bool F)ᴴ) (frameUnitary (parallelFrame Bool F) G)
    (encodingFiber (I := H) false),frameUnitary_left _ (parallelFrame_isometry Bool F hF)]
  simp only [compress,Matrix.mul_assoc]
  rw [hf]

theorem parallel_prepares (U : Matrix H H ℂ) (j : H) :
    parallelOracle (J := Bool) U *ᵥ Qatlib.Foundations.PureStateMath.Ket (false,j)=encodingFiber (I := H) false *ᵥ (U *ᵥ Qatlib.Foundations.PureStateMath.Ket j) := by
  have hk : encodingFiber (I := H) false *ᵥ Qatlib.Foundations.PureStateMath.Ket j=Qatlib.Foundations.PureStateMath.Ket (false,j) := by
    ext ⟨b,h⟩
    simp [Matrix.mulVec,dotProduct,encodingFiber,Qatlib.Foundations.PureStateMath.Ket]
  rw [← hk,Matrix.mulVec_mulVec]
  erw [SharedSourceLayoutCandidate.parallel_fiber,← Matrix.mulVec_mulVec]

theorem decoded_vector (F : Matrix H I ℂ) (hF : IsIsometry F)
    (G : Matrix (Bool × I) (Bool × I) ℂ) (U B : Matrix H H ℂ) (body : List (PreparedStep H)) (j : H) :
    (tagFrame false F)ᴴ *ᵥ ApplyGate
      (evaluatePrepared (parallelOracle (J := Bool) U) (parallelOracle (J := Bool) B) (program F G body)) (Qatlib.Foundations.PureStateMath.Ket (false,j))=
      compress (encodingFiber (I := I) false) G (encodingFiber false) *ᵥ
        (Fᴴ *ᵥ ApplyGate (evaluatePrepared U B body) (Qatlib.Foundations.PureStateMath.Ket j)) := by
  rw [program_evaluate]
  change _ *ᵥ ((_ * _) *ᵥ _)=_
  rw [← Matrix.mulVec_mulVec,parallel_prepares]
  simp only [Matrix.mulVec_mulVec]
  simp only [← Matrix.mul_assoc]
  erw [factor_decode F hF G]
  simp only [ApplyGate,Matrix.mulVec_mulVec]

theorem decoded_prepared_input (F : Matrix H I ℂ) (hF : IsIsometry F)
    (G : Matrix (Bool × I) (Bool × I) ℂ) (U B : Matrix H H ℂ) (j : H) (ψ : QState I)
    (hp : B *ᵥ Qatlib.Foundations.PureStateMath.Ket j=F *ᵥ ψ) :
    (tagFrame false F)ᴴ *ᵥ ApplyGate
      (evaluatePrepared (parallelOracle (J := Bool) U) (parallelOracle (J := Bool) B)
        (program F G [.prepareForward])) (Qatlib.Foundations.PureStateMath.Ket (false,j))=
      compress (encodingFiber (I := I) false) G (encodingFiber false) *ᵥ ψ := by
  have h := decoded_vector F hF G U B [.prepareForward] j
  simp only [evaluatePrepared,preparedInstruction,Matrix.mul_one,ApplyGate] at h
  rw [hp,Matrix.mulVec_mulVec ψ Fᴴ F,show Fᴴ*F=1 from hF,Matrix.one_mulVec] at h
  exact h

#print axioms program_valid
#print axioms program_counts
#print axioms program_evaluate
#print axioms factor_decode
#print axioms decoded_vector
#print axioms decoded_prepared_input
end Qatlib.PreparedFreshKnownFactorCandidate
