import QatlibOpenQuestions.Concepts.ResolventCompiler.ActualHermitianDilation
open Qatlib.Concepts.AmplitudeCore.InvFreePhase
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.LinearCombination
open Qatlib.Concepts.BlockEncoding.Postselection
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LcuPostselect.ScaledLCU
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.MatrixAccess.FrameFilterProd
open Qatlib.Concepts.MpsAdaptation.MpsTransfer
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open Qatlib.Concepts.OperatorErrors.Robustness
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QspSimulation.WordModel
open Qatlib.Concepts.QsvtCore.LinearSystems
open Qatlib.Concepts.QsvtCore.PhaseExistence.PhaseSynthesis
open Qatlib.Concepts.QsvtCore.PolyApprox
open Qatlib.Concepts.QsvtCore.QsVtMain
open Qatlib.Concepts.QsvtCore.QueryLowerBound
open Qatlib.Concepts.QueryWordCore.AdjointCircuits
open Qatlib.Concepts.RandCompile.ChannelBudget
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.SharedAncilla.AncillaProduct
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
/-!
OQ source-PR candidate. Literal dilation and reflection words act on the
same full workspace, with no intermediate reset or projection. Repeated
words pay all body queries and known macros, including their adjoints.
-/
set_option autoImplicit false
namespace Qatlib.ActualChebyshevWalkCandidate
open Matrix Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral Polynomial
open ActualHermitianDilationCandidate ChebyshevWalkCandidate

variable {X H I : Type} [Fintype X] [DecidableEq X] [Fintype H] [DecidableEq H]
  [Fintype I] [DecidableEq I]

noncomputable def frame (L : Matrix X (Bool × H) ℂ) (F : Matrix H I ℂ) := L*doubledFrame F

noncomputable def program (L : Matrix X (Bool × H) ℂ) (F : Matrix H I ℂ)
    (body : List (AdjointStep X)) : List (AdjointStep X) :=
  .gate (ReflectionAbout (rangeProjector (frame L F))) :: ActualHermitianDilationCandidate.program L body

omit [DecidableEq I] in
theorem program_evaluate (Q : Matrix X X ℂ) (L : Matrix X (Bool × H) ℂ)
    (F : Matrix H I ℂ) (body : List (AdjointStep X)) :
    evaluate Q (program L F body)=
      walk (evaluate Q (ActualHermitianDilationCandidate.program L body)) (frame L F) := by
  rfl

theorem program_wellFormed (L : Matrix X (Bool × H) ℂ) (hL : IsIsometry L)
    (F : Matrix H I ℂ) (hF : IsIsometry F) (body : List (AdjointStep X))
    (hb : WellFormedAdjointCircuit body) : WellFormedAdjointCircuit (program L F body) := by
  have hr : IsIsometry (frame L F) := Qatlib.Concepts.BlockEncoding.EncodingCore.IsIsometry.mul hL (doubledFrame_isometry F hF)
  exact (WellFormedAdjointCircuit.gate_cons_iff _ _).mpr
    ⟨reflectionAbout_unitary (rangeProjector_isOrthogonalProjector hr),
      ActualHermitianDilationCandidate.program_wellFormed L hL body hb⟩

omit [Fintype X] [DecidableEq I] in
theorem program_counts (L : Matrix X (Bool × H) ℂ) (F : Matrix H I ℂ)
    (body : List (AdjointStep X)) :
    adjointQueryCount (program L F body)=2*adjointQueryCount body ∧
      adjointGateCount (program L F body)=2*adjointGateCount body+2 := by
  have h := ActualHermitianDilationCandidate.program_counts L body
  simp only [program,adjointQueryCount,adjointGateCount]
  omega

theorem actual_power_consumer (Q : Matrix X X ℂ) (hQ : Q ∈ Matrix.unitaryGroup X ℂ)
    (body : List (AdjointStep X)) (hb : WellFormedAdjointCircuit body)
    (L : Matrix X (Bool × H) ℂ) (hL : IsIsometry L)
    (U : Matrix H H ℂ) (hU : U ∈ Matrix.unitaryGroup H ℂ)
    (he : evaluate Q body*L=L*controlOracle U) (F : Matrix H I ℂ) (hF : IsIsometry F) (d : ℕ) :
    let cs := repeatAdjointWord (program L F body) d
    let R := frame L F
    let A := hermitianDilation (compress F U F)
    WellFormedAdjointCircuit cs ∧
      ProjectedUnitaryEncoding (aeval A (Chebyshev.T ℝ (d : ℤ))) (evaluate Q cs) R R ∧
      adjointQueryCount cs=d*(2*adjointQueryCount body) ∧
      adjointGateCount cs=d*(2*adjointGateCount body+2) ∧
      evaluate Q (adjointCircuit cs)=(evaluate Q cs)ᴴ ∧
      adjointQueryCount (adjointCircuit cs)=d*(2*adjointQueryCount body) ∧
      adjointGateCount (adjointCircuit cs)=d*(2*adjointGateCount body+2) := by
  try dsimp only
  have hd := actual_dilation Q hQ body hb L hL U hU he F hF
  try dsimp only at hd
  have hw := program_wellFormed L hL F hF body hb
  have hr := repeat_adjoint_word_semantics_cost Q (program L F body) d
  have hc := program_counts L F body
  have hp := power_encoding (evaluate Q (ActualHermitianDilationCandidate.program L body)) hd.2.1.unitary
    hd.2.2.1 (frame L F) hd.2.1.left_isometry d
  rw [show compress (frame L F) (evaluate Q (ActualHermitianDilationCandidate.program L body))
    (frame L F)=hermitianDilation (compress F U F) from hd.2.1.encoded] at hp
  have heval : evaluate Q (repeatAdjointWord (program L F body) d)=
      (walk (evaluate Q (ActualHermitianDilationCandidate.program L body)) (frame L F))^d := by
    rw [hr.1,program_evaluate]
  have hq := hr.2.1.trans (by rw [hc.1])
  have hg := hr.2.2.1.trans (by rw [hc.2])
  refine ⟨hr.2.2.2 hw,?_,hq,hg,evaluate_adjointCircuit _ _,?_,?_⟩
  · rw [heval]
    exact hp
  · simpa only [adjointQueryCount_adjointCircuit] using hq
  · simpa only [adjointGateCount_adjointCircuit] using hg

#print axioms actual_power_consumer
end Qatlib.ActualChebyshevWalkCandidate
