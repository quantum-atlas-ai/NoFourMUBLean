import QatlibOpenQuestions.Concepts.ResolventCompiler.ActualChebyshevWalk
import QatlibOpenQuestions.Concepts.ResolventCompiler.LoweredQueryLayout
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
OQ source-PR candidate. Compile both the Hermitian walk and its complete
controlled access from one original supplied controlled source layout.
All old work remains arbitrary in the newest control transport.
-/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
namespace Qatlib.ControlledSourceWalkCandidate
open Matrix Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral WiredAdjointWordCandidate
open SpectatorQueryLayoutCandidate ControlledSourceLoweringCandidate
open ActualHermitianDilationCandidate

variable {S H G I : Type} [Fintype S] [DecidableEq S] [Fintype H] [DecidableEq H]
  [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]

local instance extendedDecidableEq : DecidableEq (Extended (((Bool × Bool) × S) × H)) := inferInstance

noncomputable def walkProgram (e : S × (Bool × H) ≃ G) (F : Matrix G I ℂ)
    (body : List (AdjointStep G)) : List (AdjointStep (Extended (S × H))) :=
  ActualChebyshevWalkCandidate.program (loweredFrame e) F
    (ControlledPublicSourceWordCandidate.program e body)

noncomputable def controlledProgram (e : S × (Bool × H) ≃ G) (F : Matrix G I ℂ)
    (body : List (AdjointStep G)) :=
  ControlledPublicSourceWordCandidate.program (LoweredQueryLayoutCandidate.sourceEquiv S H)
    (walkProgram e F body)

theorem walk_properties (e : S × (Bool × H) ≃ G) (F : Matrix G I ℂ) (hF : IsIsometry F)
    (O : Matrix H H ℂ) (hO : O ∈ Matrix.unitaryGroup H ℂ)
    (body : List (AdjointStep G)) (hb : WellFormedAdjointCircuit body) :
    WellFormedAdjointCircuit (walkProgram e F body) ∧
      adjointQueryCount (walkProgram e F body)=2*adjointQueryCount body ∧
      adjointGateCount (walkProgram e F body)=2*adjointGateCount body+4*adjointQueryCount body+2 := by
  have hc := ControlledPublicSourceWordCandidate.controlled_consumer e O hO body hb
  try dsimp only at hc
  have hw := ActualChebyshevWalkCandidate.program_wellFormed (loweredFrame e) hc.2.1 F hF _ hc.1
  have hn := ActualChebyshevWalkCandidate.program_counts (loweredFrame e) F
    (ControlledPublicSourceWordCandidate.program e body)
  refine ⟨hw,hn.1.trans (by rw [hc.2.2.2.2.1]),hn.2.trans ?_⟩
  rw [hc.2.2.2.2.2.1]
  omega

theorem power_encoding (e : S × (Bool × H) ≃ G) (F : Matrix G I ℂ) (hF : IsIsometry F)
    (O : Matrix H H ℂ) (hO : O ∈ Matrix.unitaryGroup H ℂ)
    (body : List (AdjointStep G)) (hb : WellFormedAdjointCircuit body) (d : ℕ) :
    let U := evaluate ((layout e).apply (controlOracle O)) body
    let Q := loweredQuery (S := S) (controlOracle O)
    let R := loweredFrame e*doubledFrame F
    ProjectedUnitaryEncoding (Polynomial.aeval (hermitianDilation (compress F U F))
      (Polynomial.Chebyshev.T ℝ (d : ℤ))) (evaluate Q (repeatAdjointWord (walkProgram e F body) d)) R R := by
  have hc := ControlledPublicSourceWordCandidate.controlled_consumer e O hO body hb
  try dsimp only at hc ⊢
  have hQ : loweredQuery (S := S) (controlOracle O) ∈ Matrix.unitaryGroup _ ℂ := by
    rw [LoweredQueryLayoutCandidate.source_apply]
    exact (layout _).unitary _ (controlOracle_unitary hO)
  have hU := hb.evaluate_unitary ((layout e).unitary _ (controlOracle_unitary hO))
  exact (ActualChebyshevWalkCandidate.actual_power_consumer _ hQ _ hc.1 _ hc.2.1 _ hU
    hc.2.2.1 F hF d).2.1

theorem controlled_walk (e : S × (Bool × H) ≃ G) (F : Matrix G I ℂ) (hF : IsIsometry F)
    (O : Matrix H H ℂ) (hO : O ∈ Matrix.unitaryGroup H ℂ)
    (body : List (AdjointStep G)) (hb : WellFormedAdjointCircuit body) :
    let W := evaluate (loweredQuery (S := S) (controlOracle O)) (walkProgram e F body)
    let cs := controlledProgram e F body
    let Q := loweredQuery (S := (Bool × Bool) × S) (controlOracle O)
    let L := loweredFrame (LoweredQueryLayoutCandidate.sourceEquiv S H)
    WellFormedAdjointCircuit cs ∧ IsIsometry L ∧
      evaluate Q cs*L=L*controlOracle W ∧
      evaluate Q (adjointCircuit cs)*L=L*controlOracle Wᴴ ∧
      adjointQueryCount cs=2*adjointQueryCount body ∧
      adjointGateCount cs=2*adjointGateCount body+8*adjointQueryCount body+2 ∧
      adjointQueryCount (adjointCircuit cs)=2*adjointQueryCount body ∧
      adjointGateCount (adjointCircuit cs)=2*adjointGateCount body+8*adjointQueryCount body+2 := by
  try dsimp only
  have hw := walk_properties e F hF O hO body hb
  have hc := ControlledPublicSourceWordCandidate.controlled_consumer
    (LoweredQueryLayoutCandidate.sourceEquiv S H) O hO (walkProgram e F body) hw.1
  try dsimp only at hc
  rw [← LoweredQueryLayoutCandidate.source_apply] at hc
  rcases hc with ⟨hcs,hL,he,ha,hq,hg,hqa,hga⟩
  refine ⟨hcs,hL,he,ha,hq.trans hw.2.1,?_,hqa.trans hw.2.1,?_⟩
  · exact hg.trans (by rw [hw.2.1,hw.2.2]; omega)
  · exact hga.trans (by rw [hw.2.1,hw.2.2]; omega)

#print axioms power_encoding
#print axioms controlled_walk
end Qatlib.ControlledSourceWalkCandidate
