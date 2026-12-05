import QatlibOpenQuestions.Concepts.ResolventCompiler.RectangularHermitianDilation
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

/-! OQ source-PR candidate. A rectangular walk and its complete controlled
access reuse one original controlled source. Both public success frames
are charged through actual reflection macros; old work is not reset. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
namespace Qatlib.RectangularSourceWalkCandidate
open Matrix Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral WiredAdjointWordCandidate
open SpectatorQueryLayoutCandidate ControlledSourceLoweringCandidate

variable {S H G I O : Type} [Fintype S] [DecidableEq S] [Fintype H] [DecidableEq H]
  [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]

local instance extendedDecidableEq : DecidableEq (Extended (((Bool × Bool) × S) × H)) := inferInstance

noncomputable def successFrame (e : S × (Bool × H) ≃ G)
    (F : Matrix G O ℂ) (R : Matrix G I ℂ) :=
  loweredFrame e*RectangularHermitianDilationCandidate.frame F R

noncomputable def walkProgram (e : S × (Bool × H) ≃ G)
    (F : Matrix G O ℂ) (R : Matrix G I ℂ) (body : List (AdjointStep G)) :
    List (AdjointStep (Extended (S × H))) :=
  .gate (ReflectionAbout (rangeProjector (successFrame e F R))) ::
    ActualHermitianDilationCandidate.program (loweredFrame e)
      (ControlledPublicSourceWordCandidate.program e body)

noncomputable def controlledProgram (e : S × (Bool × H) ≃ G)
    (F : Matrix G O ℂ) (R : Matrix G I ℂ) (body : List (AdjointStep G)) :=
  ControlledPublicSourceWordCandidate.program (LoweredQueryLayoutCandidate.sourceEquiv S H)
    (walkProgram e F R body)

theorem walk_properties (e : S × (Bool × H) ≃ G)
    (F : Matrix G O ℂ) (R : Matrix G I ℂ) (hF : IsIsometry F) (hR : IsIsometry R)
    (U : Matrix H H ℂ) (hU : U ∈ Matrix.unitaryGroup H ℂ)
    (body : List (AdjointStep G)) (hb : WellFormedAdjointCircuit body) :
    WellFormedAdjointCircuit (walkProgram e F R body) ∧
      adjointQueryCount (walkProgram e F R body)=2*adjointQueryCount body ∧
      adjointGateCount (walkProgram e F R body)=2*adjointGateCount body+4*adjointQueryCount body+2 := by
  have hc := ControlledPublicSourceWordCandidate.controlled_consumer e U hU body hb
  try dsimp only at hc
  have hr : IsIsometry (successFrame e F R) :=
    Qatlib.Concepts.BlockEncoding.EncodingCore.IsIsometry.mul hc.2.1 (RectangularHermitianDilationCandidate.frame_isometry F R hF hR)
  have hw := ActualHermitianDilationCandidate.program_wellFormed (loweredFrame e) hc.2.1 _ hc.1
  have hn := ActualHermitianDilationCandidate.program_counts (loweredFrame e)
    (ControlledPublicSourceWordCandidate.program e body)
  refine ⟨?_,?_,?_⟩
  · exact (WellFormedAdjointCircuit.gate_cons_iff _ _).mpr
      ⟨reflectionAbout_unitary (rangeProjector_isOrthogonalProjector hr),hw⟩
  · simp only [walkProgram,adjointQueryCount]
    rw [hn.1,hc.2.2.2.2.1]
  · simp only [walkProgram,adjointGateCount]
    rw [hn.2,hc.2.2.2.2.2.1]
    omega

theorem controlled_walk (e : S × (Bool × H) ≃ G)
    (F : Matrix G O ℂ) (R : Matrix G I ℂ) (hF : IsIsometry F) (hR : IsIsometry R)
    (U : Matrix H H ℂ) (hU : U ∈ Matrix.unitaryGroup H ℂ)
    (body : List (AdjointStep G)) (hb : WellFormedAdjointCircuit body) :
    let W := evaluate (loweredQuery (S := S) (controlOracle U)) (walkProgram e F R body)
    let cs := controlledProgram e F R body
    let Q := loweredQuery (S := (Bool × Bool) × S) (controlOracle U)
    let L := loweredFrame (LoweredQueryLayoutCandidate.sourceEquiv S H)
    WellFormedAdjointCircuit cs ∧ IsIsometry L ∧
      evaluate Q cs*L=L*controlOracle W ∧
      evaluate Q (adjointCircuit cs)*L=L*controlOracle Wᴴ ∧
      adjointQueryCount cs=2*adjointQueryCount body ∧
      adjointGateCount cs=2*adjointGateCount body+8*adjointQueryCount body+2 ∧
      adjointQueryCount (adjointCircuit cs)=2*adjointQueryCount body ∧
      adjointGateCount (adjointCircuit cs)=2*adjointGateCount body+8*adjointQueryCount body+2 := by
  try dsimp only
  have hw := walk_properties e F R hF hR U hU body hb
  have hc := ControlledPublicSourceWordCandidate.controlled_consumer
    (LoweredQueryLayoutCandidate.sourceEquiv S H) U hU (walkProgram e F R body) hw.1
  try dsimp only at hc
  rw [← LoweredQueryLayoutCandidate.source_apply] at hc
  rcases hc with ⟨hcs,hL,he,ha,hq,hg,hqa,hga⟩
  refine ⟨hcs,hL,he,ha,hq.trans hw.2.1,?_,hqa.trans hw.2.1,?_⟩
  · exact hg.trans (by rw [hw.2.1,hw.2.2]; omega)
  · exact hga.trans (by rw [hw.2.1,hw.2.2]; omega)

#print axioms walk_properties
#print axioms controlled_walk
end Qatlib.RectangularSourceWalkCandidate
