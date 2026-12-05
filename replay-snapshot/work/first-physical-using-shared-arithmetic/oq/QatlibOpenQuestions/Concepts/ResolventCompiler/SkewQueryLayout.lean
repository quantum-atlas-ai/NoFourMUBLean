import QatlibOpenQuestions.Concepts.ResolventCompiler.SpectatorQueryLayout
import QatlibOpenQuestions.Concepts.ResolventCompiler.SkewPrimitivePort
open Qatlib.Concepts.AEMeanReadout.LayeredMeanLaw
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
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.HspRecovery.RecordExtract
open Qatlib.Concepts.LchsSimulation.Quadrature
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LcuPostselect.ScaledLCU
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.MatrixAccess.FrameFilterProd
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.PayoffEncoding
open Qatlib.Concepts.MonteCarloMean.PayoffRotation
open Qatlib.Concepts.MpsAdaptation.MpsTransfer
open Qatlib.Concepts.NativeNumerics.PhaseSynthesis
open Qatlib.Concepts.NonNormalSpec.ResolventWord
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open Qatlib.Concepts.OperatorErrors.Robustness
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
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
open Qatlib.Concepts.SignalPrimitive.PhaseFrontend
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.SpectralReadout.PhaseReadout
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open Qatlib.Concepts.WalkSearch.Spectral
open Qatlib.Concepts.WalshMoment.Forrelation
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
OQ source-PR candidate: actual matrix-macro words retain the original supplied
controlled-source interface and all work. Public frame/guard production,
known-gate synthesis and later CARE consumers are separate obligations.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 8192
namespace Qatlib.SkewQueryLayoutCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.NonNormalSpec.ResolventWord Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SignalPrimitive.PhaseFrontend Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral Qatlib.Concepts.WalshMoment.Forrelation WiredAdjointWordCandidate SpectatorQueryLayoutCandidate
open SymmetrizedSourceWiringCandidate ControlledSourceLoweringCandidate
open PrimitiveQueryWiringCandidate MergedPrimitivePortCandidate

local instance finiteFunctionDecidableEq (A B : Type) [Fintype A] [DecidableEq B] :
    DecidableEq (A → B) := Fintype.decidablePiFintype

def frontEquiv (K I : Type) : Bool × (Bool × (K × I)) ≃ Bool × (K × (Bool × I)) :=
  (controlSpectatorEquiv Bool (K × I)).symm.trans
    (Equiv.prodCongr (Equiv.refl Bool) (SkewSourceFrontCandidate.sourceLayout K I))

def rawEquiv (K I : Type) : Bool × (Bool × (K × I)) ≃ Bool × ((Bool × K) × I) :=
  (controlSpectatorEquiv Bool (K × I)).symm.trans
    (Equiv.prodCongr (Equiv.refl Bool) (Equiv.prodAssoc Bool K I).symm)

def directEquiv {m : ℕ} (a : Fin m) (L K I : Type) :
    ((Bool × Bool) × Spectators a L K) × (Bool × (K × I)) ≃ Extended (Payload a L K I) :=
  composeEquiv (controlSpectatorEquiv (Spectators a L K) (K × I)).symm (queryEquiv (Payload a L K I))

abbrev Work (p : ℕ) (K : Type) :=
  (((Bool × Bool) × Spectators (MergedFinitePortCandidate.anchor p) (Label p) (Bool × K)) × Bool) × Bool

def sourceEquiv (p : ℕ) (K I : Type) :
    Work p K × (Bool × (K × I)) ≃ SkewPrimitivePortCandidate.SkewPort p K I :=
  composeEquiv (frontEquiv K I)
    (composeEquiv (rawEquiv K (Bool × I))
      (directEquiv (MergedFinitePortCandidate.anchor p) (Label p) (Bool × K) (Bool × I)))

variable {K I : Type} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]

theorem front_apply (C : Matrix (Bool × (K × I)) (Bool × (K × I)) ℂ) :
    (layout (frontEquiv K I)).apply C=SkewSourceFrontCandidate.liftControl C := by
  dsimp only [layout,Wiring.comp,relabelWiring,parallelWiring,SkewSourceFrontCandidate.liftControl]
  rw [relabelGate_trans]
  rfl

theorem raw_apply (C : Matrix (Bool × (K × I)) (Bool × (K × I)) ℂ) :
    (layout (rawEquiv K I)).apply C=NativeAmplifiedBodyCandidate.rawControlLift C := by
  dsimp only [layout,Wiring.comp,relabelWiring,parallelWiring,NativeAmplifiedBodyCandidate.rawControlLift]
  rw [relabelGate_trans]
  rfl

theorem direct_apply {m : ℕ} (a : Fin m) (L : Type) [Fintype L] [DecidableEq L]
    (C : Matrix (Bool × (K × I)) (Bool × (K × I)) ℂ) :
    (layout (directEquiv a L K I)).apply C=DirectExpandedSourceCandidate.physicalQuery a L K I C := by
  exact (layout_comp_apply (controlSpectatorEquiv (Spectators a L K) (K × I)).symm
    (queryEquiv (Payload a L K I)) C).symm

theorem source_apply (p : ℕ) (C : Matrix (Bool × (K × I)) (Bool × (K × I)) ℂ) :
    (layout (sourceEquiv p K I)).apply C=SkewPrimitivePortCandidate.query p C := by
  change (layout (composeEquiv (frontEquiv K I)
    (composeEquiv (rawEquiv K (Bool × I))
      (directEquiv (MergedFinitePortCandidate.anchor p) (Label p) (Bool × K) (Bool × I))))).apply C=_
  rw [← layout_comp_apply,← layout_comp_apply,front_apply,raw_apply,direct_apply]
  rfl

#print axioms source_apply
end Qatlib.SkewQueryLayoutCandidate
