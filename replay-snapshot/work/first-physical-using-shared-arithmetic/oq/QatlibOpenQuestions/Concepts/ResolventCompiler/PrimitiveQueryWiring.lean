import QatlibOpenQuestions.Concepts.ResolventCompiler.MergedPrimitivePort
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
OQ source-PR candidate. This proves the stated matrix-macro interface, with
supplied controlled source access and paid input accuracy. Known-gate synthesis
and the original pencil/CARE consumers retain their separate obligations.
-/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
namespace Qatlib.PrimitiveQueryWiringCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.NonNormalSpec.ResolventWord Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SignalPrimitive.PhaseFrontend Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral Qatlib.Concepts.WalshMoment.Forrelation WiredAdjointWordCandidate ControlledSourceLoweringCandidate
open SymmetrizedSourceWiringCandidate

local instance finiteFunctionDecidableEq (A B : Type) [Fintype A] [DecidableEq B] :
    DecidableEq (A → B) := Fintype.decidablePiFintype

variable {K I : Type} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]

/-- This concrete wiring is only a spectator lift and two public reindexings. -/
noncomputable def rawControlWiring : Wiring (Bool × (K × I)) (Bool × ((Bool × K) × I)) :=
  (relabelWiring (Equiv.prodCongr (Equiv.refl Bool) (Equiv.prodAssoc Bool K I).symm)).comp
    ((relabelWiring (controlSpectatorEquiv Bool (K × I)).symm).comp (parallelWiring Bool))

theorem rawControlWiring_apply (C : Matrix (Bool × (K × I)) (Bool × (K × I)) ℂ) :
    rawControlWiring.apply C=NativeAmplifiedBodyCandidate.rawControlLift C := rfl

noncomputable def directQueryWiring {m : ℕ} (a : Fin m) (L K I : Type)
    [Fintype L] [DecidableEq L] [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I] :
    Wiring (Bool × (K × I)) (Extended (Payload a L K I)) :=
  (relabelWiring (queryEquiv (Payload a L K I))).comp
    ((parallelWiring (Bool × Bool)).comp
      ((relabelWiring (controlSpectatorEquiv (Spectators a L K) (K × I)).symm).comp
        (parallelWiring (Spectators a L K))))

theorem directQueryWiring_apply {m : ℕ} (a : Fin m) (L : Type) [Fintype L] [DecidableEq L]
    (C : Matrix (Bool × (K × I)) (Bool × (K × I)) ℂ) :
    (directQueryWiring a L K I).apply C=DirectExpandedSourceCandidate.physicalQuery a L K I C := rfl

noncomputable def primitiveWiring (p : ℕ) :
    Wiring (Bool × (K × I)) (MergedPrimitivePortCandidate.Port p K I) :=
  (directQueryWiring (MergedFinitePortCandidate.anchor p) (MergedPrimitivePortCandidate.Label p)
    (Bool × K) I).comp rawControlWiring

/-- This identifies a concrete one-call interface, rather than assuming that
an arbitrary unital/star-preserving map is a one-query implementation. -/
theorem primitiveWiring_apply (p : ℕ)
    (C : Matrix (Bool × (K × I)) (Bool × (K × I)) ℂ) :
    (primitiveWiring (K := K) (I := I) p).apply C=MergedPrimitivePortCandidate.primitiveQuery p C := rfl

#print axioms primitiveWiring_apply
end Qatlib.PrimitiveQueryWiringCandidate
