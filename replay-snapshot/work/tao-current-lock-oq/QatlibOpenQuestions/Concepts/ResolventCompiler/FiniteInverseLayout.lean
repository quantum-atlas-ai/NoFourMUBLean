import QatlibOpenQuestions.Concepts.ResolventCompiler.FinitePseudoinverseSource
import QatlibOpenQuestions.Concepts.ResolventCompiler.DoubledSourceLayout
open Qatlib.Concepts.AEMeanReadout.LayeredMeanLaw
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
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.HspRecovery.RecordExtract
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LcuPostselect.ScaledLCU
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
open Qatlib.Concepts.SignalPrimitive.HermitianQSVT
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

/-! OQ source-PR candidate. Flatten the actual finite inverse's query
into a single spectator layout of the original controlled source, and
provide an explicit public spectator seed for subsequent composition. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
namespace Qatlib.FiniteInverseLayoutCandidate
open Matrix Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral WiredAdjointWordCandidate SpectatorQueryLayoutCandidate
open ControlledSourceLoweringCandidate

abbrev Spectators (S : Type) (J : ℕ) :=
  ExpandedReciprocalWalkCandidate.Spectators J × ((Bool × Bool) × ((Bool × Bool) × S))

abbrev Work (S H : Type) (J : ℕ) :=
  ExpandedReciprocalWalkCandidate.Spectators J × Extended (((Bool × Bool) × S) × H)

def sourceEquiv (S H : Type) (J : ℕ) : Spectators S J × (Bool × H) ≃ Work S H J :=
  composeEquiv (LoweredQueryLayoutCandidate.sourceEquiv ((Bool × Bool) × S) H)
    (Equiv.refl (Work S H J))

def seed {S : Type} (J : ℕ) (s : S) : Spectators S J :=
  ((none,fun _ => ()),((false,false),((false,false),s)))

variable {S H : Type} [Fintype S] [DecidableEq S] [Fintype H] [DecidableEq H]

local instance extendedDecidableEq : DecidableEq (Extended (((Bool × Bool) × S) × H)) := inferInstance

theorem source_query (J : ℕ) (U : Matrix H H ℂ) :
    parallelOracle (J := ExpandedReciprocalWalkCandidate.Spectators J)
      (loweredQuery (S := (Bool × Bool) × S) (controlOracle U))=
      (layout (sourceEquiv S H J)).apply (controlOracle U) := by
  rw [LoweredQueryLayoutCandidate.source_apply]
  exact DoubledSourceLayoutCandidate.parallel_source
    (LoweredQueryLayoutCandidate.sourceEquiv ((Bool × Bool) × S) H) (controlOracle U)

#print axioms source_query
end Qatlib.FiniteInverseLayoutCandidate
