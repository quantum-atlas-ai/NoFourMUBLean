import QatlibOpenQuestions.Concepts.ResolventCompiler.SourceAeCoarseProducer
import QatlibOpenQuestions.Concepts.ResolventCompiler.FreshRecordReset
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.LinearCombination
open Qatlib.Concepts.BlockEncoding.Postselection
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.DimConditioning.EventCondition.RecordForgottenInstrument
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.HspRecovery.RecordExtract
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LcuPostselect.ScaledLCU
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open Qatlib.Concepts.OperatorErrors.Robustness
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QuditTeleport.TeleportCore
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Qatlib.Concepts.QueryWordCore.AdjointCircuits
open Qatlib.Concepts.RandCompile.ChannelBudget
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.SpectralReadout.PhaseReadout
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

/-! OQ local candidate. The actual coarse producer discards its test
work and leaves the same declared public basis density on every
positive-probability record. This connects its packet receipts to the
state passed into the record-selected CARE continuation. -/
set_option autoImplicit false
namespace Qatlib.SourceAeCoarseResetCandidate
open Matrix SourceAeCoarseProducerCandidate CoarseStageScheduleCandidate

variable {I : Type} [Fintype I] [DecidableEq I] {N D : ℕ}

theorem conditional (s : ℕ) (f : ℚ) (hf : 0 < f) (hf1 : f ≤ 1/16)
    (e : (Fin (resolution f) × (Bool × I)) ≃ Fin N)
    (O : Matrix I I ℂ) (hO : O ∈ Matrix.unitaryGroup I ℂ) (j : I) (S : Finset I) (out : Fin D)
    (ρ : Operator D) (hρ : IsDensityOperator ρ) (v : Records s f)
    (hv : 0 < instrumentProb (front s f hf hf1 e O hO j S out) ρ v) :
    (front s f hf hf1 e O hO j S out).conditionalState ρ v hv=outerProduct (Ket out) := by
  have hM := resolution_two f hf hf1
  exact FreshRecordResetCandidate.conditional
    (SourceAeInstrumentCandidate.trial (resolution f) (by omega) e O hO j S out)
    (aeLaw (resolution f) O j S hO hM).prob (outerProduct (Ket out))
    (isDensityOperator_outerProduct (normalized_ket out))
    (SourceAeInstrumentCandidate.trial_branch (resolution f) hM e O hO j S out)
    (2*(4*s)) v ρ hρ hv

#print axioms conditional
end Qatlib.SourceAeCoarseResetCandidate
