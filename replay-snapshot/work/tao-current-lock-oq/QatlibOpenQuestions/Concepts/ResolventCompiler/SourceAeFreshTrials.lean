import QatlibOpenQuestions.Concepts.ResolventCompiler.SourceAeInstrument
import QatlibOpenQuestions.Concepts.ResolventCompiler.FreshRecordInstrument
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

/-! OQ local candidate. The repeated actual reset/source-AE/readout
instrument has the product Born law required by classical concentration.
Every trial is freshly initialized and keeps its complete phase record. -/
set_option autoImplicit false
namespace Qatlib.SourceAeFreshTrialsCandidate
open Matrix SourceAeInstrumentCandidate

variable {I : Type} [Fintype I] [DecidableEq I] {N D : ℕ}

theorem trace_trial (M : ℕ) (hM : 2 ≤ M) (e : (Fin M × (Bool × I)) ≃ Fin N)
    (O : Matrix I I ℂ) (hO : O ∈ Matrix.unitaryGroup I ℂ) (j : I) (S : Finset I) (out : Fin D)
    (X : Operator D) (z : Fin M) :
    Matrix.trace ((trial M (by omega) e O hO j S out).branch z X)=
      ((aeLaw M O j S hO hM).prob z : ℂ)*Matrix.trace X := by
  rw [trial_branch]
  simp only [Matrix.trace_smul,(isDensityOperator_outerProduct (normalized_ket out)).2,smul_eq_mul,mul_one]
  exact mul_comm _ _

theorem actual_record_law (M : ℕ) (hM : 2 ≤ M) (e : (Fin M × (Bool × I)) ≃ Fin N)
    (O : Matrix I I ℂ) (hO : O ∈ Matrix.unitaryGroup I ℂ) (j : I) (S : Finset I) (out : Fin D)
    (L : ℕ) (ω : Fin L → Fin M) (ρ : Operator D) (hρ : IsDensityOperator ρ) :
    instrumentProb (FreshRecordInstrumentCandidate.trials (trial M (by omega) e O hO j S out) L) ρ ω=
      ∏ i : Fin L, (aeLaw M O j S hO hM).prob (ω i) :=
  FreshRecordInstrumentCandidate.probability _ _ (trace_trial M hM e O hO j S out) L ω ρ hρ

#print axioms trace_trial
#print axioms actual_record_law
end Qatlib.SourceAeFreshTrialsCandidate
