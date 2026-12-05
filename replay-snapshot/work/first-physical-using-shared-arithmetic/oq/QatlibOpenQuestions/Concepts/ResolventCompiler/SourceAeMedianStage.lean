import QatlibOpenQuestions.Concepts.ResolventCompiler.SourceAeNativeReadout
import QatlibOpenQuestions.Concepts.ResolventCompiler.NativeMedianConcentration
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

/-! OQ local candidate. One finite stage retains all actual fresh AE
records and computes their rational median. Its confidence bound is on
that same instrument's complete record law for every incoming density. -/
set_option autoImplicit false
namespace Qatlib.SourceAeMedianStageCandidate
open Matrix NativeRationalMedianCandidate
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I] {N D : ℕ}

noncomputable def instrument (r M : ℕ) (hM : 0 < M) (e : (Fin M × (Bool × I)) ≃ Fin N)
    (O : Matrix I I ℂ) (hO : O ∈ Matrix.unitaryGroup I ℂ) (j : I) (S : Finset I) (out : Fin D) :
    Instrument (Fin (2*r+1) → Fin M) D D :=
  FreshRecordInstrumentCandidate.trials (SourceAeInstrumentCandidate.trial M hM e O hO j S out) (2*r+1)

def estimate (r M k : ℕ) (ω : Fin (2*r+1) → Fin M) : ℚ :=
  median r (fun i => SourceAeNativeReadoutCandidate.readout M k (ω i))

theorem bad_mass (r M k : ℕ) (hM : 2 ≤ M) (e : (Fin M × (Bool × I)) ≃ Fin N)
    (O : Matrix I I ℂ) (hO : O ∈ Matrix.unitaryGroup I ℂ) (j : I) (S : Finset I) (out : Fin D)
    (ρ : Operator D) (hρ : IsDensityOperator ρ) (hk : ((2 : ℝ)⁻¹)^k ≤ 1/(M : ℝ)) :
    (∑ ω ∈ Finset.univ.filter (fun ω => 32/(M : ℝ) <
      |(estimate r M k ω : ℝ)-Real.sqrt (MeasureProb (preparedAAState O j) S)|),
      instrumentProb (instrument r M (by omega) e O hO j S out) ρ ω) ≤
        (2 : ℝ)^(2*r+1)*(1/5 : ℝ)^(r+1) := by
  let p := aeLaw M O j S hO hM
  let θ := Real.sqrt (MeasureProb (preparedAAState O j) S)
  let f := SourceAeNativeReadoutCandidate.readout M k
  have hg := SourceAeNativeReadoutCandidate.good_mass M k hM O hO j S hk
  have ht : (∑ z ∈ Finset.univ.filter (fun z => |(f z : ℝ)-θ| ≤ 32/(M : ℝ)), p.prob z)+
      (∑ z ∈ Finset.univ.filter (fun z => ¬ |(f z : ℝ)-θ| ≤ 32/(M : ℝ)), p.prob z)=1 := by
    rw [Finset.sum_filter_add_sum_filter_not]
    exact p.sum_one
  simp only [not_le] at ht
  have hb : (∑ z ∈ Finset.univ.filter (fun z => 32/(M : ℝ) < |(f z : ℝ)-θ|), p.prob z) ≤ (1/5 : ℝ) := by
    change (4/5 : ℝ) ≤ ∑ z ∈ Finset.univ.filter (fun z => |(f z : ℝ)-θ| ≤ 32/(M : ℝ)), p.prob z at hg
    linarith
  have h := NativeMedianConcentrationCandidate.median_tail p f r θ (32/(M : ℝ)) (by positivity) hb
  dsimp only [instrument]
  simp_rw [SourceAeFreshTrialsCandidate.actual_record_law M hM e O hO j S out (2*r+1) _ ρ hρ]
  exact h

theorem binary_bad_mass (s M k : ℕ) (hM : 2 ≤ M) (e : (Fin M × (Bool × I)) ≃ Fin N)
    (O : Matrix I I ℂ) (hO : O ∈ Matrix.unitaryGroup I ℂ) (j : I) (S : Finset I) (out : Fin D)
    (ρ : Operator D) (hρ : IsDensityOperator ρ) (hk : ((2 : ℝ)⁻¹)^k ≤ 1/(M : ℝ)) :
    (∑ ω ∈ Finset.univ.filter (fun ω => 32/(M : ℝ) <
      |(estimate (4*s) M k ω : ℝ)-Real.sqrt (MeasureProb (preparedAAState O j) S)|),
      instrumentProb (instrument (4*s) M (by omega) e O hO j S out) ρ ω) ≤
        (2/5 : ℝ)*((2 : ℝ)^s)⁻¹ :=
  (bad_mass (4*s) M k hM e O hO j S out ρ hρ hk).trans (NativeMedianConcentrationCandidate.binary_tail s)

#print axioms bad_mass
#print axioms binary_bad_mass
end Qatlib.SourceAeMedianStageCandidate
