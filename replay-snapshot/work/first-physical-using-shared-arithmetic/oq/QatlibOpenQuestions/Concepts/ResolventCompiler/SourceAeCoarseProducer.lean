import QatlibOpenQuestions.Concepts.ResolventCompiler.SourceAeCoarseStage
import QatlibOpenQuestions.Concepts.ResolventCompiler.CoarseStageSchedule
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

/-! OQ local candidate. One bounded actual coarse-evidence producer
uses resolution computed solely from the public resource floor. The
fixed-stage variant has no early-stopping t-dependent savings. Its
reported packet is a deterministic rational function of actual records. -/
set_option autoImplicit false
namespace Qatlib.SourceAeCoarseProducerCandidate
open Matrix CoarseAmplitudePacketCandidate CoarseStageScheduleCandidate
open scoped Classical

abbrev Records (s : ℕ) (f : ℚ) := Fin (2*(4*s)+1) → Fin (resolution f)
def result (s : ℕ) (f ξ : ℚ) (v : Records s f) : Option Packet :=
  SourceAeCoarseStageCandidate.result s (resolution f) (bits f) f (radius f ξ) v

variable {I : Type} [Fintype I] [DecidableEq I] {N D : ℕ}

noncomputable def front (s : ℕ) (f : ℚ) (hf : 0 < f) (hf1 : f ≤ 1/16)
    (e : (Fin (resolution f) × (Bool × I)) ≃ Fin N)
    (O : Matrix I I ℂ) (hO : O ∈ Matrix.unitaryGroup I ℂ) (j : I) (S : Finset I) (out : Fin D) :
    Instrument (Records s f) D D :=
  SourceAeMedianStageCandidate.instrument (4*s) (resolution f) (by have := resolution_two f hf hf1; omega) e O hO j S out

theorem soundness (s : ℕ) (f ξ : ℚ) (hf : 0 < f) (hf1 : f ≤ 1/16)
    (e : (Fin (resolution f) × (Bool × I)) ≃ Fin N)
    (O : Matrix I I ℂ) (hO : O ∈ Matrix.unitaryGroup I ℂ) (j : I) (S : Finset I) (out : Fin D)
    (ρ : Operator D) (hρ : IsDensityOperator ρ) (ω t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1/8)
    (hlo : (127/128 : ℝ)*t ≤ ω) (hhi : ω ≤ (129/128 : ℝ)*t)
    (hbias : |Real.sqrt (MeasureProb (preparedAAState O j) S)-ω| ≤ (ξ : ℝ)) :
    (∑ v ∈ Finset.univ.filter (fun v => SourceAeCoarseStageCandidate.incorrect t (result s f ξ v)),
      instrumentProb (front s f hf hf1 e O hO j S out) ρ v) ≤ (2/5 : ℝ)*((2 : ℝ)^s)⁻¹ := by
  apply SourceAeCoarseStageCandidate.soundness s (resolution f) (bits f) (resolution_two f hf hf1)
    e O hO j S out ρ hρ (scalar_precision f).le f (radius f ξ) ω t ξ
    (by linarith) (by linarith) ht1 hlo hhi hbias
  simp only [radius,Rat.cast_add,Rat.cast_div,Rat.cast_ofNat,Rat.cast_natCast,le_refl]

theorem completeness (s : ℕ) (f ξ : ℚ) (hf : 0 < f) (hf1 : f ≤ 1/16) (hξ : ξ ≤ f/4096)
    (e : (Fin (resolution f) × (Bool × I)) ≃ Fin N)
    (O : Matrix I I ℂ) (hO : O ∈ Matrix.unitaryGroup I ℂ) (j : I) (S : Finset I) (out : Fin D)
    (ρ : Operator D) (hρ : IsDensityOperator ρ) (ω t : ℝ) (ht : 2*(f : ℝ) ≤ t) (ht1 : t ≤ 1/8)
    (hlo : (127/128 : ℝ)*t ≤ ω) (hhi : ω ≤ (129/128 : ℝ)*t)
    (hbias : |Real.sqrt (MeasureProb (preparedAAState O j) S)-ω| ≤ (ξ : ℝ)) :
    (∑ v ∈ Finset.univ.filter (fun v => SourceAeCoarseStageCandidate.failed t (result s f ξ v)),
      instrumentProb (front s f hf hf1 e O hO j S out) ρ v) ≤ (2/5 : ℝ)*((2 : ℝ)^s)⁻¹ := by
  apply SourceAeCoarseStageCandidate.completeness s (resolution f) (bits f) (resolution_two f hf hf1)
    e O hO j S out ρ hρ (scalar_precision f).le f (radius f ξ) hf ω t ξ ht ht1 hlo hhi hbias
  · simp only [radius,Rat.cast_add,Rat.cast_div,Rat.cast_ofNat,Rat.cast_natCast,le_refl]
  · exact physical_small f ξ hf hf1 hξ ω t ht hlo

theorem accepted_public (s : ℕ) (f ξ : ℚ) (v : Records s f) (p : Packet)
    (h : result s f ξ v=some p) : publicGuard f p :=
  (CoarseAmplitudePacketCandidate.accepted f _ (radius f ξ) p h).2.2

theorem zero_acceptance (s : ℕ) (f ξ : ℚ) (hf : 0 < f) (hf1 : f ≤ 1/16)
    (e : (Fin (resolution f) × (Bool × I)) ≃ Fin N)
    (O : Matrix I I ℂ) (hO : O ∈ Matrix.unitaryGroup I ℂ) (j : I) (S : Finset I) (out : Fin D)
    (ρ : Operator D) (hρ : IsDensityOperator ρ)
    (hsource : Real.sqrt (MeasureProb (preparedAAState O j) S) ≤ (ξ : ℝ)) :
    (∑ v ∈ Finset.univ.filter (fun v => result s f ξ v ≠ none),
      instrumentProb (front s f hf hf1 e O hO j S out) ρ v) ≤ (2/5 : ℝ)*((2 : ℝ)^s)⁻¹ := by
  have hb : |Real.sqrt (MeasureProb (preparedAAState O j) S)-(0 : ℝ)| ≤ (ξ : ℝ) := by
    simpa only [sub_zero,abs_of_nonneg (Real.sqrt_nonneg _)] using hsource
  have hs := soundness s f ξ hf hf1 e O hO j S out ρ hρ 0 0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hb
  apply (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.univ.filter
    (fun v => SourceAeCoarseStageCandidate.incorrect 0 (result s f ξ v))) ?_
    (fun v _ _ => instrumentProb_nonneg _ hρ.1 v)).trans hs
  intro v hv
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  have hn := (Finset.mem_filter.mp hv).2
  cases hr : result s f ξ v with
  | none => exact False.elim (hn hr)
  | some p =>
    have hp : (0 : ℝ) < p.lower := by exact_mod_cast (accepted_public s f ξ v p hr).1
    change ¬ ((p.lower : ℝ) ≤ 0 ∧ 0 ≤ (p.upper : ℝ))
    exact fun h => (not_le_of_gt hp) h.1

#print axioms soundness
#print axioms completeness
#print axioms accepted_public
#print axioms zero_acceptance
end Qatlib.SourceAeCoarseProducerCandidate
