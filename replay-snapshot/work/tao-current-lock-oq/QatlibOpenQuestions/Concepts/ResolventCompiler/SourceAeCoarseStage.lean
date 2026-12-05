import QatlibOpenQuestions.Concepts.ResolventCompiler.SourceAeMedianStage
import QatlibOpenQuestions.Concepts.ResolventCompiler.CoarseAmplitudePacket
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

/-! OQ local candidate. The actual finite source-AE stage returns a
computable covering packet or refusal. Calibration to the physical
endpoint and fixed-source bias are proof premises, not runtime tests.
Completeness is stated separately from soundness and statistical confidence. -/
set_option autoImplicit false
namespace Qatlib.SourceAeCoarseStageCandidate
open Matrix CoarseAmplitudePacketCandidate
open scoped Classical

def result (s M k : ℕ) (f E : ℚ) (ω : Fin (2*(4*s)+1) → Fin M) : Option Packet :=
  produce f (SourceAeMedianStageCandidate.estimate (4*s) M k ω) E

def incorrect (t : ℝ) : Option Packet → Prop
  | none => False
  | some p => ¬ ((p.lower : ℝ) ≤ t ∧ t ≤ (p.upper : ℝ))
def failed (t : ℝ) (x : Option Packet) : Prop := x=none ∨ incorrect t x

private theorem physical_error (a : ℚ) (u ω ξ ε : ℝ) (E : ℚ)
    (ha : |(a : ℝ)-u| ≤ ε) (hb : |u-ω| ≤ ξ) (hE : ε+ξ ≤ (E : ℝ)) :
    |(a : ℝ)-ω| ≤ (E : ℝ) := (abs_sub_le _ _ _).trans ((add_le_add ha hb).trans hE)

variable {I : Type} [Fintype I] [DecidableEq I] {N D : ℕ}

theorem soundness (s M k : ℕ) (hM : 2 ≤ M) (e : (Fin M × (Bool × I)) ≃ Fin N)
    (O : Matrix I I ℂ) (hO : O ∈ Matrix.unitaryGroup I ℂ) (j : I) (S : Finset I) (out : Fin D)
    (ρ : Operator D) (hρ : IsDensityOperator ρ) (hk : ((2 : ℝ)⁻¹)^k ≤ 1/(M : ℝ))
    (f E : ℚ) (ω t ξ : ℝ) (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) (ht1 : t ≤ 1/8)
    (hlo : (127/128 : ℝ)*t ≤ ω) (hhi : ω ≤ (129/128 : ℝ)*t)
    (hbias : |Real.sqrt (MeasureProb (preparedAAState O j) S)-ω| ≤ ξ)
    (hE : 32/(M : ℝ)+ξ ≤ (E : ℝ)) :
    (∑ v ∈ Finset.univ.filter (fun v => incorrect t (result s M k f E v)),
      instrumentProb (SourceAeMedianStageCandidate.instrument (4*s) M (by omega) e O hO j S out) ρ v) ≤
        (2/5 : ℝ)*((2 : ℝ)^s)⁻¹ := by
  have hsub : (Finset.univ.filter (fun v => incorrect t (result s M k f E v))) ⊆
      Finset.univ.filter (fun v => 32/(M : ℝ) <
        |(SourceAeMedianStageCandidate.estimate (4*s) M k v : ℝ)-Real.sqrt (MeasureProb (preparedAAState O j) S)|) := by
    intro v hv
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    by_contra hn
    have herr := physical_error _ _ ω ξ (32/(M : ℝ)) E (not_lt.mp hn) hbias hE
    have hi := (Finset.mem_filter.mp hv).2
    cases hr : result s M k f E v with
    | none => simp [hr,incorrect] at hi
    | some p =>
      have hp := (accepted f _ E p hr).1
      have hc := raw_covers _ E ω t hω0 hω1 ht1 hlo hhi herr
      rw [← hp] at hc
      exact (show ¬ ((p.lower : ℝ) ≤ t ∧ t ≤ (p.upper : ℝ)) by simpa [hr,incorrect] using hi) hc
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => instrumentProb_nonneg _ hρ.1 v)).trans
    (SourceAeMedianStageCandidate.binary_bad_mass s M k hM e O hO j S out ρ hρ hk)

theorem completeness (s M k : ℕ) (hM : 2 ≤ M) (e : (Fin M × (Bool × I)) ≃ Fin N)
    (O : Matrix I I ℂ) (hO : O ∈ Matrix.unitaryGroup I ℂ) (j : I) (S : Finset I) (out : Fin D)
    (ρ : Operator D) (hρ : IsDensityOperator ρ) (hk : ((2 : ℝ)⁻¹)^k ≤ 1/(M : ℝ))
    (f E : ℚ) (hf : 0 < f) (ω t ξ : ℝ) (ht : 2*(f : ℝ) ≤ t) (ht1 : t ≤ 1/8)
    (hlo : (127/128 : ℝ)*t ≤ ω) (hhi : ω ≤ (129/128 : ℝ)*t)
    (hbias : |Real.sqrt (MeasureProb (preparedAAState O j) S)-ω| ≤ ξ)
    (hE : 32/(M : ℝ)+ξ ≤ (E : ℝ)) (hsmall : (E : ℝ) ≤ ω/1024) :
    (∑ v ∈ Finset.univ.filter (fun v => failed t (result s M k f E v)),
      instrumentProb (SourceAeMedianStageCandidate.instrument (4*s) M (by omega) e O hO j S out) ρ v) ≤
        (2/5 : ℝ)*((2 : ℝ)^s)⁻¹ := by
  have hfR : (0 : ℝ) < f := by exact_mod_cast hf
  have hω0 : 0 ≤ ω := by linarith
  have hω1 : ω ≤ 1 := by linarith
  have hsub : (Finset.univ.filter (fun v => failed t (result s M k f E v))) ⊆
      Finset.univ.filter (fun v => 32/(M : ℝ) <
        |(SourceAeMedianStageCandidate.estimate (4*s) M k v : ℝ)-Real.sqrt (MeasureProb (preparedAAState O j) S)|) := by
    intro v hv
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    by_contra hn
    have herr := physical_error _ _ ω ξ (32/(M : ℝ)) E (not_lt.mp hn) hbias hE
    have hr := complete f (SourceAeMedianStageCandidate.estimate (4*s) M k v) E hf ω t ht ht1 hlo hhi herr hsmall
    have hc := raw_covers _ E ω t hω0 hω1 ht1 hlo hhi herr
    have hi := (Finset.mem_filter.mp hv).2
    simp only [failed,result,hr,Option.some_ne_none,incorrect,false_or] at hi
    exact hi hc
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => instrumentProb_nonneg _ hρ.1 v)).trans
    (SourceAeMedianStageCandidate.binary_bad_mass s M k hM e O hO j S out ρ hρ hk)

#print axioms soundness
#print axioms completeness
end Qatlib.SourceAeCoarseStageCandidate
