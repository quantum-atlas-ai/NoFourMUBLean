import QatlibOpenQuestions.Concepts.ResolventCompiler.SourceAeCoarsePostprocess
import QatlibOpenQuestions.Concepts.ResolventCompiler.InstrumentSequentialRecords
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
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
open Qatlib.Concepts.InstrumentSeq.SeqAssoc
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LcuPostselect.ScaledLCU
open Qatlib.Concepts.LinearLearning.ConcisePipeline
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

/-! OQ local candidate. The actual coarse-stage record law feeds the
single shared rational postprocessor and its declared receipt price.
Refusals pay the full executed stage. Event bounds and expected prices
refer to this same output/charge law, without independence assumptions. -/
set_option autoImplicit false
namespace Qatlib.SourceAeCoarseReceiptCandidate
open Matrix Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw SourceAeCoarseProducerCandidate SourceAeCoarsePostprocessCandidate
open scoped Classical ENNReal

private theorem event_mass {R : Type} [Fintype R] {N D : ℕ}
    (F : Instrument R N D) (ρ : Operator N) (hρ : IsDensityOperator ρ) (E : R → Prop) :
    event (instrumentPMF F hρ) E=ENNReal.ofReal (∑ v ∈ Finset.univ.filter E, instrumentProb F ρ v) := by
  calc
    _ = ∑ v ∈ Finset.univ.filter E, ENNReal.ofReal (instrumentProb F ρ v) := by
      simp [event,expectation,tsum_fintype,instrumentPMF_apply,Finset.sum_filter,mul_ite]
    _ = _ := (ENNReal.ofReal_sum_of_nonneg (fun v _ => instrumentProb_nonneg F hρ.1 v)).symm

variable {I : Type} [Fintype I] [DecidableEq I] {N D : ℕ}
variable (s : ℕ) (f ξ : ℚ) (hf : 0 < f) (hf1 : f ≤ 1/16)
  (e : (Fin (CoarseStageScheduleCandidate.resolution f) × (Bool × I)) ≃ Fin N)
  (O : Matrix I I ℂ) (hO : O ∈ Matrix.unitaryGroup I ℂ) (j : I) (S : Finset I) (out : Fin D)
  (ρ : Operator D) (hρ : IsDensityOperator ρ) (c : Prices)

noncomputable irreducible_def receipts : CostedLaw (Option CoarseAmplitudePacketCandidate.Packet) :=
  (instrumentPMF (front s f hf hf1 e O hO j S out) hρ).map
    (fun v => let p := run s f ξ v; (p.packet,price f c p))

theorem event_result (E : Option CoarseAmplitudePacketCandidate.Packet → Prop) :
    event (receipts s f ξ hf hf1 e O hO j S out ρ hρ c) (fun z => E z.1)=
      event (instrumentPMF (front s f hf hf1 e O hO j S out) hρ) (fun v => E (result s f ξ v)) := by
  rw [receipts_def,event_map]
  apply expectation_congr
  intro v
  simp only [(fields s f ξ v).1]

theorem expected_bound :
    expectedCost (receipts s f ξ hf hf1 e O hO j S out ρ hρ c) ≤ bound s f c := by
  rw [receipts_def,expectedCost,expectation_map]
  calc
    _ ≤ expectation (instrumentPMF (front s f hf hf1 e O hO j S out) hρ) (fun _ => (bound s f c : ℝ≥0∞)) := by
      apply ENNReal.tsum_le_tsum
      intro v
      exact mul_le_mul_right (Nat.cast_le.mpr (price_bound s f ξ c v)) _
    _ = _ := expectation_const _ _

theorem soundness (ω t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1/8)
    (hlo : (127/128 : ℝ)*t ≤ ω) (hhi : ω ≤ (129/128 : ℝ)*t)
    (hbias : |Real.sqrt (MeasureProb (preparedAAState O j) S)-ω| ≤ (ξ : ℝ)) :
    event (receipts s f ξ hf hf1 e O hO j S out ρ hρ c)
      (fun z => SourceAeCoarseStageCandidate.incorrect t z.1) ≤ ENNReal.ofReal ((2/5 : ℝ)*((2 : ℝ)^s)⁻¹) := by
  rw [event_result,event_mass]
  exact ENNReal.ofReal_le_ofReal (SourceAeCoarseProducerCandidate.soundness s f ξ hf hf1 e O hO j S out ρ hρ ω t ht0 ht1 hlo hhi hbias)

theorem completeness (hξ : ξ ≤ f/4096) (ω t : ℝ) (ht : 2*(f : ℝ) ≤ t) (ht1 : t ≤ 1/8)
    (hlo : (127/128 : ℝ)*t ≤ ω) (hhi : ω ≤ (129/128 : ℝ)*t)
    (hbias : |Real.sqrt (MeasureProb (preparedAAState O j) S)-ω| ≤ (ξ : ℝ)) :
    event (receipts s f ξ hf hf1 e O hO j S out ρ hρ c)
      (fun z => SourceAeCoarseStageCandidate.failed t z.1) ≤ ENNReal.ofReal ((2/5 : ℝ)*((2 : ℝ)^s)⁻¹) := by
  rw [event_result,event_mass]
  exact ENNReal.ofReal_le_ofReal (SourceAeCoarseProducerCandidate.completeness s f ξ hf hf1 hξ e O hO j S out ρ hρ ω t ht ht1 hlo hhi hbias)

theorem zero_acceptance (hsource : Real.sqrt (MeasureProb (preparedAAState O j) S) ≤ (ξ : ℝ)) :
    event (receipts s f ξ hf hf1 e O hO j S out ρ hρ c) (fun z => z.1 ≠ none) ≤
      ENNReal.ofReal ((2/5 : ℝ)*((2 : ℝ)^s)⁻¹) := by
  rw [event_result s f ξ hf hf1 e O hO j S out ρ hρ c (fun p => p ≠ none),event_mass]
  simpa using ENNReal.ofReal_le_ofReal (SourceAeCoarseProducerCandidate.zero_acceptance s f ξ hf hf1 e O hO j S out ρ hρ hsource)

#print axioms event_result
#print axioms expected_bound
#print axioms soundness
#print axioms completeness
#print axioms zero_acceptance
end Qatlib.SourceAeCoarseReceiptCandidate
