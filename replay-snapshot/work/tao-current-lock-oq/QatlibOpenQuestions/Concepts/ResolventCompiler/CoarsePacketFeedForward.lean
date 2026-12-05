import QatlibOpenQuestions.Concepts.ResolventCompiler.SourceAeCoarseReceipt
import QatlibOpenQuestions.Concepts.ResolventCompiler.SourceAeCoarseReset
import QatlibOpenQuestions.Concepts.ResolventCompiler.InstrumentRecordFeedForward
import Qatlib.Concepts.DimConditioning.EventCondition.RecordMixtures.RecordForgottenInstrument
import QatlibOpenQuestions.Concepts.ResolventCompiler.RecordAdaptiveCost
import Qatlib.Concepts.MixedInstrument.ClockBridge.MixedInstrumentClock
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.AdaptiveQuery.RawProcess
open Qatlib.Concepts.AdversaryBounds.AdvDuality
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
open Qatlib.Concepts.FairRandomBits.GeometricRetry
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.HspRecovery.RecordExtract
open Qatlib.Concepts.InstrumentSeq.SeqAssoc
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LcuPostselect.ScaledLCU
open Qatlib.Concepts.LinearLearning.ConcisePipeline
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.MixedInstrument.ClockBridge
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
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.SpectralReadout.PhaseReadout
open Qatlib.Concepts.StoppingCore.BranchCostCore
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

/-! OQ local candidate. The actual source-AE record is postprocessed
once to a packet/price receipt, then selects a quantum continuation.
The front's proved public reset identifies the receipt execution with
the same quantum joint instrument, including zero-mass records. -/
set_option autoImplicit false
namespace Qatlib.CoarsePacketFeedForwardCandidate
open Matrix Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw SourceAeCoarseProducerCandidate
open CoarseAmplitudePacketCandidate
open scoped ENNReal Classical

def goodPacket (f : ℚ) (t : ℝ) : Option Packet → Prop
  | none => False
  | some q => publicGuard f q ∧ (q.lower : ℝ) ≤ t ∧ t ≤ (q.upper : ℝ)

theorem good_iff_not_failed (s : ℕ) (f ξ : ℚ) (t : ℝ) (v : Records s f) :
    goodPacket f t (result s f ξ v) ↔ ¬SourceAeCoarseStageCandidate.failed t (result s f ξ v) := by
  cases hr : result s f ξ v with
  | none => simp [goodPacket,SourceAeCoarseStageCandidate.failed]
  | some q =>
    have hg := accepted_public s f ξ v q hr
    simp [goodPacket,SourceAeCoarseStageCandidate.failed,SourceAeCoarseStageCandidate.incorrect,hg]

variable {I : Type} [Fintype I] [DecidableEq I] {N D : ℕ}
variable (s : ℕ) (f ξ : ℚ) (hf : 0 < f) (hf1 : f ≤ 1/16)
  (e : (Fin (CoarseStageScheduleCandidate.resolution f) × (Bool × I)) ≃ Fin N)
  (O : Matrix I I ℂ) (hO : O ∈ Matrix.unitaryGroup I ℂ) (j : I) (S : Finset I) (out : Fin D)

noncomputable def joint (C : Option Packet → Instrument Bool D D) : Instrument (Records s f × Bool) D D :=
  InstrumentRecordFeedForwardCandidate.joint (front s f hf hf1 e O hO j S out) (fun v => C (result s f ξ v))

noncomputable def receipts (c : SourceAeCoarsePostprocessCandidate.Prices)
    (R : Option Packet → ClockDensity D → CostedLaw Bool) (ρ : ClockDensity D) : CostedLaw Bool :=
  bind (SourceAeCoarseReceiptCandidate.receipts s f ξ hf hf1 e O hO j S out ρ.val ρ.property c)
    (fun packet => R packet ⟨outerProduct (Ket out),isDensityOperator_outerProduct (normalized_ket out)⟩)

theorem probability_row (C : Option Packet → Instrument Bool D D) (ρ : Operator D)
    (hρ : IsDensityOperator ρ) (v : Records s f) (b : Bool) :
    instrumentProb (joint s f ξ hf hf1 e O hO j S out C) ρ (v,b)=
      instrumentProb (front s f hf hf1 e O hO j S out) ρ v*
        instrumentProb (C (result s f ξ v)) (outerProduct (Ket out)) b := by
  by_cases hv : 0 < instrumentProb (front s f hf hf1 e O hO j S out) ρ v
  · rw [joint,InstrumentRecordFeedForwardCandidate.probability_conditional _ _ _ v b hv,
      SourceAeCoarseResetCandidate.conditional s f hf hf1 e O hO j S out ρ hρ v hv]
  · have hz : instrumentProb (front s f hf hf1 e O hO j S out) ρ v=0 :=
      le_antisymm (not_lt.mp hv) (instrumentProb_nonneg _ hρ.1 v)
    have hb := (instrumentProb_eq_zero_iff (front s f hf hf1 e O hO j S out) hρ.1 v).mp hz
    rw [hz,zero_mul]
    change (Matrix.trace ((C (result s f ξ v)).branch b
      ((front s f hf hf1 e O hO j S out).branch v ρ))).re=0
    simp [hb]

theorem refusal_event (C : Option Packet → Instrument Bool D D)
    (R : Option Packet → ClockDensity D → CostedLaw Bool)
    (hR : ∀ packet σ, event (R packet σ) (fun z => z.1=false)=
      ENNReal.ofReal (instrumentProb (C packet) σ.val false))
    (c : SourceAeCoarsePostprocessCandidate.Prices) (ρ : ClockDensity D) :
    event (receipts s f ξ hf hf1 e O hO j S out c R ρ) (fun z => z.1=false)=
      ENNReal.ofReal (instrumentProb
        (Qatlib.Concepts.DimConditioning.EventCondition.RecordForgottenInstrument.forgetRecord (joint s f ξ hf hf1 e O hO j S out C)) ρ.val false) := by
  rw [receipts,Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.bind,event_bind_general]
  simp_rw [event_charge_general]
  rw [SourceAeCoarseReceiptCandidate.receipts_def,expectation_map]
  simp_rw [hR]
  rw [Qatlib.Concepts.DimConditioning.EventCondition.RecordForgottenInstrument.probability,
    ENNReal.ofReal_sum_of_nonneg (fun v _ => instrumentProb_nonneg _ ρ.property.1 (v,false))]
  simp only [expectation,tsum_fintype]
  apply Finset.sum_congr rfl
  intro v _
  simp only [(SourceAeCoarsePostprocessCandidate.fields s f ξ v).1,instrumentPMF_apply]
  rw [probability_row s f ξ hf hf1 e O hO j S out C ρ.val ρ.property v false,
    ENNReal.ofReal_mul (instrumentProb_nonneg _ ρ.property.1 v)]

theorem expected_bound (R : Option Packet → ClockDensity D → CostedLaw Bool)
    (c : SourceAeCoarsePostprocessCandidate.Prices) (ρ : ClockDensity D)
    (t : ℝ) (goodCap : Option Packet → ℝ≥0∞) (badCap ζ : ℝ≥0∞)
    (hgood : ∀ packet σ, goodPacket f t packet → expectedCost (R packet σ) ≤ goodCap packet)
    (hbad : ∀ packet σ, expectedCost (R packet σ) ≤ badCap)
    (hmass : event (SourceAeCoarseReceiptCandidate.receipts s f ξ hf hf1 e O hO j S out ρ.val ρ.property c)
      (fun z => ¬goodPacket f t z.1) ≤ ζ) :
    expectedCost (receipts s f ξ hf hf1 e O hO j S out c R ρ) ≤
      SourceAeCoarsePostprocessCandidate.bound s f c+
        expectation (SourceAeCoarseReceiptCandidate.receipts s f ξ hf hf1 e O hO j S out ρ.val ρ.property c)
          (fun z => if goodPacket f t z.1 then goodCap z.1 else 0)+ζ*badCap := by
  exact RecordAdaptiveCostCandidate.expected_bound _ _ (goodPacket f t) goodCap _ badCap ζ
    (SourceAeCoarseReceiptCandidate.expected_bound s f ξ hf hf1 e O hO j S out ρ.val ρ.property c)
    (fun packet hg => hgood packet _ hg) (fun packet _ => hbad packet _) hmass

#print axioms probability_row
#print axioms refusal_event
#print axioms good_iff_not_failed
#print axioms expected_bound
end Qatlib.CoarsePacketFeedForwardCandidate
