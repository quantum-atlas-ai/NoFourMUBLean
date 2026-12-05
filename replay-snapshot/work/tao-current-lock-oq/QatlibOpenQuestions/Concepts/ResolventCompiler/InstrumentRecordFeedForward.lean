module

public import QatlibOpenQuestions.Concepts.ResolventCompiler.SequentialConditionalState

@[expose] public section

open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.QuditTeleport.TeleportCore
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection

/-! OQ local candidate. A genuine coarse-record instrument selects a
record-dependent binary consumer. The joint instrument retains the
coarse quantum branch, including zero-mass rows. Conditional output and
refusal bounds transport without a record/measurement independence claim. -/
set_option autoImplicit false
namespace Qatlib.InstrumentRecordFeedForwardCandidate
open Matrix
open scoped ComplexOrder

variable {R : Type} [Fintype R] {N D : ℕ}

noncomputable def joint (F : Instrument R N D) (T : R → Instrument Bool D D) : Instrument (R × Bool) N D :=
  Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofBranches (fun z => ((T z.1).branch z.2).comp (F.branch z.1))
    (fun z => ((T z.1).cp z.2).comp (F.cp z.1)) (by
      intro X
      change Matrix.trace (∑ z : R × Bool, (T z.1).branch z.2 (F.branch z.1 X))=Matrix.trace X
      rw [Fintype.sum_prod_type,Matrix.trace_sum]
      simp_rw [(T _).total]
      rw [← Matrix.trace_sum,F.total])

theorem branch (F : Instrument R N D) (T : R → Instrument Bool D D) (ρ : Operator N) (r : R) (b : Bool) :
    (joint F T).branch (r,b) ρ=(T r).branch b (F.branch r ρ) := rfl

theorem marginal (F : Instrument R N D) (T : R → Instrument Bool D D) (ρ : Operator N) (r : R) :
    instrumentProb (joint F T) ρ (r,true)+instrumentProb (joint F T) ρ (r,false)=instrumentProb F ρ r := by
  change instrumentProb (T r) (F.branch r ρ) true+instrumentProb (T r) (F.branch r ρ) false=_
  simpa only [Fintype.sum_bool] using! sum_instrumentProb (T r) (F.branch r ρ)

theorem probability_conditional (F : Instrument R N D) (T : R → Instrument Bool D D)
    (ρ : Operator N) (r : R) (b : Bool) (hr : 0 < instrumentProb F ρ r) :
    instrumentProb (joint F T) ρ (r,b)=
      instrumentProb F ρ r*instrumentProb (T r) (F.conditionalState ρ r hr) b := by
  change instrumentProb (T r) (F.branch r ρ) b=_
  rw [← (Qatlib.Concepts.QuditTeleport.TeleportCore.Instrument.conditionalState_reconstruction F ρ r hr).1,
    instrumentProb_smul_ofReal]

theorem positive_front (F : Instrument R N D) (T : R → Instrument Bool D D)
    (ρ : Operator N) (hρ : IsDensityOperator ρ) (r : R) (b : Bool)
    (hp : 0 < instrumentProb (joint F T) ρ (r,b)) : 0 < instrumentProb F ρ r := by
  have hm := marginal F T ρ r
  have ht := instrumentProb_nonneg (joint F T) hρ.1 (r,true)
  have hf := instrumentProb_nonneg (joint F T) hρ.1 (r,false)
  cases b <;> linarith

theorem conditional (F : Instrument R N D) (T : R → Instrument Bool D D)
    (ρ : Operator N) (hρ : IsDensityOperator ρ) (r : R) (b : Bool)
    (hp : 0 < instrumentProb (joint F T) ρ (r,b)) :
    ∃ hr : 0 < instrumentProb F ρ r, ∃ hb : 0 < instrumentProb (T r) (F.conditionalState ρ r hr) b,
      (joint F T).conditionalState ρ (r,b) hp=(T r).conditionalState (F.conditionalState ρ r hr) b hb := by
  have hr := positive_front F T ρ hρ r b hp
  have hmass := probability_conditional F T ρ r b hr
  have hb : 0 < instrumentProb (T r) (F.conditionalState ρ r hr) b := by
    nlinarith
  refine ⟨hr,hb,?_⟩
  have hne : ((instrumentProb F ρ r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hr
  change (((instrumentProb (joint F T) ρ (r,b) : ℝ) : ℂ)⁻¹) • (T r).branch b (F.branch r ρ)=_
  rw [hmass,← (Qatlib.Concepts.QuditTeleport.TeleportCore.Instrument.conditionalState_reconstruction F ρ r hr).1,
    map_smul,smul_smul,
    Complex.ofReal_mul,_root_.mul_inv_rev]
  simp only [mul_assoc,inv_mul_cancel₀ hne,mul_one]
  rfl

theorem refusal (F : Instrument R N D) (T : R → Instrument Bool D D)
    (ρ : Operator N) (hρ : IsDensityOperator ρ) (r : R) (δ : ℝ)
    (hfail : ∀ σ : Operator D, IsDensityOperator σ → instrumentProb (T r) σ false ≤ δ) :
    instrumentProb (joint F T) ρ (r,false) ≤
      δ*(instrumentProb (joint F T) ρ (r,true)+instrumentProb (joint F T) ρ (r,false)) := by
  rw [marginal]
  by_cases hr : 0 < instrumentProb F ρ r
  · rw [probability_conditional F T ρ r false hr]
    have hc := (Qatlib.Concepts.QuditTeleport.TeleportCore.Instrument.conditionalState_reconstruction F ρ r hr).2 hρ
    exact (mul_le_mul_of_nonneg_left (hfail _ hc) hr.le).trans_eq (mul_comm _ _)
  · have hz : instrumentProb F ρ r=0 := le_antisymm (not_lt.mp hr) (instrumentProb_nonneg F hρ.1 r)
    have hb := (instrumentProb_eq_zero_iff F hρ.1 r).mp hz
    rw [hz,mul_zero]
    change (Matrix.trace ((T r).branch false (F.branch r ρ))).re ≤ 0
    simp [hb]

#print axioms branch
#print axioms marginal
#print axioms probability_conditional
#print axioms positive_front
#print axioms conditional
#print axioms refusal
end Qatlib.InstrumentRecordFeedForwardCandidate
