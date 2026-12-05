module

public import QatlibOpenQuestions.Concepts.ResolventCompiler.InstrumentOutputChannel
public import Qatlib.Concepts.InstrumentSeq.SeqAssoc.InstrumentCoarseGrainLaws
public import Qatlib.Concepts.AEMeanReadout.LocalAEBackend.FiniteStoppingTail

@[expose] public section

open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.DimConditioning.EventCondition.RecordForgottenInstrument
open Qatlib.Concepts.InstrumentSeq.SeqAssoc
open Qatlib.Concepts.LinearLearning.ConcisePipeline
open Qatlib.Concepts.QuditTeleport.TeleportCore
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection

/-! OQ local candidate. Appending an actual instrument preserves the
first outcome marginal and every cost depending only on that outcome.
Forgetting an auxiliary record also commutes with this continuation
at the unnormalized quantum-branch level. -/
set_option autoImplicit false
namespace Qatlib.InstrumentSequentialRecordsCandidate
open Matrix Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw
open scoped ComplexOrder ENNReal

variable {O A R : Type} [Fintype O] [Fintype A] [Fintype R] {N D E : ℕ}

theorem pmf_first (I : Instrument O N D) (J : Instrument A D E)
    (ρ : Operator N) (hρ : IsDensityOperator ρ) :
    (instrumentPMF (I.seq J) hρ).map Prod.fst=instrumentPMF I hρ := by
  classical
  ext o
  simp only [PMF.map_apply,tsum_fintype,Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true]
  simp only [instrumentPMF_apply]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => instrumentProb_nonneg (I.seq J) hρ.1 (o,a)),
    sum_instrumentProb_seq_snd]

noncomputable def chargeOutcome (p : PMF O) (cost : O → ℕ) : CostedLaw O :=
  p.map (fun o => (o,cost o))

omit [Fintype O] in
theorem charged_event (p : PMF O) (cost : O → ℕ) (accept : O → Prop) :
    event (chargeOutcome p cost) (fun z => accept z.1)=event p accept := by
  rw [chargeOutcome,event_map]

theorem cost_first (I : Instrument O N D) (J : Instrument A D E)
    (ρ : Operator N) (hρ : IsDensityOperator ρ) (cost : O → ℕ) :
    expectedCost (chargeOutcome (instrumentPMF (I.seq J) hρ) (fun z => cost z.1))=
      expectedCost (chargeOutcome (instrumentPMF I hρ) cost) := by
  simp only [chargeOutcome,expectedCost,expectation_map]
  rw [← pmf_first I J ρ hρ,expectation_map]

theorem event_coarsen [DecidableEq A] (I : Instrument O N D) (ρ : Operator N) (hρ : IsDensityOperator ρ)
    (f : O → A) (a : A) :
    event (instrumentPMF I hρ) (fun o => f o=a)=ENNReal.ofReal (instrumentProb (I.coarsen f) ρ a) := by
  classical
  rw [event,expectation,tsum_fintype,instrumentProb_coarsen,
    ENNReal.ofReal_sum_of_nonneg (fun o _ => instrumentProb_nonneg I hρ.1 o),Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro o _
  by_cases h : f o=a <;> simp [h,instrumentPMF_apply]

theorem coarsen_id_branch [DecidableEq A] (J : Instrument A D E) (a : A) (ρ : Operator D) :
    (J.coarsen id).branch a ρ=J.branch a ρ := by
  classical
  simp [Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.coarsen,Finset.sum_filter]

noncomputable irreducible_def forgetFirst [DecidableEq A] (I : Instrument ((R × Bool) × A) N D) :
    Instrument (Bool × A) N D := I.coarsen (fun z => (z.1.2,z.2))

theorem event_forgetFirst [DecidableEq A] (I : Instrument ((R × Bool) × A) N D)
    (ρ : Operator N) (hρ : IsDensityOperator ρ) (b : Bool) (a : A) :
    event (instrumentPMF I hρ) (fun z => (z.1.2,z.2)=(b,a))=
      ENNReal.ofReal (instrumentProb (forgetFirst I) ρ (b,a)) := by
  rw [forgetFirst_def]
  exact event_coarsen I ρ hρ (fun z => (z.1.2,z.2)) (b,a)

theorem forget_then_branch [DecidableEq A] (I : Instrument (R × Bool) N D)
    (J : Instrument A D E) (ρ : Operator N) (b : Bool) (a : A) :
    (forgetFirst (I.seq J)).branch (b,a) ρ=
      J.branch a ((InstrumentOutputChannelCandidate.forgetRecords I).branch b ρ) := by
  rw [forgetFirst_def]
  have h := congrArg (fun f : Operator N →ₗ[ℂ] Operator E => f ρ)
    (Qatlib.Concepts.InstrumentSeq.SeqAssoc.Instrument.seq_coarsen_forget_laws I J Prod.snd id b a ρ).2
  simp only [Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.seq,LinearMap.comp_apply,coarsen_id_branch] at h
  rw [InstrumentOutputChannelCandidate.forgetRecords_def]
  exact h

theorem fixed_bit_records (I : Instrument (R × Bool) N D) (ρ : Operator N) (hρ : IsDensityOperator ρ)
    (bits : ℕ) (run : PMF (R × Bool × ℕ))
    (hlaw : ∀ r b n, run (r,b,n)=if n=bits then ENNReal.ofReal (instrumentProb I ρ (r,b)) else 0) :
    run=(instrumentPMF I hρ).map (fun z => (z.1,z.2,bits)) := by
  classical
  ext ⟨r,b,n⟩
  rw [hlaw,PMF.map_apply]
  by_cases hn : n=bits
  · subst n
    rw [if_pos rfl,tsum_eq_single (r,b)]
    · simp only [if_true,instrumentPMF_apply]
    · intro z hz
      have hne : (r,b,bits) ≠ (z.1,z.2,bits) := by
        intro he
        exact hz (Prod.ext (congrArg Prod.fst he).symm (congrArg (fun w : R × Bool × ℕ => w.2.1) he).symm)
      exact if_neg hne
  · rw [if_neg hn]
    symm
    apply ENNReal.tsum_eq_zero.mpr
    intro z
    have hne : (r,b,n) ≠ (z.1,z.2,bits) := fun he => hn (congrArg (fun w : R × Bool × ℕ => w.2.2) he)
    exact if_neg hne

theorem fixed_bit_marginal (I : Instrument (R × Bool) N D) (ρ : Operator N) (hρ : IsDensityOperator ρ)
    (bits : ℕ) (run : PMF (R × Bool × ℕ))
    (hlaw : ∀ r b n, run (r,b,n)=if n=bits then ENNReal.ofReal (instrumentProb I ρ (r,b)) else 0) :
    run.map Prod.fst=(instrumentPMF I hρ).map Prod.fst := by
  rw [fixed_bit_records I ρ hρ bits run hlaw,PMF.map_comp]
  rfl

theorem finite_cost (p : PMF O) (cost : O → ℕ) :
    expectedCost (chargeOutcome p cost)=ENNReal.ofReal (∑ o, (p o).toReal*(cost o : ℝ)) := by
  rw [chargeOutcome,expectedCost,expectation_map,expectation,tsum_fintype,
    ENNReal.ofReal_sum_of_nonneg (fun o _ => mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _))]
  apply Finset.sum_congr rfl
  intro o _
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal (p.apply_ne_top o),ENNReal.ofReal_natCast]

theorem record_cost (I : Instrument (R × Bool) N D) (J : Instrument A D E)
    (ρ : Operator N) (hρ : IsDensityOperator ρ) (bits : ℕ) (run : PMF (R × Bool × ℕ))
    (hlaw : ∀ r b n, run (r,b,n)=if n=bits then ENNReal.ofReal (instrumentProb I ρ (r,b)) else 0)
    (cost : R → ℕ) :
    expectedCost (chargeOutcome (instrumentPMF (I.seq J) hρ) (fun z => cost z.1.1))=
      ENNReal.ofReal (∑ r, ((run.map Prod.fst) r).toReal*(cost r : ℝ)) := by
  rw [cost_first I J ρ hρ (fun z => cost z.1),fixed_bit_marginal I ρ hρ bits run hlaw,← finite_cost]
  simp only [chargeOutcome,expectedCost,expectation_map]

#print axioms pmf_first
#print axioms cost_first
#print axioms charged_event
#print axioms event_coarsen
#print axioms forgetFirst
#print axioms event_forgetFirst
#print axioms forget_then_branch
#print axioms fixed_bit_records
#print axioms fixed_bit_marginal
#print axioms finite_cost
#print axioms record_cost
end Qatlib.InstrumentSequentialRecordsCandidate
