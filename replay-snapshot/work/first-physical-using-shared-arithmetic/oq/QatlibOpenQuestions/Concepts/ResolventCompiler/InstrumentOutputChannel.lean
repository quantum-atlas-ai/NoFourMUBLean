module

public import Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument
public import Mathlib.Tactic.IrreducibleDef
public import Qatlib.Concepts.DimConditioning.EventCondition.RecordMixtures.RecordForgottenInstrument

@[expose] public section

open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.DimConditioning.EventCondition.RecordForgottenInstrument
open Qatlib.Concepts.QuditTeleport.TeleportCore
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection

/-! OQ local candidate. Apply a real trace-preserving quantum channel
to every unnormalized instrument output. Outcomes retain their masses,
and positive conditional states are transported through the same map. -/
set_option autoImplicit false
namespace Qatlib.InstrumentOutputChannelCandidate
open Matrix

variable {O : Type} [Fintype O] {D E F : ℕ}

noncomputable irreducible_def postprocess (I : Instrument O D E) (Q : QuantumChannel E F) : Instrument O D F :=
  Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofBranches (fun o => Q.map.comp (I.branch o))
    (fun o => Q.completelyPositive.comp (I.cp o)) (by
      intro A
      change Matrix.trace (∑ o, Q.map (I.branch o A))=Matrix.trace A
      rw [← map_sum,Q.tracePreserving,I.total])

theorem probability (I : Instrument O D E) (Q : QuantumChannel E F) (ρ : Operator D) (o : O) :
    instrumentProb (postprocess I Q) ρ o=instrumentProb I ρ o := by
  rw [postprocess_def]
  change (Matrix.trace (Q.map (I.branch o ρ))).re=(Matrix.trace (I.branch o ρ)).re
  rw [Q.tracePreserving]

theorem conditional (I : Instrument O D E) (Q : QuantumChannel E F) (ρ : Operator D) (o : O)
    (hs : 0 < instrumentProb I ρ o) :
    (postprocess I Q).conditionalState ρ o (by rw [probability]; exact hs)=Q.map (I.conditionalState ρ o hs) := by
  simp only [Instrument.conditionalState,probability]
  simp only [postprocess_def,Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofBranches,LinearMap.comp_apply,map_smul]

theorem coarsen_branch {R : Type} [Fintype R] [DecidableEq R] (I : Instrument O D E) (Q : QuantumChannel E F)
    (f : O → R) (r : R) (ρ : Operator D) :
    ((postprocess I Q).coarsen f).branch r ρ=(postprocess (I.coarsen f) Q).branch r ρ := by
  classical
  simp only [Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.coarsen,postprocess_def,Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofBranches,LinearMap.sum_apply,
    LinearMap.comp_apply,map_sum]

/- The proved equation keeps concrete fair-bit record sums out of
kernel conversion when this operation is used by actual consumers. -/
noncomputable irreducible_def forgetRecords {R : Type} [Fintype R] (I : Instrument (R × Bool) D E) : Instrument Bool D E :=
  Qatlib.Concepts.DimConditioning.EventCondition.RecordForgottenInstrument.forgetRecord I

theorem forget_record_branch {R : Type} [Fintype R] (I : Instrument (R × Bool) D E)
    (Q : QuantumChannel E F) (ρ : Operator D) (b : Bool) :
    (forgetRecords (postprocess I Q)).branch b ρ=
      (postprocess (Qatlib.Concepts.DimConditioning.EventCondition.RecordForgottenInstrument.forgetRecord I) Q).branch b ρ := by
  rw [forgetRecords_def]
  exact coarsen_branch I Q Prod.snd b ρ

#print axioms postprocess
#print axioms probability
#print axioms conditional
#print axioms coarsen_branch
#print axioms forgetRecords
#print axioms forget_record_branch
end Qatlib.InstrumentOutputChannelCandidate
