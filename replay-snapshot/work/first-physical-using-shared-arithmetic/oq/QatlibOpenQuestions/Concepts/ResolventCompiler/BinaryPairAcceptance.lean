import QatlibOpenQuestions.Concepts.ResolventCompiler.InstrumentSequentialRecords
import QatlibOpenQuestions.Concepts.ResolventCompiler.InitializedRecordErasure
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

/-! OQ local candidate. Acceptance of both Boolean outcomes agrees
with the distinguished true,true branch. Erasing an earlier record
commutes with that same Boolean acceptance rule at instrument level. -/
set_option autoImplicit false
namespace Qatlib.BinaryPairAcceptanceCandidate
open Matrix

variable {R : Type} [Fintype R] {N D : ℕ}

def both (z : Bool × Bool) : Bool := z.1 && z.2

theorem true_branch (I : Instrument (Bool × Bool) N D) (X : Operator N) :
    (I.coarsen both).branch true X=I.branch (true,true) X := by
  simp [Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.coarsen,Finset.sum_filter,Fintype.sum_prod_type,both]

theorem probability (I : Instrument (Bool × Bool) N D) (X : Operator N) :
    instrumentProb (I.coarsen both) X true=instrumentProb I X (true,true) := by
  rw [instrumentProb,true_branch]
  rfl

theorem conditional (I : Instrument (Bool × Bool) N D) (X : Operator N)
    (hp : 0 < instrumentProb I X (true,true)) :
    (I.coarsen both).conditionalState X true (by rw [probability]; exact hp)=I.conditionalState X (true,true) hp := by
  simp only [Instrument.conditionalState,probability,true_branch]

theorem fine_coarsen (I : Instrument ((R × Bool) × Bool) N D) :
    I.coarsen (fun z => both (z.1.2,z.2))=(InstrumentSequentialRecordsCandidate.forgetFirst I).coarsen both := by
  apply InitializedRecordErasureCandidate.ext_branch
  intro b X
  rw [InstrumentSequentialRecordsCandidate.forgetFirst_def]
  exact (congrArg (fun f : Operator N →ₗ[ℂ] Operator D => f X)
    (Qatlib.Concepts.InstrumentSeq.SeqAssoc.Instrument.coarsen_composition_laws I
      (fun z => (z.1.2,z.2)) both b X).1).symm

#print axioms true_branch
#print axioms probability
#print axioms conditional
#print axioms fine_coarsen
end Qatlib.BinaryPairAcceptanceCandidate
