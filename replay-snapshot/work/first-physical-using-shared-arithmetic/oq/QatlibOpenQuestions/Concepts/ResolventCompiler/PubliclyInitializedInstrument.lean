module

public import QatlibOpenQuestions.Concepts.ResolventCompiler.PublicBasisReset

@[expose] public section

open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection

/-! OQ local candidate. Each attempt starts with the explicit CPTP
public-basis reset, then executes the same instrument. Every prior
input, including a correlated failed output, is genuinely discarded.
This is an initialization operation with its own cost, not an oracle. -/
set_option autoImplicit false
namespace Qatlib.PubliclyInitializedInstrumentCandidate
open Matrix

variable {O : Type} [Fintype O] {N D : ℕ}

noncomputable irreducible_def instrument (I : Instrument O N D) (j : Fin N) : Instrument O D D :=
  Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofBranches (fun o => (I.branch o).comp (PublicBasisResetCandidate.channel (D := D) j).map)
    (fun o => (I.cp o).comp (PublicBasisResetCandidate.channel j).completelyPositive) (by
      intro X
      change Matrix.trace (∑ o, I.branch o ((PublicBasisResetCandidate.channel j).map X))=Matrix.trace X
      rw [I.total,(PublicBasisResetCandidate.channel j).tracePreserving])

theorem branch (I : Instrument O N D) (j : Fin N) (X : Operator D) (o : O) :
    (instrument I j).branch o X=Matrix.trace X • I.branch o (outerProduct (Ket j)) := by
  rw [instrument_def]
  change I.branch o ((PublicBasisResetCandidate.channel j).map X)=_
  rw [PublicBasisResetCandidate.channel_apply,map_smul]

theorem probability (I : Instrument O N D) (j : Fin N) (X : Operator D)
    (hX : IsDensityOperator X) (o : O) :
    instrumentProb (instrument I j) X o=instrumentProb I (outerProduct (Ket j)) o := by
  simp only [instrumentProb,branch,hX.2,one_smul]

theorem conditional (I : Instrument O N D) (j : Fin N) (X : Operator D)
    (hX : IsDensityOperator X) (o : O) (hp : 0 < instrumentProb I (outerProduct (Ket j)) o) :
    (instrument I j).conditionalState X o (by rw [probability I j X hX o]; exact hp)=
      I.conditionalState (outerProduct (Ket j)) o hp := by
  simp only [Instrument.conditionalState,probability I j X hX o,branch,hX.2,one_smul]

theorem pmf (I : Instrument O N D) (j : Fin N) (X : Operator D) (hX : IsDensityOperator X) :
    instrumentPMF (instrument I j) hX=instrumentPMF I (isDensityOperator_outerProduct (normalized_ket j)) := by
  ext o
  simp only [instrumentPMF_apply,probability I j X hX o]

#print axioms instrument
#print axioms branch
#print axioms probability
#print axioms conditional
#print axioms pmf
end Qatlib.PubliclyInitializedInstrumentCandidate
