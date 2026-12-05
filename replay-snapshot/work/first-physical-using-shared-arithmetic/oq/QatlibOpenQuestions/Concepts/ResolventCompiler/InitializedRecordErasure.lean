module

public import QatlibOpenQuestions.Concepts.ResolventCompiler.PubliclyInitializedInstrument

@[expose] public section

open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection

/-! OQ local candidate. Erasing outcome records commutes with the
explicit reset before an attempt. The equality is of complete quantum
instruments, so their finite loop maps can be transported unchanged. -/
set_option autoImplicit false
namespace Qatlib.InitializedRecordErasureCandidate
open Matrix

variable {O R : Type} [Fintype O] [Fintype R] [DecidableEq R] {N D E : ℕ}

omit [Fintype R] [DecidableEq R] in
theorem ext_branch (I J : Instrument O D E) (h : ∀ o X, I.branch o X=J.branch o X) : I=J := by
  cases I with
  | mk bi ci ti ni =>
    cases J with
    | mk bj cj tj nj =>
      have he : bi=bj := funext (fun o => LinearMap.ext (fun X => h o X))
      cases he
      rfl

theorem coarsen_branch (I : Instrument O N D) (j : Fin N) (f : O → R) (r : R) (X : Operator D) :
    ((PubliclyInitializedInstrumentCandidate.instrument I j).coarsen f).branch r X=
      (PubliclyInitializedInstrumentCandidate.instrument (I.coarsen f) j).branch r X := by
  classical
  rw [PubliclyInitializedInstrumentCandidate.branch]
  simp only [Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.coarsen,LinearMap.sum_apply,PubliclyInitializedInstrumentCandidate.branch,Finset.smul_sum]

theorem coarsen (I : Instrument O N D) (j : Fin N) (f : O → R) :
    (PubliclyInitializedInstrumentCandidate.instrument I j).coarsen f=
      PubliclyInitializedInstrumentCandidate.instrument (I.coarsen f) j :=
  ext_branch _ _ (coarsen_branch I j f)

#print axioms ext_branch
#print axioms coarsen_branch
#print axioms coarsen
end Qatlib.InitializedRecordErasureCandidate
