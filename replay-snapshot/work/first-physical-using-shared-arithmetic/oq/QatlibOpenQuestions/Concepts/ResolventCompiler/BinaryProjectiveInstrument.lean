module

public import Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument
public import Qatlib.Concepts.ChoiKraus.ChoiKrausChar.ChannelStructureContext

@[expose] public section

open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.ChoiKraus.ChoiKrausChar
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection

/-! OQ local candidate. A genuine two-outcome Lüders instrument has
Kraus operators P and I-P. It preserves coherence inside each subspace;
it is not a coarse-graining of a preceding basis measurement. -/
set_option autoImplicit false
namespace Qatlib.BinaryProjectiveInstrumentCandidate
open Matrix

variable {D : ℕ}

noncomputable def kraus (P : Operator D) (b : Bool) : Operator D := if b then P else 1-P

theorem complete (P : Operator D) (hP : IsOrthogonalProjector P) :
    ∑ b : Bool, (kraus P b)ᴴ*kraus P b=1 := by
  have ha : Pᴴ=P := hP.2
  have hm : P*P=P := hP.1
  simp only [Fintype.sum_bool,kraus,Bool.false_eq_true,if_false,if_true,
    Matrix.conjTranspose_sub,Matrix.conjTranspose_one,ha,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.one_mul,Matrix.mul_one,hm]
  abel

noncomputable def instrument (P : Operator D) (hP : IsOrthogonalProjector P) : Instrument Bool D D :=
  Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofKraus (kraus P) (complete P hP)

theorem pure_branch (P : Operator D) (hP : IsOrthogonalProjector P) (ψ : QState (Fin D)) (b : Bool) :
    (instrument P hP).branch b (outerProduct ψ)=outerProduct (ProjectiveBranch P b ψ) := by
  rw [instrument,Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofKraus_branch]
  change Qatlib.Concepts.AdaptiveCP.BranchTrace.conjBranch (kraus P b) (outerProduct ψ)=_
  rw [Qatlib.Concepts.AdaptiveCP.BranchTrace.conjBranch_outerProduct]
  rfl

theorem pure_probability (P : Operator D) (hP : IsOrthogonalProjector P) (ψ : QState (Fin D)) (b : Bool) :
    instrumentProb (instrument P hP) (outerProduct ψ) b=ProjectiveBranchMass P b ψ := by
  rw [instrumentProb,pure_branch,trace_outerProduct]
  simp only [Complex.ofReal_re,ProjectiveBranchMass,MeasureProb,BornProb]

#print axioms complete
#print axioms pure_branch
#print axioms pure_probability
end Qatlib.BinaryProjectiveInstrumentCandidate
