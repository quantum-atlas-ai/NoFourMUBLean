module

public import Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument
public import Mathlib.Tactic.IrreducibleDef

@[expose] public section

open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection

/-! OQ local candidate. A rectangular all-space CPTP reset discards
the previous register and prepares a specified public basis ket. Its
unnormalized map is trace(X) times that ket's density. Initialization,
discard and register routing are separate paid operations. -/
set_option autoImplicit false
namespace Qatlib.PublicBasisResetCandidate
open Matrix

variable {N D : ℕ}

def kraus (j : Fin N) (k : Fin D) : Matrix (Fin N) (Fin D) ℂ :=
  fun a b => if a=j ∧ b=k then 1 else 0

theorem complete (j : Fin N) : ∑ k : Fin D, (kraus j k)ᴴ*kraus j k=(1 : Operator D) := by
  ext x y
  simp [kraus,Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Matrix.one_apply,ite_and,mul_ite,eq_comm]

noncomputable irreducible_def channel (j : Fin N) : QuantumChannel D N :=
  (Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofKraus (kraus (D := D) j) (complete j)).forget

theorem channel_apply (j : Fin N) (X : Operator D) :
    (channel j).map X=Matrix.trace X • outerProduct (Ket j) := by
  rw [channel_def,Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.forget_apply]
  simp only [Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofKraus_branch]
  ext a b
  by_cases ha : a=j <;> by_cases hb : b=j
  all_goals simp [kraus,Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Matrix.trace,outerProduct_apply,ket_apply,ha,hb,ite_mul,mul_ite,eq_comm]

theorem density_input (j : Fin N) (X : Operator D) (hX : IsDensityOperator X) :
    (channel j).map X=outerProduct (Ket j) := by
  rw [channel_apply,hX.2,one_smul]

#print axioms complete
#print axioms channel
#print axioms channel_apply
#print axioms density_input
end Qatlib.PublicBasisResetCandidate
