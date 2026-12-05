module

public import Qatlib.Concepts.QuditTeleport.TeleportCore.InstrumentConditioning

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

/-! OQ local candidate. The conditional state of a positive sequential
outcome is the successive conditional state. No independence between
the measurements or free preparation of the intermediate state is used. -/
set_option autoImplicit false
namespace Qatlib.SequentialConditionalStateCandidate
open scoped ComplexOrder

variable {O P : Type} [Fintype O] [Fintype P] [DecidableEq P] {D E F : ℕ}

theorem conditional (I : Instrument O D E) (J : Instrument P E F)
    (ρ : Operator D) (hρ : ρ.PosSemidef) (o : O) (p : P)
    (ho : 0 < instrumentProb I ρ o)
    (hp : 0 < instrumentProb J (I.conditionalState ρ o ho) p) :
    (I.seq J).conditionalState ρ (o,p)
      (by rw [instrumentProb_seq_conditional I J ρ hρ o p ho]; exact mul_pos ho hp)=
        J.conditionalState (I.conditionalState ρ o ho) p hp := by
  have hne : ((instrumentProb I ρ o : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt ho
  change (((instrumentProb (I.seq J) ρ (o,p) : ℝ) : ℂ)⁻¹) •
    J.branch p (I.branch o ρ)=_
  rw [instrumentProb_seq_conditional I J ρ hρ o p ho,
    ← (Qatlib.Concepts.QuditTeleport.TeleportCore.Instrument.conditionalState_reconstruction I ρ o ho).1,
    map_smul,smul_smul,
    Complex.ofReal_mul,mul_inv_rev]
  simp only [mul_assoc,inv_mul_cancel₀ hne,mul_one]
  rfl

#print axioms conditional
end Qatlib.SequentialConditionalStateCandidate
