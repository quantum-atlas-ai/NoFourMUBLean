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

/-! OQ local candidate. An explicit refusal leaves the data register
unchanged and returns only false. It is a genuine total instrument;
classical refusal handling retains its separate declared price. -/
set_option autoImplicit false
namespace Qatlib.ExplicitRefusalInstrumentCandidate
open Matrix

noncomputable irreducible_def instrument (D : ℕ) : Instrument Bool D D :=
  (unitaryInstrument (1 : Operator D) (one_mem _)).coarsen (fun _ : Fin 1 => false)

theorem branch_false (D : ℕ) (X : Operator D) : (instrument D).branch false X=X := by
  rw [instrument_def]
  simp [Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.coarsen,unitaryInstrument,Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofBranches,conjBranch,MatrixMap.conj]

theorem branch_true (D : ℕ) (X : Operator D) : (instrument D).branch true X=0 := by
  rw [instrument_def]
  simp [Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.coarsen]

theorem probabilities (D : ℕ) (ρ : Operator D) (hρ : IsDensityOperator ρ) :
    instrumentProb (instrument D) ρ false=1 ∧ instrumentProb (instrument D) ρ true=0 := by
  simp [instrumentProb,branch_false,branch_true,hρ.2]

#print axioms branch_false
#print axioms branch_true
#print axioms probabilities
end Qatlib.ExplicitRefusalInstrumentCandidate
