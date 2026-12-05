module

public import QatlibOpenQuestions.Concepts.ResolventCompiler.FiniteFreshRetry
public import Qatlib.Concepts.StoppingCore.BranchCostCore.BranchCostExecution

@[expose] public section

open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.LinearLearning.ConcisePipeline
open Qatlib.Concepts.StoppingCore.BranchCostCore

/-! OQ local candidate. Erase a carried state from an actual finite
receipt execution while retaining the accepted label and every paid
charge. A fixed label law may still update the carried state arbitrarily;
the result uses a fresh copy of that same complete law on each retry. -/
set_option autoImplicit false
namespace Qatlib.FreshReceiptProjectionCandidate
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw

variable {L S O A B C : Type}

def erase (label : O → L) : O ⊕ S → Option L
  | .inl o => some (label o)
  | .inr _ => none

noncomputable def resultMap (p : CostedLaw A) (f : A → B) : CostedLaw B :=
  p.map (fun z => (f z.1,z.2))

theorem map_bind (p : CostedLaw A) (g : A → CostedLaw B) (f : B → C) :
    resultMap (Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.bind p g) f=Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.bind p (fun a => resultMap (g a) f) := by
  simp only [resultMap,Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.bind,PMF.map_bind,charge,PMF.map_comp,Function.comp_def]

theorem map_charge (p : CostedLaw A) (n : ℕ) (f : A → B) :
    resultMap (charge n p) f=charge n (resultMap p f) := by
  simp only [resultMap,charge,PMF.map_comp,Function.comp_def]

noncomputable def next (p : PMF L) (accept : L → Bool) (cost : L → ℕ)
    (halt : S → L → O) (again : S → L → S) (s : S) : CostedLaw (O ⊕ S) :=
  p.map (fun l => (if accept l then Sum.inl (halt s l) else Sum.inr (again s l),cost l))

theorem projected_run (p : PMF L) (accept : L → Bool) (cost : L → ℕ)
    (halt : S → L → O) (again : S → L → S) (label : O → L)
    (hlabel : ∀ s l, label (halt s l)=l) (fuel : ℕ) (s : S) :
    resultMap (branchCostRun (next p accept cost halt again) fuel (.inr s)) (erase label)=
      FiniteFreshRetryCandidate.run (p.map (fun l => (l,cost l))) accept fuel := by
  induction fuel generalizing s with
  | zero => simp [branchCostRun,resultMap,Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.ret,FiniteFreshRetryCandidate.run,erase,PMF.pure_map]
  | succ fuel ih =>
    rw [branchCostRun,branchCostTick,map_bind]
    simp only [next,Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.bind,PMF.bind_map,Function.comp_def]
    rw [FiniteFreshRetryCandidate.run]
    simp only [Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.bind,PMF.bind_map,Function.comp_def]
    congr 1
    funext l
    by_cases h : accept l=true
    · simp only [if_pos h,branchCostRun_halted,resultMap,PMF.pure_map,erase,hlabel]
      rfl
    · simp only [if_neg h,ih]

#print axioms map_bind
#print axioms map_charge
#print axioms projected_run
end Qatlib.FreshReceiptProjectionCandidate
