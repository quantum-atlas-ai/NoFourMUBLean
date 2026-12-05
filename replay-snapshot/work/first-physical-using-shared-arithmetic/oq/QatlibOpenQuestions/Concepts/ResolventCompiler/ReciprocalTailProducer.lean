module

public import QatlibOpenQuestions.Concepts.ResolventCompiler.ReciprocalChebyshevData

@[expose] public section

open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.OperatorErrors.Robustness
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QsvtCore.LinearSystems
open Qatlib.Concepts.QsvtCore.PhaseExistence.PhaseSynthesis
open Qatlib.Concepts.QsvtCore.PolyApprox
open Qatlib.Concepts.RandCompile.ChannelBudget
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open Qatlib.Concepts.WalkSearch.Spectral
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
/-!
OQ source-PR candidate. Tail-recursive rational arithmetic produces one
central binomial coefficient and then all requested tails by recurrence.
The loop counters count updates, not bit operations or serialization.
Exact coefficient bit widths and the output table are not free resources.
-/
set_option autoImplicit false
namespace Qatlib.ReciprocalTailProducerCandidate
open ReciprocalChebyshevDataCandidate
open scoped BigOperators

def centralLoop (b : ℕ) : ℕ → ℕ → ℚ → ℕ → ℚ × ℕ
  | 0,_,c,count => (c,count)
  | n+1,j,c,count => centralLoop b n (j+1) (c*((b+j+1 : ℕ) : ℚ)/((j+1 : ℕ) : ℚ)) (count+1)

theorem central_step (b j : ℕ) :
    ((b+j).choose j : ℚ)*((b+j+1 : ℕ) : ℚ)/((j+1 : ℕ) : ℚ)=((b+(j+1)).choose (j+1) : ℚ) := by
  apply (div_eq_iff (by positivity : ((j+1 : ℕ) : ℚ) ≠ 0)).2
  have h := Nat.add_one_mul_choose_eq (b+j) j
  have he : ((b+j+1 : ℕ) : ℚ)*((b+j).choose j : ℚ)=
      ((b+j+1).choose (j+1) : ℚ)*((j+1 : ℕ) : ℚ) := by exact_mod_cast h
  simpa only [Nat.add_assoc,mul_comm] using he

theorem centralLoop_spec (b n j count : ℕ) :
    centralLoop b n j ((b+j).choose j : ℚ) count=(((b+(j+n)).choose (j+n) : ℚ),count+n) := by
  induction n generalizing j count with
  | zero => simp [centralLoop]
  | succ n ih =>
    rw [centralLoop,central_step,ih]
    simp [Nat.add_comm,Nat.add_left_comm]

def tailSum (b j : ℕ) : ℚ := ∑ i ∈ Finset.Ico (j+1) (b+1), ((2*b).choose (b+i) : ℚ)

def nextBinomial (b j : ℕ) (c : ℚ) : ℚ :=
  if j < b then c*((b-j : ℕ) : ℚ)/((b+j+1 : ℕ) : ℚ) else 0

theorem binomial_step (b j : ℕ) : nextBinomial b j ((2*b).choose (b+j) : ℚ)=
    ((2*b).choose (b+(j+1)) : ℚ) := by
  by_cases hj : j < b
  · rw [nextBinomial,if_pos hj]
    apply (div_eq_iff (by positivity : ((b+j+1 : ℕ) : ℚ) ≠ 0)).2
    have h := Nat.choose_succ_right_eq (2*b) (b+j)
    rw [show 2*b-(b+j)=b-j by omega] at h
    have he : ((2*b).choose (b+j+1) : ℚ)*((b+j+1 : ℕ) : ℚ)=
        ((2*b).choose (b+j) : ℚ)*((b-j : ℕ) : ℚ) := by exact_mod_cast h
    simpa only [Nat.add_assoc] using he.symm
  · rw [nextBinomial,if_neg hj,Nat.choose_eq_zero_of_lt (by omega : 2*b < b+(j+1))]
    simp

theorem tail_step (b j : ℕ) : tailSum b j-((2*b).choose (b+(j+1)) : ℚ)=tailSum b (j+1) := by
  by_cases hj : j < b
  · unfold tailSum
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : j+1 < b+1)]
    simp
  · have h₁ : Finset.Ico (j+1) (b+1)=∅ := Finset.Ico_eq_empty_of_le (by omega)
    have h₂ : Finset.Ico (j+1+1) (b+1)=∅ := Finset.Ico_eq_empty_of_le (by omega)
    simp [tailSum,h₁,h₂,Nat.choose_eq_zero_of_lt (by omega : 2*b < b+(j+1))]

def tailLoop (b : ℕ) (den : ℚ) : ℕ → ℕ → ℚ → ℚ → List ℚ → ℕ → List ℚ × ℕ
  | 0,_,_,_,acc,count => (acc.reverse,count)
  | n+1,j,c,t,acc,count =>
      let c' := nextBinomial b j c
      tailLoop b den n (j+1) c' (t-c') ((4*t/den)::acc) (count+1)

theorem tailLoop_spec (b n j count : ℕ) (acc : List ℚ) :
    tailLoop b ((2 : ℚ)^(2*b)) n j ((2*b).choose (b+j) : ℚ) (tailSum b j) acc count=
      (acc.reverse++(List.range' j n).map (weight b),count+n) := by
  induction n generalizing j count acc with
  | zero => simp [tailLoop]
  | succ n ih =>
    rw [tailLoop,binomial_step,tail_step,ih]
    change ((weight b j::acc).reverse++(List.range' (j+1) n).map (weight b),count+1+n)=_
    simp only [List.range'_succ,List.map_cons,List.reverse_cons,List.append_assoc,
      List.singleton_append,Prod.mk.injEq,true_and]
    omega

theorem initial_tail (b : ℕ) : ((2 : ℚ)^(2*b)-((2*b).choose b : ℚ))/2=tailSum b 0 := by
  have he : 2*(∑ i ∈ Finset.Ico 1 (b+1), ((2*b).choose (b+i) : ℚ))+((2*b).choose b : ℚ)=
      (2 : ℚ)^(2*b) := by exact_mod_cast binomial_partition b
  unfold tailSum
  norm_num only [zero_add]
  linarith

structure Packet where
  weights : List ℚ
  totalMass : ℚ
  centralUpdates : ℕ
  tailUpdates : ℕ

def produce (b J : ℕ) : Packet :=
  let den : ℚ := 2^(2*b)
  let center := centralLoop b b 0 1 0
  let out := tailLoop b den (J+1) 0 center.1 ((den-center.1)/2) [] 0
  ⟨out.1,out.1.sum,center.2,out.2⟩

private theorem sum_list_range (f : ℕ → ℚ) (n : ℕ) :
    ((List.range n).map f).sum=∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,Finset.sum_range_succ,ih]

theorem produce_spec (b J : ℕ) :
    (produce b J).weights=(List.range (J+1)).map (weight b) ∧
      (produce b J).totalMass=mass b J ∧
      (produce b J).centralUpdates=b ∧ (produce b J).tailUpdates=J+1 := by
  have hc : centralLoop b b 0 1 0=(((2*b).choose b : ℚ),b) := by
    simpa [two_mul] using centralLoop_spec b b 0 0
  unfold produce
  rw [hc]
  dsimp only
  rw [initial_tail]
  have ht := tailLoop_spec b (J+1) 0 0 []
  simp only [zero_add,Nat.add_zero,List.reverse_nil,List.nil_append] at ht
  rw [ht,← List.range_eq_range']
  simp [sum_list_range,mass]

#print axioms produce_spec
end Qatlib.ReciprocalTailProducerCandidate
