module

public import Qatlib.Concepts.QsvtCore.LinearSystems.NearOptimalReciprocal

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
OQ source-PR candidate. Explicit rational Chebyshev coefficients and their
LCU mass. The finite-sum formula is a reference, not yet the efficient
recurrence producer. The symmetric binomial partition adapts the pinned
Frozen proof, whose coefficient-size lemma is private, to this public
rational data interface. No monomial-coefficient mass is substituted.
-/
set_option autoImplicit false
namespace Qatlib.ReciprocalChebyshevDataCandidate
open Polynomial
open scoped BigOperators

def weight (b j : ℕ) : ℚ :=
  4*(∑ i ∈ Finset.Ico (j+1) (b+1), ((2*b).choose (b+i) : ℚ))/(2 : ℚ)^(2*b)

def coefficient (b j : ℕ) : ℚ := (-1 : ℚ)^j*weight b j
def mass (b J : ℕ) : ℚ := ∑ j ∈ Finset.range (J+1), weight b j

noncomputable def polynomial (b J : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (J+1), C (coefficient b j : ℝ)*Chebyshev.T ℝ ((2*j+1 : ℕ) : ℤ)

theorem binomial_partition (b : ℕ) :
    2*(∑ i ∈ Finset.Ico 1 (b+1), (2*b).choose (b+i))+(2*b).choose b=2^(2*b) := by
  have hl : (∑ m ∈ Finset.range b, (2*b).choose m)=
      ∑ i ∈ Finset.Ico 1 (b+1), (2*b).choose (b+i) := by
    apply Finset.sum_bij (fun m _ => b-m)
    · intro m hm
      simp only [Finset.mem_range] at hm
      simp only [Finset.mem_Ico]
      omega
    · intro m hm m' hm' he
      simp only [Finset.mem_range] at hm hm'
      omega
    · intro i hi
      simp only [Finset.mem_Ico] at hi
      refine ⟨b-i,Finset.mem_range.mpr (by omega),?_⟩
      omega
    · intro m hm
      have hm' : m < b := Finset.mem_range.mp hm
      have he : 2*b-m=b+(b-m) := by omega
      rw [← he,Nat.choose_symm (by omega : m ≤ 2*b)]
  have hr : (∑ i ∈ Finset.Ico 1 (b+1), (2*b).choose (b+i))=
      ∑ m ∈ Finset.Ico (b+1) (2*b+1), (2*b).choose m := by
    simpa only [show 1+b=b+1 by omega,show b+1+b=2*b+1 by omega] using
      Finset.sum_Ico_add (fun m => (2*b).choose m) 1 (b+1) b
  have he := Finset.sum_range_add_sum_Ico (fun m => (2*b).choose m) (by omega : b+1 ≤ 2*b+1)
  rw [Finset.sum_range_succ,Nat.sum_range_choose,← hr,hl] at he
  omega

theorem weight_bounds (b j : ℕ) : 0 ≤ weight b j ∧ weight b j ≤ 2 := by
  have hN : 2*(∑ i ∈ Finset.Ico 1 (b+1), (2*b).choose (b+i)) ≤ 2^(2*b) := by
    have h := binomial_partition b
    omega
  have hR : 2*(∑ i ∈ Finset.Ico 1 (b+1), ((2*b).choose (b+i) : ℚ)) ≤ (2 : ℚ)^(2*b) := by
    exact_mod_cast hN
  have hsub : Finset.Ico (j+1) (b+1) ⊆ Finset.Ico 1 (b+1) := Finset.Ico_subset_Ico (by omega) le_rfl
  have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun i _ _ => Nat.cast_nonneg ((2*b).choose (b+i)) :
      ∀ i ∈ Finset.Ico 1 (b+1), i ∉ Finset.Ico (j+1) (b+1) → (0 : ℚ) ≤ ((2*b).choose (b+i)))
  have hp : (0 : ℚ) < 2^(2*b) := by positivity
  constructor
  · unfold weight
    positivity
  · unfold weight
    rw [div_le_iff₀ hp]
    nlinarith

theorem coefficient_abs (b j : ℕ) : |coefficient b j|=weight b j := by
  simp [coefficient,abs_mul,abs_pow,abs_of_nonneg (weight_bounds b j).1]

theorem mass_bound (b J : ℕ) (hJ : 1 ≤ J) : mass b J ≤ 4*(J : ℚ) := by
  have hh : mass b J ≤ (J+1)*2 := by
    calc
      _ ≤ ∑ j ∈ Finset.range (J+1), (2 : ℚ) := Finset.sum_le_sum (fun j _ => (weight_bounds b j).2)
      _ = _ := by simp
  have hJq : (1 : ℚ) ≤ J := by exact_mod_cast hJ
  push_cast at hh
  linarith

theorem mass_pos (b J : ℕ) (hb : 1 ≤ b) : 0 < mass b J := by
  have ht : (0 : ℚ) < ∑ i ∈ Finset.Ico 1 (b+1), ((2*b).choose (b+i) : ℚ) := by
    apply Finset.sum_pos'
    · intro i _
      positivity
    · refine ⟨b,Finset.mem_Ico.mpr ⟨hb,by omega⟩,?_⟩
      rw [show b+b=2*b by omega,Nat.choose_self]
      norm_num
  have hw : 0 < weight b 0 := by unfold weight; simpa using (by positivity : (0 : ℚ) < 4*(∑ i ∈ Finset.Ico 1 (b+1), ((2*b).choose (b+i) : ℚ))/(2 : ℚ)^(2*b))
  apply Finset.sum_pos'
  · intro j _
    exact (weight_bounds b j).1
  · exact ⟨0,Finset.mem_range.mpr (by omega),hw⟩

theorem polynomial_eq_truncation (b J : ℕ) : polynomial b J=nearOptimalReciprocalTruncation b J := by
  unfold polynomial nearOptimalReciprocalTruncation
  apply Finset.sum_congr rfl
  intro j _
  have he : (coefficient b j : ℝ)=
      4*(-1 : ℝ)^j*(∑ i ∈ Finset.Ico (j+1) (b+1), ((2*b).choose (b+i) : ℝ))/(2 : ℝ)^(2*b) := by
    simp only [coefficient,weight]
    push_cast
    ring
  rw [he]

def lengthParameter (κ p : ℕ) : ℕ := p+Nat.clog 2 κ+8
def cutoffB (κ p : ℕ) : ℕ := 4*κ^2*lengthParameter κ p
def cutoffJ (κ p : ℕ) : ℕ := 8*κ*lengthParameter κ p

theorem cutoff_basics (κ p : ℕ) (hκ : 2 ≤ κ) :
    9 ≤ lengthParameter κ p ∧ 1 ≤ cutoffB κ p ∧ 1 ≤ cutoffJ κ p ∧
      cutoffJ κ p ≤ cutoffB κ p ∧ 2*cutoffJ κ p+1=16*κ*lengthParameter κ p+1 := by
  have hs : 1 ≤ Nat.clog 2 κ := by
    by_contra h
    have hz : Nat.clog 2 κ=0 := by omega
    have hh := Nat.le_pow_clog (by norm_num : 1 < 2) κ
    rw [hz] at hh
    norm_num at hh
    omega
  have hL : 9 ≤ lengthParameter κ p := by unfold lengthParameter; omega
  have hκpos : 0 < κ := by omega
  have hLpos : 0 < lengthParameter κ p := by omega
  have hk : 2*κ ≤ κ^2 := by nlinarith
  have hJB : cutoffJ κ p ≤ cutoffB κ p := by
    calc
      _ = (2*κ)*(4*lengthParameter κ p) := by unfold cutoffJ; ring
      _ ≤ κ^2*(4*lengthParameter κ p) := Nat.mul_le_mul_right _ hk
      _ = _ := by unfold cutoffB; ring
  refine ⟨hL,?_,?_,hJB,?_⟩
  · exact Nat.succ_le_of_lt (by unfold cutoffB; positivity)
  · exact Nat.succ_le_of_lt (by unfold cutoffJ; positivity)
  · unfold cutoffJ
    ring

#print axioms coefficient_abs
#print axioms mass_bound
#print axioms mass_pos
#print axioms polynomial_eq_truncation
#print axioms cutoff_basics
end Qatlib.ReciprocalChebyshevDataCandidate
