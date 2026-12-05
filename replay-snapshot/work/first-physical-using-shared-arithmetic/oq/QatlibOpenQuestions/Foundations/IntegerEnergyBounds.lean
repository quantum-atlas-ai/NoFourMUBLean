module

public import Init.Data.List.Int.Sum
import Lean.Elab.Tactic.Omega

/-! # Integer finite-sum bounds for energies and nonnegative weights -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QatlibOpenQuestions.Foundations.IntegerEnergyBounds

/-- A positive weighted spectral contribution above a cutoff pays at least that
cutoff times its nonnegative weight. The weights are cleared-denominator squared masses. -/
theorem high_spectral_mass (rows : List (Int × Int)) (cutoff : Int)
    (h : ∀ row ∈ rows, cutoff ≤ row.1 ∧ 0 ≤ row.2) :
    cutoff * (rows.map Prod.snd).sum ≤
      (rows.map fun row => row.1 * row.2).sum := by
  induction rows with
  | nil => simp
  | cons row tail ih =>
    obtain ⟨hcut, hpos⟩ := h row (by simp)
    have hrow := Int.mul_le_mul_of_nonneg_right hcut hpos
    have htail := ih (fun entry he => h entry (by simp [he]))
    simp only [List.map_cons, List.sum_cons, Int.mul_add]
    exact Int.add_le_add hrow htail

/-- A nonnegative local Rayleigh witness survives assembly by summation. -/
theorem local_le_assembled (energies : List Int) (localEnergy : Int)
    (hlocal : localEnergy ∈ energies) (hpos : ∀ e ∈ energies, 0 ≤ e) :
    localEnergy ≤ energies.sum := by
  induction energies with
  | nil => simp at hlocal
  | cons e es ih =>
    have he := hpos e (by simp)
    have ht : ∀ t ∈ es, 0 ≤ t := fun t ht => hpos t (by simp [ht])
    simp only [List.mem_cons] at hlocal
    rcases hlocal with heq | hmem
    · have hall : 0 ≤ es.sum := by
        clear ih hpos he heq
        induction es with
        | nil => simp
        | cons t ts ih =>
          have h₁ := ht t (by simp)
          have h₂ := ih (fun v hv => ht v (by simp [hv]))
          simp only [List.sum_cons]
          omega
      simp only [List.sum_cons]
      omega
    · have htail := ih hmem ht
      simp only [List.sum_cons]
      omega

/-- Local majorants sum with one common scale. The macroface gather can
    bound the summed masses independently by its incidence multiplicity. -/
theorem gather_majorant {K : Type} (cells : List K) (mass energy : K → Int)
    (ref : Int) (hlocal : ∀ k ∈ cells, energy k ≤ ref * mass k) :
    (cells.map energy).sum ≤ ref * (cells.map mass).sum := by
  induction cells with
  | nil => simp
  | cons k ks ih =>
    have hk := hlocal k (by simp)
    have ht := ih (fun j hj => hlocal j (by simp [hj]))
    simp only [List.map_cons, List.sum_cons, Int.mul_add]
    omega

/-- Per-cell upper and lower trace-energy comparisons survive arbitrary shared assembly. -/
theorem trace_assembly (s : List (Int × Int)) (c C : Int)
    (h : ∀ i ∈ s, c * i.1 ≤ i.2 ∧ i.2 ≤ C * i.1) :
    c * (s.map Prod.fst).sum ≤ (s.map Prod.snd).sum ∧
      (s.map Prod.snd).sum ≤ C * (s.map Prod.fst).sum := by
  induction s with
  | nil => simp
  | cons i s ih =>
    obtain ⟨hli, hhi⟩ := h i (by simp)
    obtain ⟨hlt, hht⟩ := ih (fun j hj => h j (by simp [hj]))
    simp only [List.map_cons, List.sum_cons, Int.mul_add]
    exact ⟨Int.add_le_add hli hlt, Int.add_le_add hhi hht⟩

end QatlibOpenQuestions.Foundations.IntegerEnergyBounds
