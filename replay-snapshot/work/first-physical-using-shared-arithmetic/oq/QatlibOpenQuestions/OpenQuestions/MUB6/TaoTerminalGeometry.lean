module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoStageCTerminalLabels
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoLabelRadius
import Lean.Util.CollectAxioms
import Mathlib.Tactic.Linarith

/-!
# Cyclic midpoint assignments for the Tao sieve's terminal bins
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace QatlibOpenQuestions.MUB6.TaoTerminal

open TaoStageCTerminal Qatlib.MUB.TaoGraph

structure Cluster where
  index : Fin 155
  center : ℕ
  bins : List ℕ

/-- The Tao source uses grid denominator 96, while the midpoint encoding uses
192. Squared midpoint differences have the corresponding factor of four. -/
def Cluster.check (c : Cluster) : Bool :=
  c.bins.all (fun u =>
    decide (score u c.center ≤ 4 * ((maximumNumerators[c.index.val]?.getD 0 : ℕ) : ℤ)))

/-- Winding, common phase and the original cluster radius for every assigned
midpoint. The last summand covers the entire five-phase terminal cell. -/
theorem Cluster.wrap (c : Cluster) (hc : c.check = true) (u : ℕ) (hu : u ∈ c.bins) :
    ∃ (h : Fin 6 → ℝ) (k : Fin 6 → ℤ) (μ : ℝ),
      (∀ i, phase u i - phase c.center i = h i + (k i : ℝ) + μ) ∧
      (∑ i, h i = 0) ∧
      Real.sqrt (∑ i, (h i)^2) + Real.sqrt (29/6) / 192 ≤ actualLabelRadius c.index := by
  obtain ⟨h, k, μ, hw, hz, he⟩ := midpoint_wrap u c.center
  refine ⟨h, k, μ, hw, hz, ?_⟩
  rw [he]
  have hs := of_decide_eq_true (List.all_eq_true.mp hc u hu)
  have hr : (score u c.center : ℝ) ≤ 4 * ((maximumNumerators[c.index.val]?.getD 0 : ℕ) : ℝ) := by
    exact_mod_cast hs
  dsimp only [actualLabelRadius, labelRadius]
  apply add_le_add (Real.sqrt_le_sqrt ?_) (by norm_num)
  linarith

run_cmd
  for ax in (← Lean.collectAxioms ``Cluster.wrap) do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom in Tao terminal geometry: {ax}"

end QatlibOpenQuestions.MUB6.TaoTerminal
