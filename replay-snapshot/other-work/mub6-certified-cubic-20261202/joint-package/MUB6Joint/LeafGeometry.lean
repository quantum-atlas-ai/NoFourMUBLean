import NoFourMUBs.SeedAtlas.Cert
import QatlibOpenQuestions.OpenQuestions.MUB6.StageCAdaptiveGrid
import QatlibOpenQuestions.OpenQuestions.MUB6.StageCTerminalLabels
import Mathlib.Logic.Equiv.Fin.Basic
import Lean.Util.CollectAxioms

/-! The release's continuous covering fields on a pruned tree and a checked surviving terminal bin. -/

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.LeafGeometry
open Hadamard6 NoFourMUBs NoFourMUBs.StageC
open QatlibOpenQuestions.MUB6
open StageCAdaptiveGrid

/-- Exact htree and hu0 fields for the mixed 12/24/48/96-resolution cover in release coordinates. -/
theorem adaptive_tree (a : Cell 12 → Prop) (b : Cell 24 → Prop) (c : Cell 48 → Prop) :
    let L := {q : Address // selected a b c q}
    (∀ l : L, l.val.phase (finSumFinEquiv j0) = 0) ∧
    ∀ β : I6 → ℝ, β j0 = 0 → (∀ j, 0 ≤ β j ∧ β j ≤ 1) →
      ∃ l : L, 0 ≤ l.val.radius ∧ ∀ j, |β j - l.val.phase (finSumFinEquiv j)| ≤ l.val.radius := by
  let e : I6 ≃ Fin 6 := finSumFinEquiv
  refine ⟨fun l => fixed l.val, ?_⟩
  intro β h0 cube
  let v := fun i => β (e.symm i)
  have he : e.symm 0 = j0 := by decide +kernel
  obtain ⟨l,hr,h⟩ := cover a b c v (by simpa [v,he] using h0) (fun i => cube (e.symm i))
  refine ⟨l, hr, fun i => ?_⟩
  simpa only [v, Equiv.symm_apply_apply] using h (e i)

/-- Source hsmall and the positive hleaf alternative for every verified terminal-bin assignment. -/
theorem kept (l : StageCTerminal.Label) (ok : l.check = true) (u : ℕ) (mem : u ∈ l.bins) :
    (l.radius : ℝ) < 1/10 ∧ ∀ x : I6 → ℝ, ∑ j, x j = 0 →
      ∑ j, (x j)^2 ≤ 29/6*(1/192:ℝ)^2 →
      InLabel (fun j => StageCTerminal.phase l.center (finSumFinEquiv j)) l.radius
        (fun j => e (StageCTerminal.phase u (finSumFinEquiv j) + x j)) := by
  obtain ⟨small,h,k,μ,eq,mean,norm⟩ := l.wrap ok u mem
  let ix : I6 ≃ Fin 6 := finSumFinEquiv
  refine ⟨small, ?_⟩
  intro x hx hs
  refine inLabel_of_wrap (h := fun j => h (ix j)) (k := fun j => k (ix j))
    (μ := μ) (X := Real.sqrt (29/6)/192) (fun j => eq (ix j)) ?_ ?_ hx ?_
  · rw [ix.sum_comp]
    exact mean
  · unfold vnorm
    change Real.sqrt (∑ j, (fun t => (h t)^2) (ix j)) + _ ≤ _
    rw [ix.sum_comp (fun t => (h t)^2)]
    exact norm
  · apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · calc _ ≤ _ := hs
           _ = _ := by norm_num [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 29/6)]

#print axioms adaptive_tree
#print axioms kept
run_cmd do
  for n in #[``adaptive_tree, ``kept] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end MUB6Joint.LeafGeometry
