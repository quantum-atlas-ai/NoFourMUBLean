import KernelAtlas.SC175Replay.Data
import Lean.Util.CollectAxioms
import Lean.Elab.Command

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.ReplayLabels
open NoFourMUBs.KernelAtlas

private def key (a : Lab) : Nat × Nat × Nat × Nat × Nat × Nat :=
  (a.w1, a.w2, a.w3, a.w4, a.w5, a.sn)

private def defaultLabel : Lab := ⟨0,0,0,0,0,0⟩

private theorem key_injective : Function.Injective key := by
  intro a b e
  cases a
  cases b
  simp only [key, Prod.mk.injEq] at e
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := e
  rfl

private theorem key_at_index : ∀ b : Fin 408,
    key (labT2 b.val) = key (labs2.getD b.val defaultLabel) := by
  decide +kernel

/-- Every indexed physical label is a member of the original SC175 release list. -/
theorem all_labels (b : Nat) (hb : b < 408) : labT2 b ∈ labs2 := by
  have length : 408 ≤ labs2.length := by decide +kernel
  have hb' := Nat.lt_of_lt_of_le hb length
  have e := key_injective (key_at_index ⟨b,hb⟩)
  change labT2 b = labs2.getD b defaultLabel at e
  rw [e, ← List.getElem_eq_getD (h := hb') defaultLabel]
  exact List.getElem_mem hb'

#print axioms all_labels
run_cmd do
  for ax in ← Lean.collectAxioms ``all_labels do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.ReplayLabels
