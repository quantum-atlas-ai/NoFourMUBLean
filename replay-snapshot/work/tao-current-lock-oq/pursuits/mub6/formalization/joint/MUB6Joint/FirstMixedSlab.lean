import MUB6Joint.HintCover
import MUB6Joint.Seed0Native.Slab10_05
import Lean.Util.CollectAxioms

/-! Continuous coverage on a source region with both ordinary and refined terminal labels. -/
set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.FirstMixedSlab
open Hadamard6 NoFourMUBs NoFourMUBs.StageC
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

/-- Every normalized point in the closed mixed sub-slab has a rejected or physically labelled neighborhood. -/
theorem physical (β : I6 → ℝ) (h0 : β j0 = 0) (h1 : 5/6 ≤ β m1 ∧ β m1 ≤ 11/12)
    (h2 : 5/12 ≤ β m2 ∧ β m2 ≤ 1/2) (cube : ∀ j, 0 ≤ β j ∧ β j ≤ 1) :
    ∃ (u : I6 → ℝ) (a : ℝ), u j0 = 0 ∧ 0 ≤ a ∧ (∀ j, |β j-u j| ≤ a) ∧
      ((∀ δ, Admissible (Tmat tcfg2 tq2) tq2.rHbar tq2.nbar pq.rbar pq.rFbar δ →
        LeafRej ((1/(2*Real.pi)) • Pmat tab.pq) δ u a) ∨ HintOwners.Labelled u a) := by
  have am : T1_10 ∈ L1 := List.get_mem L1 ⟨10,by decide⟩
  have bm : T2_5 ∈ L2 := List.get_mem L2 ⟨5,by decide⟩
  apply HintCover.closed_sub T1_10 T2_5 am bm _ Seed0Native.Slab10_05.checked β h0 _ _ cube
  · rw [show T1_10.k = 168 by decide +kernel, abs_le]
    constructor <;> linarith [h1.1,h1.2]
  · rw [show T2_5.k = 88 by decide +kernel, abs_le]
    constructor <;> linarith [h2.1,h2.2]

#print axioms physical
run_cmd do
  for ax in ← Lean.collectAxioms ``physical do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end MUB6Joint.FirstMixedSlab
