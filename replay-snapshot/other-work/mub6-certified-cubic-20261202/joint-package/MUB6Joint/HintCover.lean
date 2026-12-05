import MUB6Joint.HintOwners
import MUB6Joint.HintNorm
import MUB6Joint.HintTangentData
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

/-! Reduce the complete continuous first-seed leaf cover to 144 concrete integer sub-slab checks. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 65536

namespace MUB6Joint.HintCover
open Hadamard6 NoFourMUBs NoFourMUBs.StageC
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

/-- The first two coarse coordinates each have exactly twelve cases. -/
def Checks : Prop := ∀ c₁ ∈ L1, ∀ c₂ ∈ L2, ∃ hs,
  subL cfg t2cfg HintOwners.hinted c₁ c₂ L3 L4 L5 hs = true

private theorem params : T2ParOK cfg pq t2cfg tq2 := by decide +kernel

private theorem nonneg : 0 ≤ (pq.Kbar:ℝ) := by
  exact_mod_cast (show 0 ≤ pq.Kbar by decide +kernel)

/-- A single successful sub-slab check gives the original continuous cover
throughout that closed region, including any parent requiring further subdivision. -/
theorem closed_sub (c₁ c₂ : CT) (mem₁ : c₁ ∈ L1) (mem₂ : c₂ ∈ L2) (hs : List ℕ)
    (ok : subL cfg t2cfg HintOwners.hinted c₁ c₂ L3 L4 L5 hs = true)
    (β : I6 → ℝ) (h0 : β j0 = 0) (h1 : |β m1 - (c₁.k:ℝ)/192| ≤ 2^3/192)
    (h2 : |β m2 - (c₂.k:ℝ)/192| ≤ 2^3/192) (cube : ∀ j, 0 ≤ β j ∧ β j ≤ 1) :
    ∃ (u : I6 → ℝ) (a : ℝ), u j0 = 0 ∧ 0 ≤ a ∧ (∀ j, |β j-u j| ≤ a) ∧
      ((∀ δ, Admissible (Tmat tcfg2 tq2) tq2.rHbar tq2.nbar pq.rbar pq.rFbar δ →
        LeafRej ((1/(2*Real.pi)) • Pmat tab.pq) δ u a) ∨ HintOwners.Labelled u a) := by
  obtain ⟨W,A,B,C,D,E⟩ := tabB_spec tabOK
  obtain ⟨_,_,r3,r4,r5⟩ := rootsOK
  have cov := subL_sound parOK params W nonneg center_opnorm le_rfl le_rfl le_rfl le_rfl le_rfl
    HintOwners.hinted HintOwners.allowed HintOwners.hint_ok (A _ mem₁) (B _ mem₂) C D E r3 r4 r5 ok β h0 h1 h2 cube
  exact HintOwners.classified _ _ _ _ _ _ _ _ h0 cov

/-- Coverage of every normalized vector by a closed rejected or continuously labelled
leaf, assuming only the finite integer checks for the released center and frame. -/
theorem closed (checks : Checks) (β : I6 → ℝ) (h0 : β j0 = 0) (cube : ∀ j, 0 ≤ β j ∧ β j ≤ 1) :
    ∃ (u : I6 → ℝ) (a : ℝ), u j0 = 0 ∧ 0 ≤ a ∧ (∀ j, |β j-u j| ≤ a) ∧
      ((∀ δ, Admissible (Tmat tcfg2 tq2) tq2.rHbar tq2.nbar pq.rbar pq.rFbar δ →
        LeafRej ((1/(2*Real.pi)) • Pmat tab.pq) δ u a) ∨ HintOwners.Labelled u a) := by
  obtain ⟨W,A,B,C,D,E⟩ := tabB_spec tabOK
  obtain ⟨r1,r2,r3,r4,r5⟩ := rootsOK
  have cov := topL_sound parOK params W nonneg center_opnorm le_rfl le_rfl le_rfl le_rfl le_rfl
    HintOwners.hinted HintOwners.allowed HintOwners.hint_ok A B C D E r1 r2 r3 r4 r5 checks β h0 cube
  exact HintOwners.classified _ _ _ _ _ _ _ _ h0 cov

#print axioms closed
run_cmd do
  for n in #[``closed_sub,``closed] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end MUB6Joint.HintCover
