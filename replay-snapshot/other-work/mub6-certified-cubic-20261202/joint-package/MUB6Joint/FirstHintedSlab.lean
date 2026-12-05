import MUB6Joint.HintTangentData
import MUB6Joint.HintNorm
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

/-! Continuous exclusion on one entire unsplit source sub-slab at seed zero. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 65536
set_option maxHeartbeats 1500000

namespace MUB6Joint.FirstHintedSlab
open Hadamard6 NoFourMUBs NoFourMUBs.StageC
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

def hints : List ℕ := [0, 0, 0, 0, 1486090832250637158, 3083016418012940530, 6617876192849342, 185793938667261950, 21, 3243689877542541522, 3688456045311711178, 3190399198938310538, 1738389340252399050, 0, 1957468348384025282, 2001502585580305258, 4202041693442143214, 3463275811852445314, 4337045602403353374, 3743520394580935738, 9, 9, 0, 9, 0, 1830383391578573714, 2839286412764259618, 13, 1623165031725550774, 0, 4608227721328144994, 3386713656039000682, 0, 3440757040528927426, 3404728415434246842, 0, 3984298786632514694, 0, 0, 7250209004855006, 21, 4608525289823754034, 17, 0, 0, 4346482396474903614, 0, 3242598227772025594, 4021721615218682902, 3386713699340471034, 0, 0, 2109798302017920374]

private def noHint : LeafFnH := fun _ _ _ _ _ _ _ => false
private def noLeaf : LeafFn := fun _ _ _ _ _ _ => false

/-- Exact acceptance of the scalar and tangent constants at all four grid levels. -/
theorem parameters : T2ParOK cfg pq t2cfg tq2 := by decide +kernel

/-- All descendants are rejected with the physical signed tangent coefficients. -/
theorem checked : subL cfg t2cfg noHint T1_11 T2_2 L3 L4 L5 hints = true := by decide +kernel

/-- At every normalized phase point of the selected closed sub-slab there is a
covering bin which excludes every admissible input perturbation on the seed. -/
theorem physical (β : I6 → ℝ) (h0 : β j0 = 0)
    (h1 : |β m1 - (T1_11.k:ℝ)/192| ≤ 2^3/192) (h2 : |β m2 - (T2_2.k:ℝ)/192| ≤ 2^3/192)
    (cube : ∀ j, 0 ≤ β j ∧ β j ≤ 1) :
    ∃ (u : I6 → ℝ) (a : ℝ), u j0 = 0 ∧ 0 ≤ a ∧ (∀ j, |β j-u j| ≤ a) ∧
      ∀ δ, Admissible (Tmat tcfg2 tq2) tq2.rHbar tq2.nbar pq.rbar pq.rFbar δ →
        LeafRej ((1/(2*Real.pi)) • Pmat tab.pq) δ u a := by
  obtain ⟨W,A,B,C,D,E⟩ := tabB_spec tabOK
  obtain ⟨_,_,r3,r4,r5⟩ := rootsOK
  have am : T1_11 ∈ L1 := List.get_mem L1 ⟨11,by decide⟩
  have bm : T2_2 ∈ L2 := List.get_mem L2 ⟨2,by decide⟩
  have pos : 0 ≤ (pq.Kbar:ℝ) := by exact_mod_cast (show 0 ≤ pq.Kbar by decide +kernel)
  obtain ⟨u,a,hu,ha,hβ,hcase⟩ := subL_sound parOK parameters W pos center_opnorm
    le_rfl le_rfl le_rfl le_rfl le_rfl noHint noLeaf (fun _ _ _ _ _ _ _ h => h)
    (A _ am) (B _ bm) C D E r3 r4 r5 checked β h0 h1 h2 cube
  refine ⟨u,a,hu,ha,hβ,?_⟩
  rcases hcase with reject | ⟨_,_,_,_,_,_,_,h⟩
  · exact reject
  · exact False.elim (Bool.noConfusion h)

#print axioms physical
run_cmd do
  for ax in ← Lean.collectAxioms ``physical do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end MUB6Joint.FirstHintedSlab
