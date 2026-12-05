import KernelAtlas.X.SC175.L2Data
import KernelAtlas.Tangent2L
import KernelAtlas.X.SC175.Subslabs.Cell00_04
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Continuous
open Hadamard6 NoFourMUBs NoFourMUBs.StageC NoFourMUBs.KernelAtlas

private theorem params : T2ParOK cfg pq t2cfg tq2 := by decide +kernel
private theorem labels : labTreeOK labs2 labT2 408 = true := by decide +kernel

/-- Continuous Stage C coverage on the actual phase slab with first two root coordinates (0,4). -/
theorem covered04 {rH n r rF K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ z, cnorm (Qop ((1 / (2 * Real.pi)) • Pmat tab.pq) z) ≤ K * cnorm z)
    (hKb : K ≤ pq.Kbar) (hr : r ≤ pq.rbar) (hrF : rF ≤ pq.rFbar)
    (hrH : rH ≤ tq2.rHbar) (hn : n ≤ tq2.nbar)
    (β : I6 → ℝ) (h0 : β j0 = 0)
    (h1 : |β m1 - T1_0.k / 192| ≤ 2 ^ 3 / 192)
    (h2 : |β m2 - T2_4.k / 192| ≤ 2 ^ 3 / 192)
    (hβ : ∀ j, 0 ≤ β j ∧ β j ≤ 1) :
    Covered (Pmat tab.pq) (Tmat tcfg2 tq2) rH n r rF cfg.W0 (leafL labs2) β := by
  obtain ⟨hW, a, b, c, d, e⟩ := tabB_spec tabOK
  obtain ⟨_, _, r3, r4, r5⟩ := rootsOK
  have a0 : T1_0 ∈ L1 := List.mem_cons_self ..
  have b4 : T2_4 ∈ L2 := by
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
  exact subL_sound parOK params hW hK0 hK hKb hr hrF hrH hn
    (leafLH labs2 labT2 408) (leafL labs2) (leafLH_imp labs2 labT2 408 (labTree_mem labels))
    (a _ a0) (b _ b4) c d e r3 r4 r5 sub2_0_4 β h0 h1 h2 hβ

#print axioms covered04
run_cmd do
  for ax in ← Lean.collectAxioms ``covered04 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175.Continuous
