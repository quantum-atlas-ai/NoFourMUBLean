import KernelAtlas.X.SC175.Subslabs.Cell00_00
import KernelAtlas.X.SC175.Subslabs.Cell00_01
import KernelAtlas.X.SC175.Subslabs.Cell00_02
import KernelAtlas.X.SC175.Subslabs.Cell00_08
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.Tangent2L
import Mathlib.Tactic.FinCases
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.PilotSlabs
open Hadamard6 NoFourMUBs NoFourMUBs.StageC NoFourMUBs.KernelAtlas

/-- The second tree root of each of the four original physical slabs. -/
noncomputable def second : Fin 4 → CT := ![T2_0,T2_1,T2_2,T2_8]

private theorem second_mem (i : Fin 4) : second i ∈ L2 := by
  fin_cases i
  · exact List.mem_cons_self ..
  · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))))

private theorem checked (i : Fin 4) :
    ∃ hs, subL cfg t2cfg (leafLH labs2 labT2 408) T1_0 (second i) L3 L4 L5 hs = true := by
  fin_cases i
  · exact ⟨_, sub2_0_0⟩
  · exact ⟨_, sub2_0_1⟩
  · exact ⟨_, sub2_0_2⟩
  · exact ⟨_, sub2_0_8⟩

private theorem params : T2ParOK cfg pq t2cfg tq2 := by decide +kernel
private theorem labels : labTreeOK labs2 labT2 408 = true := by decide +kernel

/-- True continuous ray coverage on each of the four native slabs in the published Stage C geometry. -/
theorem covered (i : Fin 4) {rH n r rF K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ z, cnorm (Qop ((1 / (2 * Real.pi)) • Pmat tab.pq) z) ≤ K * cnorm z)
    (hKb : K ≤ pq.Kbar) (hr : r ≤ pq.rbar) (hrF : rF ≤ pq.rFbar)
    (hrH : rH ≤ tq2.rHbar) (hn : n ≤ tq2.nbar)
    (β : I6 → ℝ) (h0 : β j0 = 0) (h1 : |β m1 - T1_0.k / 192| ≤ 2 ^ 3 / 192)
    (h2 : |β m2 - (second i).k / 192| ≤ 2 ^ 3 / 192)
    (hβ : ∀ j, 0 ≤ β j ∧ β j ≤ 1) :
    Covered (Pmat tab.pq) (Tmat tcfg2 tq2) rH n r rF cfg.W0 (leafL labs2) β := by
  obtain ⟨hW, a, b, c, d, e⟩ := tabB_spec tabOK
  obtain ⟨_, _, r3, r4, r5⟩ := rootsOK
  obtain ⟨hs, ok⟩ := checked i
  exact subL_sound parOK params hW hK0 hK hKb hr hrF hrH hn
    (leafLH labs2 labT2 408) (leafL labs2) (leafLH_imp labs2 labT2 408 (labTree_mem labels))
    (a _ (List.mem_cons_self ..)) (b _ (second_mem i)) c d e r3 r4 r5 ok β h0 h1 h2 hβ

#print axioms covered
run_cmd do
  for ax in ← Lean.collectAxioms ``covered do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175.PilotSlabs
