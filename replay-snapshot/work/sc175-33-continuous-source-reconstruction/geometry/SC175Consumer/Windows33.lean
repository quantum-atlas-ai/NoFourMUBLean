import KernelAtlas.SC175Replay.Windows33
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.ReplayWindows.Windows33
open Hadamard6 NoFourMUBs NoFourMUBs.StageC NoFourMUBs.KernelAtlas

private theorem params : T2ParOK cfg pq t2cfg tq2 := by decide +kernel
private theorem labels : labTreeOK labs2 labT2 408 = true := by decide +kernel

/-- Original continuous ray coverage throughout every certified window in this cohort. -/
theorem covered (i : Fin windows.length) {rH n r rF K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ z, cnorm (Qop ((1 / (2 * Real.pi)) • Pmat tab.pq) z) ≤ K * cnorm z)
    (hKb : K ≤ pq.Kbar) (hr : r ≤ pq.rbar) (hrF : rF ≤ pq.rFbar)
    (hrH : rH ≤ tq2.rHbar) (hn : n ≤ tq2.nbar) (β : I6 → ℝ) (h0 : β j0 = 0)
    (h1 : |β m1 - (L1.get (windows.get i).first).k / 192| ≤ 2 ^ 3 / 192)
    (h2 : |β m2 - (L2.get (windows.get i).second).k / 192| ≤ 2 ^ 3 / 192)
    (hβ : ∀ j, 0 ≤ β j ∧ β j ≤ 1) :
    Covered (Pmat tab.pq) (Tmat tcfg2 tq2) rH n r rF cfg.W0 (leafL labs2) β := by
  obtain ⟨hw, a, b, c, d, e⟩ := tabB_spec tabOK
  obtain ⟨_, _, r3, r4, r5⟩ := rootsOK
  obtain ⟨hs, ok⟩ := checked i
  exact subL_sound parOK params hw hK0 hK hKb hr hrF hrH hn
    (leafLH labs2 labT2 408) (leafL labs2) (leafLH_imp labs2 labT2 408 (labTree_mem labels))
    (a _ (List.get_mem _ _)) (b _ (List.get_mem _ _)) c d e r3 r4 r5 ok β h0 h1 h2 hβ

#print axioms covered
run_cmd do
  for ax in ← Lean.collectAxioms ``covered do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.ReplayWindows.Windows33
