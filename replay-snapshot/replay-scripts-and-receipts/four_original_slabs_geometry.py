"""Lift the four previously completed native SC175 slab checks to their original continuous phase domains."""
from continue_proofs_dec03 import t,w,build
from pathlib import Path
p=w/'.lake/mub6-upstream';root=p/'kernel_atlas/lean/KernelAtlas/X/SC175';st=t/'native-pilot-slab-geometry-sources';st.mkdir(exist_ok=True)
def put(name,s):
 for d in [root,st]:
  f=d/(name+'.lean')
  if f.exists():assert f.read_text()==s,f
  else:f.write_text(s)
ids=(0,1,2,8)
hdr='\n'.join('import KernelAtlas.X.SC175.Subslabs.Cell00_'+str(i).zfill(2) for i in ids)
s=hdr+'''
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
  fin_cases i <;> simp only [second, L2, List.mem_cons, List.mem_nil_iff, or_false] <;> tauto

private theorem checked (i : Fin 4) :
    ∃ hs, subL cfg t2cfg (leafLH labs2 labT2 408) T1_0 (second i) L3 L4 L5 hs = true := by
  fin_cases i
'''+''.join(f'  · exact ⟨_, sub2_0_{i}⟩\n' for i in ids)+'''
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
'''
s=s.replace('  fin_cases i <;> simp only [second, L2, List.mem_cons, List.mem_nil_iff, or_false] <;> tauto', '  fin_cases i\n'+'\n'.join('  · exact '+'List.mem_cons_of_mem _ ('*j+'List.mem_cons_self ..'+')'*j for j in ids))
put('PilotSlabs',s)
put('PilotSlabBars',"""import KernelAtlas.X.SC175.PilotSlabs
import KernelAtlas.X.SC175.Sigma
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
namespace NoFourMUBs.KernelAtlas.X.SC175.PilotSlabs
open Hadamard6 NoFourMUBs NoFourMUBs.StageC NoFourMUBs.KernelAtlas

/-- The published Fourier center satisfies the operator bound with its original rational upper bound. -/
theorem source_op (z : I6 → ℂ) :
    cnorm (Qop ((1 / (2 * Real.pi)) • Pmat tab.pq) z) ≤ (pq.Kbar:ℝ) * cnorm z := by
  have eq : tabN.pq = tab.pq := by funext i j; rfl
  rw [← eq]
  exact opnorm_sound e0OK_ (by decide +kernel : 1 + e0q/4 ≤ pq.Kbar^2)
    (by decide +kernel : 0 ≤ pq.Kbar) z

/-- Every real phase in the four physical slabs is covered at the four original Stage C upper bounds. -/
theorem covered_at_bars (i : Fin 4) (β : I6 → ℝ) (h0 : β j0 = 0)
    (h1 : |β m1-T1_0.k/192| ≤ 2^3/192) (h2 : |β m2-(second i).k/192| ≤ 2^3/192)
    (hβ : ∀ j, 0 ≤ β j ∧ β j ≤ 1) :
    Covered (Pmat tab.pq) (Tmat tcfg2 tq2) tq2.rHbar tq2.nbar pq.rbar pq.rFbar cfg.W0 (leafL labs2) β :=
  covered i (Rat.cast_nonneg.mpr (by decide +kernel)) source_op le_rfl le_rfl le_rfl le_rfl le_rfl β h0 h1 h2 hβ

#print axioms covered_at_bars
run_cmd do
  for ax in ← Lean.collectAxioms ``covered_at_bars do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175.PilotSlabs
""")
build('four-original-sc175-continuous',p,['KernelAtlas.X.SC175.PilotSlabs'],10)
build('four-original-sc175-at-published-radii',p,['KernelAtlas.X.SC175.PilotSlabBars'],10)
