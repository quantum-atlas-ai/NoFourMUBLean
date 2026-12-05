"""Apply both authentic nonzero sparse multipliers to the canonical original SC175 ray geometry."""
from continue_proofs_dec03 import t,w,build,done
from pathlib import Path
import hashlib,json,re,subprocess,time
qa=w/'.lake/mub6-upstream';src=t/'sc175-pair-hints';lib='KernelAtlas.X.SC175.PairReplay.'
folder=qa/'kernel_atlas/lean/KernelAtlas/X/SC175/PairReplay';folder.mkdir(exist_ok=True,parents=True)
meta=json.loads((src/'source.json').read_bytes());up=t.parent/'mub6-intake-20261201/no-four'
raw=subprocess.check_output(['git','-C',up,'show',meta['upstream']+':kernel_atlas/lean/KernelAtlas/X/SC175/Hints2.lean'])
assert hashlib.sha256(raw).hexdigest()==meta['source_sha256']
def put(n,s):
    f=folder/(n+'.lean')
    if f.exists():assert f.read_text()==s,f
    else:f.write_text(s)
for k in 'OU':
    h=dict(json.loads((src/('H'+k+'r.json')).read_bytes())[0])[297]
    a=(src/('Pair0297'+k+'.lean')).read_text()
    assert h and a.count(str(h)+' = true')==1 and f'joint{k}B tab cfg pq t2cfg tq2' in a
    put('Pair0297'+k,a)
name='pair0297'
s='''import KernelAtlas.X.SC175.PairReplay.Pair0297O
import KernelAtlas.X.SC175.PairReplay.Pair0297U
import KernelAtlas.X.SC175.PilotSlabBars
import KernelAtlas.Joint2S
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.PairReplay
open Hadamard6 NoFourMUBs NoFourMUBs.StageC NoFourMUBs.KernelAtlas

/-- For the actual 0th and 297th labels, the original certified perturbations exclude both kinds of edges. -/
theorem pair0297 (δ : RMat6) (ad : Admissible (Tmat t2cfg.tc tq2) tq2.rHbar tq2.nbar pq.rbar pq.rFbar δ) :
    let A := labs2.getD 0 labD
    let B := labs2.getD 297 labD
    let P := (1/(2*Real.pi)) • Pmat tab.pq
    EdgeOExcl P δ A.v A.s B.v B.s ∧ EdgeUExcl P δ A.v A.s B.v B.s := by
  let B := labs2.getD 297 labD
  have label : B.w1 < 192 ∧ B.w2 < 192 ∧ B.w3 < 192 ∧ B.w4 < 192 ∧ B.w5 < 192 := by decide +kernel
  have params : T2ParOK cfg pq t2cfg tq2 := by decide +kernel
  have hn : 0 ≤ (pq.Kbar:ℝ) := Rat.cast_nonneg.mpr (by decide +kernel)
  exact ⟨jointOB_sound parOK params tabOK label pair0297O hn PilotSlabs.source_op
      le_rfl le_rfl le_rfl le_rfl le_rfl δ ad,
    jointUB_sound parOK params tabOK label pair0297U hn PilotSlabs.source_op
      le_rfl le_rfl le_rfl le_rfl le_rfl δ ad⟩

#print axioms pair0297
run_cmd do
  for ax in ← Lean.collectAxioms ``pair0297 do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175.PairReplay
'''
put('Physical0297',s)
build('canonical-original-0297-both',qa,[lib+'Pair0297O',lib+'Pair0297U'],10)
while not done('four-original-sc175-at-published-radii'):time.sleep(20)
build('canonical-physical-edge0297',qa,[lib+'Physical0297'],10)
