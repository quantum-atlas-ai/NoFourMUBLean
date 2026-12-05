from pathlib import Path
from continue_proofs_dec03 import t,w,build,done
from direct_projected_tube_geometry import audit
p=t/'sc175-native-shared-geometry';a=w/'.lake/mub6-upstream/kernel_atlas/lean/KernelAtlas/X/SC175'
g=t/'33-at-published-sc175-radii';g.mkdir(exist_ok=True);dest=p/'SC175Consumer'
def put(name,s):
 for d in [g,dest]:
  f=d/(name+'.lean')
  if f.exists():assert f.read_text()==s
  else:f.write_text(s)
orig=(a/'SigmaData.lean').read_text();table=orig[orig.index('noncomputable def tabN'):orig.index('set_option maxHeartbeats 0 in')];err=next(l for l in orig.splitlines() if l.startswith('noncomputable def e0q'))
bars=(a/'PilotSlabBars.lean').read_text();op=bars[bars.index('/-- The published Fourier'):bars.index('/-- Every real phase')]
check=next(l for l in (a/'SigmaOperator.lean').read_text().splitlines() if l.startswith('theorem e0OK_'))
name='NoFourMUBs.KernelAtlas.X.SC175.ReplayWindows.SourceOperator'
s='''import KernelAtlas.X.SC175.T2Data
import KernelAtlas.E0K
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace '''+name+'''
open Hadamard6 NoFourMUBs NoFourMUBs.StageC NoFourMUBs.KernelAtlas

'''+table+err+'\n\n'+check+'\n\n'+op+audit('source_op')+'end '+name+'\n'
put('PublishedOperator',s)
ns='NoFourMUBs.KernelAtlas.X.SC175.ReplayWindows.Windows33'
s='''import SC175Consumer.Windows33
import SC175Consumer.PublishedOperator
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option warningAsError true
namespace '''+ns+'''
open Hadamard6 NoFourMUBs NoFourMUBs.StageC NoFourMUBs.KernelAtlas

/-- Each of the 33 certified continuous SC175 windows at the four published radii and the original operator bound. -/
theorem at_bars (i : Fin windows.length) (β : I6 → ℝ) (h0 : β j0 = 0)
    (h1 : |β m1 - (L1.get (windows.get i).first).k / 192| ≤ 2 ^ 3 / 192)
    (h2 : |β m2 - (L2.get (windows.get i).second).k / 192| ≤ 2 ^ 3 / 192)
    (hβ : ∀ j, 0 ≤ β j ∧ β j ≤ 1) :
    Covered (Pmat tab.pq) (Tmat tcfg2 tq2) tq2.rHbar tq2.nbar pq.rbar pq.rFbar cfg.W0 (leafL labs2) β :=
  covered i (Rat.cast_nonneg.mpr (by decide +kernel)) SourceOperator.source_op
    le_rfl le_rfl le_rfl le_rfl le_rfl β h0 h1 h2 hβ

'''+audit('at_bars')+'end '+ns+'\n'
put('Windows33AtBars',s)
assert done('four-original-sc175-at-published-radii') and done('sc175-continuous-cohort-Windows33')
build('shared-33-geometry-at-original-radii',p,['SC175Consumer.Windows33AtBars'],10)
