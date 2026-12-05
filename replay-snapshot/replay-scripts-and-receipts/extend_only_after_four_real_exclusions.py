"""Specialize the certified SC175 placement and actual Stage C theorem to all 97 released seed identifiers."""
from pathlib import Path
from fractions import Fraction
from continue_proofs_dec03 import t,w,build,done
from direct_projected_tube_geometry import audit
import gzip,json,hashlib,time,subprocess,sys
kit=t/'fourier-tube-original-geometry';joint=w/'.lake/mub6-joint/work/package';mix=joint/'MUB6Joint/Mixed'
src=Path('QatlibOpenQuestions/OpenQuestions/MUB6');qname='QatlibOpenQuestions.OpenQuestions.MUB6'
g=json.loads(gzip.decompress((w/'pursuits/mub6/notes/fourier-seed-enclosures.json.gz').read_bytes()))
assert len(g)==97 and [r['index'] for r in g[:4]]==[2346,2569,2598,2634]
s='import MUB6Joint.Mixed.FourPlacedExclusion\nimport '+qname+'.FourierSeedEnclosures.Whole\n'+''.join('import '+qname+f'.FourierTube.Group{i:02d}\n' for i in range(25))+'''import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.MixedFourier.SourceTube.Complete
open Hadamard6 NoFourMUBs NoFourMUBs.SeedAtlas
open QatlibOpenQuestions.MUB6 QatlibOpenQuestions.MUB6.FourierSeedReuse
open MUB6Joint.MixedFourier.SourceTube

/-- Each explicit source proof is stored together with the actual identifier and parameter witness it checks. -/
structure Row where
  entry : Fin 2775 × {s : Witness // s.check = true}
  fit : FourierTube.Fit
  accepted : FourierTube.checks entry.2.val fit = true

/-- All 97 Fourier affine records, paired with the directly checked tangent approximation at that same seed. -/
def original : List Row := [
'''
lines=[]
for j,row in enumerate(g):
 i=row['index'];prefix=f'FourierSeedReuse.Group{j//4:02d}.';proof=f'FourierTube.Group{j//4:02d}.'
 lines.append(f'  ⟨({i},⟨{prefix}seed{i},{prefix}seed{i}_checked⟩),{proof}fit{i},{proof}valid{i}⟩')
s+=',\n'.join(lines)+''']

/-- The ordered source entries agree definitionally with the original complete release list. -/
theorem same_entries : original.map Row.entry = Whole.records := rfl

/-- Actual SC175 placement of every original Fourier source enclosure, including all original normal errors. -/
theorem original_placement (i : Fin Whole.records.length) : Placed (Whole.records.get i).2.val := by
  let j : Fin original.length := ⟨i.val,by simpa only [← same_entries,List.length_map] using i.isLt⟩
  have found : (original.get j).entry = Whole.records.get i := by
    simp only [← same_entries,List.get_eq_getElem,List.getElem_map]
    rfl
  rw [← found]
  exact placed_of_fit _ (original.get j).fit (original.get j).entry.2.property (original.get j).accepted

/-- Unconditional quartet exclusion on the 97 original affine domains at the exact published radii. -/
theorem all_exclude (i : Fin Whole.records.length) :
    let s := (Whole.records.get i).2.val
    ∀ (Q : RMat6) (N : Matrix I6 I6 ℤ) (w : Fin 4 → ℝ), wnorm w ≤ s.radius →
      frob (Q-center s-tang (dirs s) w-wind N) ≤ s.normal → ¬ QuartetEdge (phaseMat Q) :=
  quartet_excluded _ (original_placement i)

'''+audit('all_exclude')+'end MUB6Joint.MixedFourier.SourceTube.Complete\n'
(kit/'Direct97.lean').write_text(s)
while not done('fourier-source-group00-direct-exclusion'):time.sleep(40)
while not done('fourier-source-tube-Group24'):time.sleep(40)
while not (w/src/'FourierTube/Group24.lean').exists():time.sleep(12)
gen=t/'generated-97-candidate';whole=w/src/'FourierSeedEnclosures/Whole.lean'
if not whole.is_file():whole.write_bytes((gen/'Whole.lean').read_bytes())
assert all((w/src/'FourierSeedEnclosures'/p.name).read_bytes()==p.read_bytes() for p in gen.glob('*.lean'))
file=mix/'Direct97.lean'
if file.exists():assert file.read_text()==s
else:file.write_text(s)
build('direct-original-seed-exclusion-all97',joint,['MUB6Joint.Mixed.Direct97'],10)
