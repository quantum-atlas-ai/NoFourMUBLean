"""Bind the four original fits to their own SC175 rays and then to the entire original Stage C certificate."""
from continue_proofs_dec03 import t,w,build,done
from pathlib import Path
from direct_projected_tube_geometry import audit
import time,re
geo=w/'.lake/mub6-upstream';joint=w/'.lake/mub6-joint/work/package';kit=t/'fourier-tube-original-geometry';dest=joint/'MUB6Joint/Mixed'
def store(name,s):
 for f in [kit/(name+'.lean'),dest/(name+'.lean')]:
  if f.exists():assert f.read_text()==s
  else:f.write_text(s)
def header(mods):
 return ''.join('import '+m+'\n' for m in mods)+'''import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
namespace MUB6Joint.MixedFourier.SourceTube
open Hadamard6 NoFourMUBs NoFourMUBs.SeedAtlas NoFourMUBs.StageC NoFourMUBs.KernelAtlas
open NoFourMUBs.KernelAtlas.X.SC175
open QatlibOpenQuestions.MUB6 QatlibOpenQuestions.MUB6.FourierSeedReuse
'''
def generate():
 hdr=header(['MUB6Joint.Mixed.SourceTube','QatlibOpenQuestions.OpenQuestions.MUB6.FourierTube.Group00','KernelAtlas.X.SC175.DirectTube'])
 fits=['FourierTube.Group00.fit'+str(i) for i in [2346,2569,2598,2634]]
 q='''/-- All matrices in a given source enclosure have an equivalent representative in the original SC175 admissible set. -/
def Placed (s : Witness) : Prop :=
  ∀ (Q : RMat6) (N : Matrix I6 I6 ℤ) (w : Fin 4 → ℝ), wnorm w ≤ (s.radius:ℝ) →
    frob (Q-center s-tang (dirs s) w-wind N) ≤ (s.normal:ℝ) →
    ∃ Δ : RMat6, Equivalent (phaseMat Q) (E ((1/(2*Real.pi)) • Pmat tab.pq + Δ)) ∧
      Admissible (Tmat tcfg2 tq2) tq2.rHbar tq2.nbar pq.rbar pq.rFbar Δ

/-- Interpret a closed source fit at the exact four SC175 radii (rational bars in cycles). -/
theorem placed_of_fit (s : Witness) (f : FourierTube.Fit) (orig : s.check = true) (ok : FourierTube.checks s f = true) : Placed s := by
  intro Q N w hw hn
  obtain ⟨δ,hor,eqv,near,plane⟩ := fitted s f orig ok Q N w hw hn
  obtain ⟨Δ,link,ad⟩ := DirectTube.at_tangent hor near plane
  exact ⟨Δ,equivalent_trans eqv link,ad⟩

private def pilotFit : Fin 4 → FourierTube.Fit := !['''+', '.join(fits)+''']

/-- Every phase in any of the four original Group00 affine enclosures satisfies the SC175 admissibility conditions up to equivalence. -/
theorem original_four (i : Fin 4) : Placed (Group00.records.get i).2.val := by
  apply placed_of_fit _ (pilotFit i) (Group00.records.get i).2.property
  fin_cases i
'''+''.join(f'  · exact FourierTube.Group00.valid{i}\n' for i in [2346,2569,2598,2634])
 store('FourPlaced',hdr+'\n'+q+'\n'+audit('original_four')+'end MUB6Joint.MixedFourier.SourceTube\n')
 orig=(t/'group00-actual-stagec-windows/Group00Windows.lean').read_text()
 s=orig[orig.index('/-- A point'):orig.index('#print axioms')]
 s=s.replace('group00_windows','original_windows').replace('      Hadamard6.IsHadamard (phaseMat Q) →\n','').replace('intro Q N w hw hn had','intro Q N w hw hn').replace('group00_admissible i Q N w hw hn had','original_four i Q N w hw hn')
 store('FourPlacedWindows',header(['MUB6Joint.Mixed.FourPlaced','KernelAtlas.X.SC175.PilotSlabBars'])+'\n'+s.strip()+'\n\n'+audit('original_windows')+'end MUB6Joint.MixedFourier.SourceTube\n')
 s='''/-- Use the actual released global Stage C graph and phase tree on any originally represented SC175 perturbation. -/
theorem quartet_excluded (s : Witness) (h : Placed s) (Q : RMat6) (N : Matrix I6 I6 ℤ) (w : Fin 4 → ℝ)
    (hw : wnorm w ≤ s.radius) (hn : frob (Q-center s-tang (dirs s) w-wind N) ≤ s.normal) : ¬ QuartetEdge (phaseMat Q) := by
  obtain ⟨Δ,eqv,ad⟩ := h Q N w hw hn
  let C := stageC2 (Rat.cast_nonneg.mpr (by decide +kernel)) PilotSlabs.source_op le_rfl le_rfl le_rfl le_rfl le_rfl
  exact fun quartet => C.excludes ad (quartetEdge_of_equivalent eqv quartet)

/-- The four original affine enclosures exclude a quartet at every represented matrix. -/
theorem four_exclude (i : Fin 4) :
    let s := (Group00.records.get i).2.val
    ∀ (Q : RMat6) (N : Matrix I6 I6 ℤ) (w : Fin 4 → ℝ), wnorm w ≤ s.radius →
      frob (Q-center s-tang (dirs s) w-wind N) ≤ s.normal → ¬ QuartetEdge (phaseMat Q) :=
  quartet_excluded _ (original_four i)
'''
 store('FourPlacedExclusion',header(['MUB6Joint.Mixed.FourPlaced','KernelAtlas.X.SC175.PilotSlabBars','KernelAtlas.X.SC175.StageC2'])+'\n'+s+'\n'+audit('four_exclude')+'end MUB6Joint.MixedFourier.SourceTube\n')
def wait(k):
 while not done(k):time.sleep(15)
def short_consumer(key,module):
 build(key,joint,[module],10)
if __name__=='__main__':
 generate()
 wait('fourier-source-affine-tangent-control')
 wait('fourier-fitting-at-released-bars')
 wait('fourier-source-tube-Group00')
 while not (w/'QatlibOpenQuestions/OpenQuestions/MUB6/FourierTube/Group00.lean').is_file():time.sleep(12)
 short_consumer('fourier-source-group00-actual-admissible','MUB6Joint.Mixed.FourPlaced')
 wait('four-original-sc175-at-published-radii')
 short_consumer('fourier-source-group00-actual-ray-windows','MUB6Joint.Mixed.FourPlacedWindows')
 build('fourier-source-group00-direct-exclusion',joint,['MUB6Joint.Mixed.FourPlacedExclusion'],10)
