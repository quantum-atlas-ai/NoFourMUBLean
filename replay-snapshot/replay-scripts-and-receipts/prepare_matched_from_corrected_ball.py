"""Check the direct consumer from whole-ball correction to the published C1 field."""
from collections import deque
from pathlib import Path
import re

from continue_proofs_dec03 import build,t

n=t.parent/'mub6-fourier-sc175-20261204'
root=t.parent/'mub6-fourier-strict-20261203'
joint=root/'.lake/mub6-joint/work/package'
kit=n/'pursuits/mub6/formalization/joint'
mod='MUB6Joint.SideSigns.CorrectedCharts'
text='''import MUB6Joint.SideSigns.SourceBridge
import MUB6Joint.PilotBox.Envelope
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.SideSigns.Pilot
open Matrix Metric Hadamard6 NoFourMUBs NoFourMUBs.SeedAtlas
open QatlibOpenQuestions.MUB6.SeedAtlas QatlibOpenQuestions.MUB6.FourierSeedReuse
open MUB6Joint.MixedFourier.Pilot MUB6Joint.PilotBox.Envelope
open MatchedChart GramContinuation PhysicalNormalMap ProjectedPredictor
open SourceChartCoordinates MatchedPhaseError
open SourceEnclosure (sourceAngles)
open ObservedSides (sourcePoint)

/-- A corrected physical phase on the published closed ball supplies C1 for its original parameter chart. -/
theorem from_corrected (i : Fin 4) (limits : WholeBall.Bounds)
    (radius : limits.r = (Group00.records.get i).2.val.radius)
    (budget : limits.budget = (Group00.records.get i).2.val.normal)
    (q : Phase) (a : TangentNormal) (b : QuadraticNormal)
    (correction : Corrected limits q (fun j => ((chart i).theta j : ℝ))
      ((Rat.castHom ℝ).mapMatrix (chart i).frame) a b
      (NormalGram.lift (Group00.records.get i).2.val.phases)
      (physicalFrame (Group00.records.get i).2.val)) : MatchedChart i := by
  obtain ⟨f, _, _, _, _, completed⟩ := correction
  apply from_source_gram i
  intro w hw
  have inside : sourcePoint w ∈ closedBall 0 (limits.r : ℝ) := by
    change dist (sourcePoint w) 0 ≤ _
    rw [dist_zero_right, EuclideanSpace.norm_eq, radius]
    simpa only [sourcePoint, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs, wnorm] using hw
  obtain ⟨_, hGram, corners, error⟩ := completed (sourcePoint w) inside
  refine ⟨_, hGram, ?_, ?_⟩
  · intro j
    simpa only [sourceAngles, Matrix.mulVec, dotProduct, Pi.add_apply, sourcePoint] using corners j
  · simpa only [budget] using error

#print axioms from_corrected
run_cmd do
  for ax in ← Lean.collectAxioms ``from_corrected do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.SideSigns.Pilot
'''
pat=re.compile(r'^(?:(?:private|public|meta) )?import ((?:MUB6Joint|QatlibOpenQuestions)\.[\w.]+)[ \t]*$',re.M)
queue=deque(pat.findall(text))
seen=set()
missing=[]
while queue:
    m=queue.popleft()
    if m in seen:
        continue
    seen.add(m)
    r=Path(*m.split('.')).with_suffix('.lean')
    dst=(joint if m.startswith('MUB6Joint.') else root)/r
    if not dst.is_file():
        origin=(kit if m.startswith('MUB6Joint.') else n)/r
        content=origin.read_bytes()
        dst.parent.mkdir(parents=True,exist_ok=True)
        dst.write_bytes(content)
        missing.append(m)
    queue.extend(pat.findall(dst.read_text()))
source=joint/Path(*mod.split('.')).with_suffix('.lean')
source.parent.mkdir(parents=True,exist_ok=True)
with source.open('x') as fd:
    fd.write(text)
print('Prepared',len(missing),'missing exact research source modules.',flush=True)
build('use-the-corrected-published-ball-for-matched-c1',joint,[mod],8)
