"""Connect the four actual center-germ and stored-gauge results to the existing whole-ball theorem."""
from pathlib import Path
import re,time
from continue_proofs_dec03 import t,w,build,done
qa=t/'group00-geometry-qa';area=Path('MUB6Joint/PilotBox');st=t/'four-center-rectangles'
root=Path('QatlibOpenQuestions/OpenQuestions/MUB6')
source=(w/root/'SeedAtlasSourceEnclosure.lean').read_text()
chunk=source.split('abbrev BoundedEnclosure',1)[1].split('/-- The original first-seed enclosure contract',1)[0]
def piece(a,b):return chunk[chunk.index(a):chunk.index(b)]
s='''import MUB6Joint.PilotBox.Margins
import MUB6Joint.Mixed.Group00PhysicalGerms
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasCenterGauge
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSignedEnclosure
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.PilotBox.Envelope
open Matrix Metric Filter
open scoped Topology ContDiff
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open QatlibOpenQuestions.MUB6.FourierSeedReuse
open Center Orientation SideGram GramContinuation MatchedChart PhysicalNormalMap ProjectedPredictor SourceChartCoordinates
open SourceEnclosure (BoundedEnclosure sourceAngles)
open MatchedPhaseError (flatten tangent quadratic)
open NormalBasis (horizontal)
open PublishedProjection (RowConvention)
open PublishedFlat.Physical (whole)
open CenterPhaseLift (unitPhase sqMass)
open MUB6Joint.MixedFourier.PilotGerms (PhysicalGerm)

/-- The released 36 by four tangent in the coordinates of the actual phase matrix. -/
noncomputable def directions (s : Witness) : Directions4 :=
  fun k i j => (s.frame.u i j k : ℝ) / s.frame.den

/-- The four remaining analytic estimates on the fixed genuine phase and its proposed derivatives. -/
structure Estimates (limits : WholeBall.Bounds) (conv : RowConvention) (w : Weights) (q : Phase)
    (m : SeedMatrix) (a : TangentNormal) (b : QuadraticNormal) (storedU : Directions4) : Prop where
'''
for key,nxt in [('jac','res'),('res','hc'),('h2','center'),('first',None)]:
    if nxt: f=piece('    (_'+key+' :','    (_'+nxt+' :').strip()
    else:f=chunk[chunk.index('    (_first :'):chunk.index('    ∃ f : Parameters')].strip().removesuffix(',')
    assert f[-1]==')';s+='  '+f[2:-1]+'\n'
s+='''
/-- The corrected phase and its complete Gram identity throughout the published closed ball. -/
abbrev Corrected (limits : WholeBall.Bounds) (q : Phase) (t : Fin 4 → ℝ) (m : SeedMatrix)
    (a : TangentNormal) (b : QuadraticNormal) (storedCenter : Phase) (storedU : Directions4) : Prop :=
'''+chunk[chunk.index('    ∃ f : Parameters'):].rstrip()+'''

/-- The actual physical family, phase lift and stored center error discharge all local germ premises of the continuation. -/
theorem continue_germ (s : Witness) (limits : WholeBall.Bounds) (conv : RowConvention)
    (accepted : BoundedEnclosure limits conv)
    {srcH srcV : Side} {θ : Fin 4 → ℚ} {h0 v0 : Fin 6 → ℚ}
    (germ : PhysicalGerm srcH srcV θ h0 v0)
    (lifted : ∀ h v : Space, h ∈ closedBall (rationalPoint h0) srcH.ε →
      v ∈ closedBall (rationalPoint v0) srcV.ε →
      let H := whole (rationalPoint θ) h v
      ∃ q : Phase, (∀ i j, (‖H i j‖:ℂ)*unitPhase (q i j)=H i j) ∧
        Real.sqrt (sqMass (horizontal q-NormalGram.lift s.phases)) ≤ (limits.gapP:ℝ))
    (m : SeedMatrix) :
    ∃ q : Phase, ∀ (w : Weights) (a : TangentNormal) (b : QuadraticNormal),
      Estimates limits conv w q m a b (directions s) →
      Corrected limits q (rationalPoint θ) m a b (NormalGram.lift s.phases) (directions s) := by
  obtain ⟨h,v,hh,hv,hc,near⟩ := germ m
  obtain ⟨q,polar,gap⟩ := lifted (h 0) (v 0) hh hv
  have at0 : sourceAngles (rationalPoint θ) m 0 = rationalPoint θ := by
    funext j
    simp [sourceAngles]
  have unit := near.self_of_nhds.1
  rw [at0] at unit
  have base : whole (sourceAngles (rationalPoint θ) m 0) (h 0) (v 0) = phaseMatrix6 q := by
    rw [at0]
    ext i j
    have ent := polar i j
    rw [unit i j,Complex.ofReal_one,one_mul] at ent
    exact ent.symm
  have center : ‖flatten (horizontal q) - flatten (NormalGram.lift s.phases)‖ ≤ (limits.gapP:ℝ) := by
    rw [← map_sub,ObservedSides.flatten_norm]
    exact gap
  refine ⟨q, ?_⟩
  intro w a b est
  apply accepted w q (rationalPoint θ) m a b (fun p => B (h p)) (fun p => C (v p))
    (fun p => ForcedCompletion.forced (B (h p)) (C (v p)) (E (sourceAngles (rationalPoint θ) m p)))
    (NormalGram.lift s.phases) (directions s) est.jac est.res hc base _ est.h2 center est.first
  filter_upwards [near] with p hp
  exact ⟨hp.1,hp.2.1⟩

#print axioms continue_germ
end MUB6Joint.PilotBox.Envelope
'''
def put(n,s):
    for f in (qa/area/(n+'.lean'),st/(n+'.lean')):
        if not f.exists() or f.read_text()!=s:f.write_text(s)
put('Envelope',s)
todo=['QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSignedEnclosure'];seen=set()
while todo:
    m=todo.pop()
    if m in seen:continue
    seen.add(m);f=Path(*m.split('.')).with_suffix('.lean');dest=qa/f
    if not dest.exists():dest.parent.mkdir(exist_ok=True,parents=True);dest.write_bytes((w/f).read_bytes())
    todo+=re.findall(r'^(?:public )?import (QatlibOpenQuestions\.[\w.]+)',dest.read_text(),re.M)
for n in (2346,2569,2598,2634):
    s=f'''import MUB6Joint.PilotBox.Envelope
import MUB6Joint.PilotBox.Gauge{n}
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.PilotBox.Envelope
open Metric QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open QatlibOpenQuestions.MUB6.FourierSeedReuse
open Trig.Record{n} GramContinuation MatchedChart SourceChartCoordinates PublishedProjection
open MUB6Joint.MixedFourier.Group00Scalars MUB6Joint.MixedFourier.PilotGerms

/-- Actual original center and frame, with continuation conditional only on the remaining four uniform estimates. -/
theorem seed{n} (conv : RowConvention) (m : SeedMatrix) :
    ∃ q : Phase, ∀ (w : Weights) (a : TangentNormal) (b : QuadraticNormal),
      Estimates (calibrated bound{n}) conv w q m a b (directions Group00.seed{n}) →
      Corrected (calibrated bound{n}) q (rationalPoint horizontalTheta) m a b
        (NormalGram.lift Group00.seed{n}.phases) (directions Group00.seed{n}) := by
  apply continue_germ Group00.seed{n} (calibrated bound{n}) conv _ physical{n} _ m
  · apply SourceEnclosure.enclosure_of_frame_le _ margin{n}.1
    exact (Rat.cast_le (K := ℝ)).mpr (by norm_num [calibrated, NormalBasis.frameBound, bound{n}])
  · intro h v hh hv
    simpa only [calibrated,Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat] using
      MUB6Joint.PilotBox.Seed{n}.center_gauge h v hh hv

#print axioms seed{n}
run_cmd do
  for ax in ← Lean.collectAxioms ``seed{n} do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {{ax}}"
end MUB6Joint.PilotBox.Envelope
'''
    put('Envelope'+str(n),s)
while not done('source-matrix-gauge-parametric') or not done('four-original-outward-phase-margins'):time.sleep(20)
build('physical-correction-through-actual-germs',qa,['MUB6Joint.PilotBox.Envelope'],8)
for n in (2346,2569,2598,2634):
    while not done('original-physical-phase-gauge-'+str(n)):time.sleep(20)
    build('original-germ-quantitative-enclosure-'+str(n),qa,['MUB6Joint.PilotBox.Envelope'+str(n)],8)
