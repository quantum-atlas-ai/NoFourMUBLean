from pathlib import Path
from continue_proofs_dec03 import t,w,done,build
import re,time,shutil
qa=t/'group00-geometry-qa';st=t/'four-center-rectangles'
rroot=Path('QatlibOpenQuestions/OpenQuestions/MUB6');root=w/rroot
gfile='SeedAtlasCenterGauge.lean';raw=(root/gfile).read_text()
start=raw.index('/-- Convert entrywise physical phase errors');end=raw.index('/-- The prescribed center',start)
block=raw[start:end];signature,body=block.split(' := by\n',1)
sig=signature.replace('theorem center_gauge_of_close (h v : Space)','theorem matrix_gauge_of_close (H : Matrix S S ℂ) (stored : Matrix S S ℚ)\n    (roundtrip : ∀ i j, |hRat (Matrix.of (dephase stored)) i j-stored i j| ≤ 1/2^40)').replace('actualH h v','H')
b=body.replace('actualH h v','H').replace('storedDeph','(Matrix.of (dephase stored))').replace('(stored_roundtrip i j)','(roundtrip i j)')
general=sig+' := by\n'+b+signature+' :=\n  matrix_gauge_of_close (actualH h v) stored stored_roundtrip δ target δ0 small target0 mass close\n\n'
new=raw[:start]+general+raw[end:]
def put(f,s):
    f.parent.mkdir(parents=True,exist_ok=True)
    if not f.exists() or f.read_text()!=s:f.write_text(s)
put(st/gfile,new);put(qa/rroot/gfile,new)
stack=['QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasCenterGauge'];seen=set()
while stack:
    n=stack.pop()
    if n in seen:continue
    seen.add(n);p=Path(*n.split('.')).with_suffix('.lean');dest=qa/p
    if not dest.exists():put(dest,(w/p).read_text())
    stack+=re.findall(r'^(?:public )?import (QatlibOpenQuestions\.[\w.]+)',dest.read_text(),re.M)
source=(root/'SeedAtlasSharpCenterGauge.lean').read_text()
def section(a,b):return source[source.index(a):source.index(b)]
s='''import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasCenterGauge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.PilotBox.Gauge
open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Orientation Trig StoredJacobian NormalGram CenterPhaseLift

'''
s+='''abbrev Values := Matrix S S Short

/-- Sine and cosine coordinates of the recorded dephased phase, using the unrounded endpoints. -/
'''+section('def fine (','private theorem fine_initial').replace('def fine (i','def fine (data : Values) (i').replace('angles (withZero i) j','data i j')
s+='''/-- The given dyadic boxes and the doubled angle traces use the same stored horizontal reference. -/
structure Checks (s : Tables) (stored : Matrix S S ℚ) (data : Values) : Prop where
  traces : ∀ i j, (data i j).check = true
  angles : ∀ i j, i ≠ 0 → (data i j).angle = -dephase stored i j
  initialFine : ∀ i j, let a := data i j
                       initial shortD a.first (a.angle/2^16) (1/2^61) = true
  boxes : ∀ i j,
    |(box s (1/2^26) i j).re.m - fine data i j true| + (box s (1/2^26) i j).re.r + 1/2^29 +
    (|(box s (1/2^26) i j).im.m - fine data i j false| + (box s (1/2^26) i j).im.r + 1/2^29) ≤ 1/2^23
  roundtrip : ∀ i j, |hRat (Matrix.of (dephase stored)) i j-stored i j| ≤ 1/2^40

variable {s : Tables} {stored : Matrix S S ℚ} {data : Values}

'''
frag=section('private theorem fine_trig','theorem actual_phase_close_fine')
frag=frag.replace('fine_trig (i','fine_trig (c : Checks s stored data) (i').replace('fine i j','fine data i j').replace('angles (withZero i) j','data i j').replace('short_ok (withZero i) j','c.traces i j').replace('fine_initial i j','c.initialFine i j')
u=frag.index('    rw [angle_ok');v=frag.index('  obtain ⟨c,s⟩',u);frag=frag[:u]+'    exact_mod_cast c.angles i j en\n'+frag[v:]
s+=frag
frag=section('theorem actual_phase_close_fine','theorem center_gauge_fine')
u=frag.index(' :\n    ‖actualH')
frag='''private theorem entry_close (c : Checks s stored data) (H : Matrix S S ℂ)
    (memH : ∀ i j, (box s (1/2^26) i j).Mem (H i j)) (i j : S)'''+frag[u:]
frag=frag.replace('actualH h v','H').replace('centerBox (1/2^18)','box s (1/2^26)').replace('all_entries h v hh hv i j','memH i j').replace('fine_trig i j','fine_trig c i j').replace('fine_boxes i j','c.boxes i j').replace('fine i j','fine data i j').replace('1/130000','1/2^23')
frag=frag.replace('obtain ⟨c,s⟩ :=','obtain ⟨cosine,sine⟩ :=').replace(' at c s',' at cosine sine').replace('r,t,c,s]','r,t,cosine,sine]')
s+=frag
s+='''/-- The lifted complex phases lie on the horizontal branch with a Euclidean error of at most 2⁻¹⁸. -/
theorem center (c : Checks s stored data) (H : Matrix S S ℂ)
    (memH : ∀ i j, (box s (1/2^26) i j).Mem (H i j)) :
    ∃ q : Matrix S S ℝ, (∀ i j, (‖H i j‖:ℂ)*unitPhase (q i j)=H i j) ∧
      Real.sqrt (sqMass (NormalBasis.horizontal q-lift stored)) ≤ 1/2^18 :=
  matrix_gauge_of_close H stored c.roundtrip (1/2^23) (1/2^18)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (entry_close c H memH)

#print axioms center
end MUB6Joint.PilotBox.Gauge
'''
def lib(name,s):
    put(st/(name+'.lean'),s);put(qa/'MUB6Joint/PilotBox'/(name+'.lean'),s)
lib('Gauge',s)
for i in (2346,2569,2598,2634):
    data=(t/'physical-gram-repro/four-pilots'/f'Stored{i}.lean').read_text()
    rows=re.findall(r'!\[(t\d+(?:, t\d+){5})\]',data.split('private def data :',1)[1].split('private def raw',1)[0])[:5]
    assert len(rows)==5
    names=set(re.findall(r't\d+',','.join(rows)))
    constants='\n'.join(line for line in data.splitlines() if re.match(r'private def t\d+ :',line) and line.split()[2] in names)
    rows=[rows[0],*rows]
    bind=f'''import MUB6Joint.PilotBox.Gauge
import MUB6Joint.PilotBox.Seed{i}
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group00
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 80000
namespace MUB6Joint.PilotBox.Seed{i}
open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open QatlibOpenQuestions.MUB6.FourierSeedReuse
open Center Trig Trig.Record{i} CenterPhaseLift StoredJacobian NormalGram PublishedFlat.Physical

{constants}

private def data : Gauge.Values := Matrix.of ![\n  '''+',\n  '.join('!['+row+']' for row in rows)+f''']

private theorem gauges : Gauge.Checks tables Group00.seed{i}.phases data := by
  constructor <;> decide +kernel

/-- Full matrix polar lift and horizontal error on this pair of original root boxes. -/
theorem center_gauge (h v : Space) (hh : h ∈ closedBall (rationalPoint horizontalCenter) horizontal.ε)
    (hv : v ∈ closedBall (rationalPoint verticalCenter) vertical.ε) :
    let H := whole (rationalPoint horizontalTheta) h v
    ∃ q : Matrix S S ℝ, (∀ i j, (‖H i j‖:ℂ)*unitPhase (q i j)=H i j) ∧
      Real.sqrt (sqMass (NormalBasis.horizontal q-lift Group00.seed{i}.phases)) ≤ 1/2^18 :=
  Gauge.center gauges _ (physical h v hh hv)

#print axioms center_gauge
run_cmd do
  for ax in ← Lean.collectAxioms ``center_gauge do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {{ax}}"

end MUB6Joint.PilotBox.Seed{i}
'''
    lib('Gauge'+str(i),bind)
build('source-matrix-gauge-parametric',qa,['QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasCenterGauge'],8)
while not done('fourier-original-rectangle-sound'):time.sleep(20)
build('original-four-quantitative-gauge',qa,['MUB6Joint.PilotBox.Gauge'],8)
for i in (2346,2569,2598,2634):
    while not done('fourier-original-rectangles-'+str(i)):time.sleep(20)
    build('original-physical-phase-gauge-'+str(i),qa,['MUB6Joint.PilotBox.Gauge'+str(i)],8)
