"""Stage all published physical phase center enclosures in the shared joint project."""
from hashlib import sha256
import json
from pathlib import Path
import re
from time import sleep

from continue_proofs_dec03 import build, t

project = t / 'group00-geometry-qa'
source = t / 'oq-mub6-70cd56c9'
branch = t.parent / 'mub6-fourier-sc175-20261204'
rectangles = t / 'fourier-all-97-center-rectangles-dec05.json'
gauges = t / 'fourier-all-97-center-gauges-dec05.json'
base = 'QatlibOpenQuestions.OpenQuestions.MUB6'
outer = 'MUB6Joint.PilotBox.PublishedCenters'
folder = project / Path(*outer.split('.'))
folder.mkdir(exist_ok=True)


def install(name):
    path = Path(*name.split('.')).with_suffix('.lean')
    target = project / path
    if not target.is_file():
        candidate = next(x / path for x in (source, branch) if (x / path).is_file())
        target.parent.mkdir(exist_ok=True, parents=True)
        target.write_bytes(candidate.read_bytes())
    imports = re.findall(r'^(?:public )?import (QatlibOpenQuestions\.[\w.]+)', target.read_text(), re.M)
    for dep in imports:
        dep_path = Path(*dep.split('.')).with_suffix('.lean')
        if not (project / dep_path).is_file():
            install(dep)
    return target


def vector(values):
    return '![' + ', '.join(map(str, values)) + ']'


def matrix(rows):
    return 'Matrix.of ![\n    ' + ',\n    '.join(vector(r) for r in rows) + ']'


def checked(names):
    decls = ', '.join('``' + name for name in names)
    return '\n'.join('#print axioms ' + name for name in names) + f'''
run_cmd do
  for decl in #[{decls}] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {{ax}}"
'''


def put(name, imports, namespace, text):
    header = ''.join(f'import {item}\n' for item in imports) + '''import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0
'''
    path = folder / (name + '.lean')
    contents = header + f'\nnamespace {namespace}\n\n{text}\nend {namespace}\n'
    if not path.exists() or path.read_text() != contents:
        path.write_text(contents)


def stage_rectangles(records):
    for key, item in records.items():
        seed = f'Seed{int(key):04}'
        rec = f'{base}.CenterAtlasBatch.Record{int(key):04}'
        installed = install(rec)
        assert sha256(installed.read_bytes()).hexdigest() == item['lean_sha256']
        fields = '\n'.join(f'  {label} := {matrix(item["tables"][label])}'
                           for label in ('re','im','yr','yi'))
        put(seed, ['MUB6Joint.PilotBox.Core', rec], f'{outer}.{seed}', f'''open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record{int(key):04} PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
{fields}

private theorem checks : Checks tables horizontal vertical horizontalTheta horizontalCenter verticalCenter
    horizontalSide verticalSide horizontalSeed := by
  constructor <;> decide +kernel

/-- The completed matrix through the two original sides has the certified center rectangle. -/
theorem physical (h v : Space) (hh : h ∈ closedBall (rationalPoint horizontalCenter) horizontal.ε)
    (hv : v ∈ closedBall (rationalPoint verticalCenter) vertical.ε) :
    ∀ i j, (box tables (1/2^26) i j).Mem (whole (rationalPoint horizontalTheta) h v i j) :=
  encloses checks h v hh hv

''' + checked(['physical']))


def stage_gauges(records):
    for pos, (key, item) in enumerate(records.items()):
        seed = f'Seed{int(key):04}'
        group = f'Group{pos//4:02}'
        witness = f'{base}.FourierSeedEnclosures.{group}'
        install(witness)
        values = []
        for row in item['gauge']['traces']:
            pts = []
            for col in row:
                a = col['angle']
                a = a if '/' in a else a+'/1'
                p = ['⟨' + ', '.join(map(str,col[k])) + '⟩' for k in ('first','last','coarse')]
                pts.append('⟨(' + a + '), ' + ', '.join(p) + '⟩')
            values.append(pts)
        put('Gauge'+key, ['MUB6Joint.PilotBox.Gauge', f'{outer}.{seed}', witness], f'{outer}.{seed}', f'''open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open QatlibOpenQuestions.MUB6.FourierSeedReuse
open Center Trig Trig.Record{int(key):04} CenterPhaseLift StoredJacobian NormalGram PublishedFlat.Physical

private def data : Gauge.Values := {matrix(values)}

private theorem gauges : Gauge.Checks tables {group}.seed{key}.phases data := by
  constructor <;> decide +kernel

/-- The actual analytic center is on a phase branch within the checked distance of the original chart. -/
theorem center_gauge (h v : Space) (hh : h ∈ closedBall (rationalPoint horizontalCenter) horizontal.ε)
    (hv : v ∈ closedBall (rationalPoint verticalCenter) vertical.ε) :
    let H := whole (rationalPoint horizontalTheta) h v
    ∃ q : Matrix S S ℝ, (∀ i j, (‖H i j‖:ℂ)*unitPhase (q i j)=H i j) ∧
      Real.sqrt (sqMass (NormalBasis.horizontal q-lift {group}.seed{key}.phases)) ≤ 1/480000 :=
  Gauge.center_tighter gauges _ (physical h v hh hv)

''' + checked(['center_gauge']))


if __name__ == '__main__':
    rect = json.loads(rectangles.read_bytes())['records']
    stage_rectangles(rect)
    print(f'Staged {len(rect)} original rectangles.', flush=True)
    build('published-fourier-group04-exact-center-rectangles', project,
          [f'{outer}.Seed{i}' for i in list(rect)[16:20]], 6)
    while not gauges.exists() or gauges.stat().st_size == 0:
        sleep(20)
    data = json.loads(gauges.read_bytes())['records']
    assert len(data) == len(rect) == 97
    stage_gauges(data)
    build('published-fourier-group04-quantitative-phase-lifts', project,
          [f'{outer}.Gauge{i}' for i in list(rect)[16:20]], 6)
