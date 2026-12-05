"""Replay the two side signatures using the original cap 2346:1 corner."""
from itertools import product
from pathlib import Path
import sys

run = Path(__file__).resolve().parent
repo = run.parent/'mub6-fourier-sc175-20261204'
sys.path.insert(0,str(repo/'pursuits/mub6/experiments'))
from atlas_affine_transfers import read_atlas
from export_fourier_side_bounds import render, signed_modes, vector

cert = run.parent/'mub6-intake-20261201/no-four/proof/seed_atlas/results/seed_atlas_certificate.json.gz'
raw = read_atlas(cert)['seeds']
source = raw[2346]
cap = source['caps']['caps'][1]
transfer = source['transfers'][cap['group_index']]
assert (transfer['g'],transfer['target'],raw[2711]['o'],transfer['rows'],transfer['cols']) == (
    'id',2711,1,[2,1,0],[5,1,4])
rows = transfer['rows']+[i for i in range(6) if i not in transfer['rows']]
cols = transfer['cols']+[j for j in range(6) if j not in transfer['cols']]
patched = {'P':[source['P'][6*i+j] for i,j in product(rows,cols)]}
witness = f'''import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group00
import Mathlib.Data.Fin.VecNotation

set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.SideSigns.Cap2346Sides
open QatlibOpenQuestions.MUB6.FourierSeedReuse

/-- Ordered cap rows, followed by the original ascending complement. -/
def rows : Fin 6 → Fin 6 := {vector(map(str,rows))}

/-- Ordered cap columns, followed by the original ascending complement. -/
def cols : Fin 6 → Fin 6 := {vector(map(str,cols))}

/-- Read the original coefficient data in the prescribed corner ordering.
The side-bound calculation uses the phase table, direction coefficients and radii. -/
def reordered : Witness :=
  let source := Group00.seed2346
  {{ source with
    phases := fun i j => source.phases (rows i) (cols j)
    frame := {{ source.frame with u := fun i j k => source.frame.u (rows i) (cols j) k }} }}

end MUB6Joint.SideSigns.Cap2346Sides
'''
for work in ('group00-geometry-qa','sc175-upper-four-source-joint'):
    out = run/work/'MUB6Joint/SideSigns'
    (out/'Cap2346Sides.lean').write_text(witness)
    for lower in (False,True):
        suffix='Lower' if lower else 'Right'
        text=render(2346,patched,signed_modes(),lower)
        text=text.replace('import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group00',
                          'import MUB6Joint.SideSigns.Cap2346Sides')
        text=text.replace('MUB6Joint.SideSigns.Seed2346'+suffix,'MUB6Joint.SideSigns.Cap2346'+suffix)
        text=text.replace('Group00.seed2346','Cap2346Sides.reordered')
        (out/f'Cap2346{suffix}.lean').write_text(text)
