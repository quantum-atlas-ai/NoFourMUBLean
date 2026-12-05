"""Stage Lean checks of the rational perturbation bounds on original Group00 transfer caps."""
from collections import Counter
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
import sys
import time

from continue_proofs_dec03 import build, t
from stage_remaining_group00_ball_jets import install

basis = Path('QatlibOpenQuestions/OpenQuestions/MUB6')
project = t/'group00-geometry-qa'
data = t/'group00-original-corner-bounds'
canonical = t.parent/'mub6-fourier-sc175-20261204'
group = 'Group00CornerBounds'
prefix = '.'.join((*basis.parts,group))
seeds = (2346, 2569, 2598, 2634)


def rat(value):
    exact = Fraction(value)
    return str(exact.numerator) if exact.denominator==1 else f'({exact.numerator}/{exact.denominator})'


def vector(values):
    return '!['+', '.join(map(rat,values))+']'


def matrix(values):
    return '!['+',\n    '.join(map(vector,values))+']'


def family(name, witness):
    assert all(Fraction(m)==0 for m in witness['cap_linear'])
    dim = len(witness['maps'])
    rows = [
        ('predictor', f'Fin {dim} → Fin 5 → ℚ',matrix(witness['predictor'])),
        ('scaled',f'Fin {dim} → Fin 5 → ℚ',matrix(witness['maps'])),
        ('factors','Fin 5 → Fin 5 → ℚ',matrix(witness['factors'])),
        ('pivots','Fin 5 → ℚ',vector(witness['pivots'])),
        ('normal','Fin 5 → ℚ',vector([*witness['normal'],-Fraction(witness['cap_height'])])),
        ('budget','ℚ',rat(witness['budget'])),
        ('capMultiplier','ℚ',rat(witness['cap_multiplier'])),
        ('sphereMultiplier','ℚ',rat(witness['sphere_multiplier'])),
        ('normBound','ℚ',rat(witness['norm_bound'])),
    ]
    docs = {
        'predictor':'The affine predictor from the released real interval calculation.',
        'scaled':'The predictor scaled by the unused fraction of the unit bound.',
        'factors':'Rows of the exact rational Gram factorization.',
        'pivots':'Positive weights in the Gram factorization.',
        'normal':'The original cap normal and negative height in homogeneous coordinates.',
        'budget':'The rational upper bound for the normalized residual length.',
        'capMultiplier':'Nonnegative multiplier of the cap inequality.',
        'sphereMultiplier':'Multiplier of the unit sphere equation.',
        'normBound':'A strict rational upper bound on the scaled predictor.',
    }
    entries = '\n'.join(f'/-- {docs[name]} -/\ndef {name} : {ty} :=\n  {value}\n'
                        for name,ty,value in rows)
    return f'''namespace {name}

{entries}
/-- The exact Gram identity and its rational error budget for this published cap. -/
theorem gram :
    GramCheckDim scaled factors pivots normal capMultiplier sphereMultiplier normBound ∧
    (0 < budget ∧ budget < 1) ∧ (∀ r i, predictor r i = (1-budget)*scaled r i) := by
  decide +kernel

/-- Every affine prediction on the original cap stays inside under its checked residual budget. -/
theorem perturbed_inside (z : Fin 5 → ℝ) (hunit : ∑ i, (z i)^2 = 2) (hone : z 4 = 1)
    (hcap : 0 ≤ ∑ i, (normal i : ℝ)*z i) (δ : Fin {dim} → ℝ) (hδ : ∑ r, (δ r)^2 < 1) :
    ∑ r, ((∑ i, (predictor r i : ℝ)*z i) + (budget : ℝ)*δ r)^2 < 1 :=
  with_residual scaled budget predictor gram.2.1 gram.2.2 z δ
    (transfer_of_rat_dim _ _ _ _ _ _ _ gram.1 z hunit hone hcap) hδ

#print axioms perturbed_inside
run_cmd do
  for ax in ← Lean.collectAxioms ``perturbed_inside do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {{ax}}"

end {name}
'''


def shard(seed, rows):
    text = f'''module

public import QatlibOpenQuestions.OpenQuestions.MUB6.AtlasFirstCornerPredictors
import Lean.Util.CollectAxioms

/-! Rational certificates for the original corner transfers of Fourier seed {seed}.
oq_supports: mub6
-/

public section

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace {prefix}.Seed{seed}
open Finset AtlasAffineTransfer AtlasFirstCornerPredictors

'''
    for row in rows:
        cap, target, kind = row['cap'], row['target'], row['kind']
        name = f'Cap{cap:03}'
        text += f'/- The original {kind} transfer at cap {cap} with target {target}. -/\nnamespace {name}\n'
        for key, witness in row['rational_grams'].items():
            text += family(key.capitalize(),witness)
        text += f'end {name}\n\n'
    return text+f'end {prefix}.Seed{seed}\n'


def prepare(seed):
    path = data/f'Seed{seed}.json'
    receipt = json.loads(path.read_bytes())
    assert receipt['seed']==seed
    desired = {'T1': ('target',), 'T3': ('parameter','distance')}
    checked=[]
    for row in receipt['records']:
        if row['kind']=='T0':
            continue
        assert row['verdict']['ok'], (seed,row['cap'])
        assert tuple(row['rational_grams'])==desired[row['kind']]
        checked.append(row)
    assert receipt['rational_gram_caps']==len(checked)
    base = project/basis/group/f'Seed{seed}'
    base.mkdir(parents=True,exist_ok=True)
    imports = []
    digests = {}
    for pos in range(0,len(checked),4):
        name = f'Part{pos//4:02}'
        text = shard(seed,checked[pos:pos+4])
        path = base/(name+'.lean')
        install(path,text)
        imports.append(f'public import {prefix}.Seed{seed}.{name}')
        digests[name]=sha256(path.read_bytes()).hexdigest()
    install(base/'All.lean', 'module\n\n'+'\n'.join(imports)+
            f'\n\n/-! All rational perturbation bounds for the released corner transfers of seed {seed}.\noq_supports: mub6\n-/\n')
    return {'source_sha256':digests,'caps':len(checked),'types':dict(Counter(row['kind'] for row in checked)),
            'gram_count':sum(len(row['rational_grams']) for row in checked)}


def main():
    dependency = basis/'AtlasFirstCornerPredictors.lean'
    install(project/dependency,(canonical/dependency).read_text())
    staged = {}
    for seed in seeds:
        path = data/f'Seed{seed}.json'
        while not path.is_file():
            time.sleep(10)
        staged[str(seed)] = prepare(seed)
    (data/'prepared-lean-sources.json').write_text(json.dumps(staged,indent=2)+'\n')
    if sys.argv[1:] != ['--stage-only']:
        for seed in seeds:
            build(f'original-group00-{seed}-corner-grams-in-lean',project,
                  [f'{prefix}.Seed{seed}.All'],4)


if __name__=='__main__':
    main()
