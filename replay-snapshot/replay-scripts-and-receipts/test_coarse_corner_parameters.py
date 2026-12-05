"""Find original polynomial caps where the plain normal-tube bound suffices."""
from fractions import Fraction as Q
from pathlib import Path
import json
import sys

run = Path(__file__).resolve().parent
canonical = run.parent / 'mub6-fourier-sc175-20261204'
released = run.parent / 'mub6-intake-20261201/no-four'
sys.path[0:0] = [str(canonical / 'pursuits/mub6/experiments'),
                 str(released / 'proof/seed_atlas/cert'), str(released / 'proof/atlas')]

from flint import arb, ctx
from atlas_affine_transfers import read_atlas
import patches
import seedcert
from replay_group00_corner_bounds import frozen_proof, target_predictor


def arb_q(value):
    q = Q(value)
    return arb(q.numerator) / arb(q.denominator)


data = read_atlas(released / 'proof/seed_atlas/results/seed_atlas_certificate.json.gz')
ctx.prec = 224
for seed_id in (2346, 2569, 2598, 2634):
    source = data['seeds'][seed_id]
    model = patches.normal_form(seedcert.Ball(source), ctx.prec)
    stored = json.loads((run / f'group00-original-corner-bounds/Seed{seed_id}.json').read_bytes())
    checked = {r['cap']: r['rational_grams']['target'] for r in stored['records'] if r['kind'] == 'T1'}
    transfers = {}
    same_budget, enlarged, weighted_only = [], [], []
    for i, cap in enumerate(source['caps']['caps']):
        if cap.get('mode', 'polynomial') != 'polynomial' or i not in checked:
            continue
        group_id = cap['group_index']
        group = source['transfers'][group_id]
        if group_id not in transfers:
            transfers[group_id] = patches.Transfer(model, seedcert.Ball(data['seeds'][group['target']]), group)
        tr = transfers[group_id]
        if tr.linear:
            continue
        d, f, plain = target_predictor(model, tr, {**cap, 'weighted_target': False})
        frozen = checked[i]
        if plain + arb_q(frozen['rounding_upper']) < arb_q(frozen['budget']):
            same_budget.append(i)
            continue
        try:
            frozen_proof(cap, cap, d, f, plain)
        except (AssertionError, ValueError, ZeroDivisionError):
            weighted_only.append(i)
        else:
            enlarged.append(i)
    print(seed_id, 'same budget', same_budget, 'replay with larger budget', enlarged,
          'weighted only', weighted_only, flush=True)

