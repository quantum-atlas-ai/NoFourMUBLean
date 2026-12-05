"""Retain the original 97 Fourier balls' exact scalar continuation inputs."""
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
import sys

from assemble_actual_sc175_upper_join import JOINT, NEW, put
from continue_97_after_exact_roots_dec05 import pending
from continue_proofs_dec03 import t

sys.path.insert(0,str(NEW/'pursuits/mub6/experiments'))
from capture_atlas_center_sides import rational
from capture_wholeball_scalar_bounds import replay
from export_fourier_seed_enclosures import rational as lean_rat
from export_wholeball_scalar_bounds import FIELDS


root = t/'fourier-97-original-scalar-replay'
upstream = t.parent/'mub6-intake-20261201/no-four'
endpoint = 'QatlibOpenQuestions.OpenQuestions.MUB6'


def capture(seed):
    out = root/f'{seed}.json'
    if out.exists():
        data = json.loads(out.read_bytes())
    elif seed in [2346,2569,2598,2634]:
        data = json.loads((t/f'group00-c1-scalars/{seed}.json').read_bytes())
    else:
        data = replay(upstream,seed)
    assert data['seed_index']==seed
    assert data['source_commit']=='827b48379bf52fc0272654afe54f682f7eb77036'
    assert data['source_atlas_sha256']=='33ad9798eb7a5585c486f2427a6b223867a43b308b7f184467b4cd5956bd8baf'
    put(out,(json.dumps(data,sort_keys=True,indent=2)+'\n').encode())
    return data,sha256(out.read_bytes()).hexdigest()


def group_module(group, records):
    suffix = f'Group{group:02d}'
    ns = f'MUB6Joint.MixedFourier.Scalars.{suffix}'
    lines = [f'import {endpoint}.SeedAtlasWholeBall',
             f'import {endpoint}.FourierSeedEnclosures.{suffix}',
             'import Lean.Util.CollectAxioms','',
             'set_option autoImplicit false','set_option warningAsError true',
             'set_option maxHeartbeats 0','',f'namespace {ns}',
             'open QatlibOpenQuestions.MUB6.SeedAtlas.WholeBall',
             'open QatlibOpenQuestions.MUB6.FourierSeedReuse','']
    for data in records:
        i = data['seed_index']
        values = {k:Fraction.from_float(float.fromhex(data[h]))
                  for k,h in [('r','r_hex'),('budget','n_hex')]}
        values.update({k:rational(data['intervals'][name][1]) for k,name in FIELDS.items()})
        lines += [f'/-- Rounded rational continuation bounds at the published radius of seed {i}. -/',
                  f'def bound{i} : Bounds where',
                  *(f'  {k} := {lean_rat(v)}' for k,v in values.items()),'',
                  f'/-- The scalar checks hold for the precise radius and normal budget of seed {i}. -/',
                  f'theorem checked{i} : bound{i}.passes = true ∧ bound{i}.r = {suffix}.seed{i}.radius ∧',
                  f'    bound{i}.budget = {suffix}.seed{i}.normal := by decide +kernel',
                  f'#print axioms checked{i}','']
    names = ', '.join(chr(96)*2+'checked'+str(data['seed_index']) for data in records)
    lines += ['run_cmd do',f'  for decl in [{names}] do',
              '    for ax in ← Lean.collectAxioms decl do',
              '      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do',
              '        throwError "{decl} uses {ax}"','',f'end {ns}','']
    put(JOINT/f'MUB6Joint/Mixed/ScalarRows/{suffix}.lean','\n'.join(lines).encode())


def main():
    expected = json.loads((pending/'source-bindings.json').read_bytes())['original_indices']
    inventory = {}
    for group in range(25):
        records = []
        for seed in expected[group*4:group*4+4]:
            data,digest = capture(seed)
            records.append(data)
            inventory[seed] = digest
        group_module(group,records)
        print('source scalar group',group,[d['seed_index'] for d in records],flush=True)
    put(root/'input-sha256.json',(json.dumps(inventory,indent=2)+'\n').encode())


if __name__ == '__main__':
    main()
