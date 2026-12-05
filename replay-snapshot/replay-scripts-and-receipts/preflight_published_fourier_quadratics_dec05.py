"""Replay the original chart radii with physical center rectangles and exact derivative tensors."""

from fractions import Fraction
import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys
import time

from continue_proofs_dec03 import t

pursuit = t.parent / 'mub6-fourier-sc175-20261204/pursuits/mub6'
sys.path.insert(0, str(pursuit / 'experiments'))
from check_atlas_tangent_norms import EXPECTED_SHA256, scaled_integers
from check_fourier_group00_quadratic import (
    CENTER_SCALE, calc_one, delta_columns, scaled_columns, up_sqrt,
)
from check_fourier_group00_tangent import MUB6, read_atlas, read_normal_columns
from check_seed_atlas_cap_rows import decode_dyadic
from export_fourier_wholeball_scalar_rows import bounds, published_indices


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def read_gzip(path):
    return json.loads(gzip.decompress(path.read_bytes()))


center_source = t / 'fourier-all-97-center-gauges-dec05.json'
tangent_source = t / 'all-original-fourier-physical-tangent-inputs-dec05.json'
scalar_source = pursuit / 'notes/fourier-97-wholeball-scalar-witnesses.json.gz'
tangent_norms_source = pursuit / 'notes/atlas-tangent-norm-bounds.json.gz'
receipt = t / 'published-fourier-original-wholeball-quadratic-preflight-dec05.json'
center_data = json.loads(center_source.read_bytes())['records']
scalar_data = {s['seed_index']: s for s in read_gzip(scalar_source)}
tangent_norms = read_gzip(tangent_norms_source)
assert tangent_norms['atlas_sha256'] == EXPECTED_SHA256
atlas = read_atlas()
frozen_frame = MUB6 / 'SeedAtlasFrozenFrameData.lean'
frozen_basis = MUB6 / 'SeedAtlasFrozenBasisData.lean'
normal_denom, normal_columns = scaled_columns(read_normal_columns(frozen_frame, frozen_basis))
deltas = delta_columns(normal_columns)
source_inputs = {p.name:digest(p) for p in
                 (center_source, scalar_source, tangent_norms_source, frozen_frame, frozen_basis)}
result = {'kernel_verified': False, 'source_sha256': source_inputs, 'seeds': {}}
if receipt.exists():
    result = json.loads(receipt.read_bytes())
    assert result['source_sha256'] == source_inputs

ids = [i for i in published_indices() if i not in (2346, 2569, 2598, 2634)]
priority = (2681, 2683, 2685, 2687)
assert all(i in ids for i in priority)
for index in [*priority, *(i for i in ids if i not in priority)]:
    key = str(index)
    if key in result['seeds']:
        continue
    while True:
        tangent_data = json.loads(tangent_source.read_bytes())
        assert tangent_data['center_sha256'] == source_inputs[center_source.name]
        t_witness = tangent_data['seeds'].get(key, {})
        if 'inverse_spectral_upper' in t_witness:
            break
        time.sleep(15)
    tables = center_data[key]['tables']
    center = [[(Fraction(a, CENTER_SCALE), Fraction(b, CENTER_SCALE))
               for a,b in zip(re_row, im_row, strict=True)]
              for re_row,im_row in zip(tables['re'], tables['im'], strict=True)]
    raw = atlas[index]
    witness = scalar_data[index]
    base = bounds(witness)
    assert base['r'] == decode_dyadic(raw['r']) and base['budget'] == decode_dyadic(raw['n'])
    denominator, _, _, spectral_cap = scaled_integers(raw, tangent_norms['bounds'][index])
    ball = (base['r'], base['budget'], Fraction(spectral_cap, denominator), source_inputs[scalar_source.name])
    inverse = Fraction(t_witness['inverse_spectral_upper'])
    defect = up_sqrt(Fraction(t_witness['identity_defect_squared']), 1, 2**27)
    inverse_sha = sha256(json.dumps(t_witness['left_inverse_numerators'], separators=(',', ':')).encode()).hexdigest()
    entry = {'inverse_matrix_sha256': inverse_sha, 'inverse_norm_upper': str(inverse),
             'normal_defect_upper': str(defect)}
    try:
        entry['bounds'] = calc_one(index, t_witness, atlas, deltas, normal_denom, center=center, ball=ball,
                                   inverse_bound=inverse, inverse_defect=defect)
    except AssertionError as error:
        entry['failed_estimates'] = [str(x) for x in error.args]
        print(index, 'requires a different estimate', entry['failed_estimates'], flush=True)
    result['seeds'][key] = entry
    temp = receipt.with_suffix('.writing')
    temp.write_text(json.dumps(result, indent=2) + '\n')
    temp.replace(receipt)

