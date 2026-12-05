"""Check the genuine normal inverse and tangent defects of all original Fourier charts."""
from fractions import Fraction as Q
import hashlib
import json
import math
from pathlib import Path
import sys

from continue_proofs_dec03 import t

repo=t.parent/'mub6-fourier-sc175-20261204'
sys.path.insert(0, str(repo/'pursuits/mub6/experiments'))
from check_fourier_group00_tangent import (
    ADJUSTMENT_LIMIT, RESIDUAL_LIMIT, PROPOSAL_SCALE, MUB6, adjust_tangent, check_inverse,
    dyadic_rows, gram_derivative, propose_inverse, read_atlas, read_normal_columns,
    squared_norm,
)
from export_fourier_wholeball_scalar_rows import published_indices
from check_fourier_group00_quadratic import spectral_upper


def measure_inverse(inverse, columns):
    total = Q(0)
    caps = []
    for i, row in enumerate(inverse):
        weights = [Q(num, PROPOSAL_SCALE) for num in row]
        square = Q(0)
        for j, (mid, rad) in enumerate(columns):
            center = sum(w*x for w, x in zip(weights, mid, strict=True))
            width = sum(abs(w)*x for w, x in zip(weights, rad, strict=True))
            square += (abs(int(i == j)-center)+width)**2
        total += square
        caps.append(math.ceil(square*2**40))
    return total, caps

if __name__=='__main__':
    atlas=read_atlas()
    columns=read_normal_columns(MUB6/'SeedAtlasFrozenFrameData.lean', MUB6/'SeedAtlasFrozenBasisData.lean')
    source=t/'fourier-all-97-center-gauges-dec05.json'
    centers=json.loads(source.read_bytes())['records']
    output=t/'all-original-fourier-physical-tangent-inputs-dec05.json'
    results={}
    if output.is_file():
        existing=json.loads(output.read_bytes())
        assert existing['center_sha256']==hashlib.sha256(source.read_bytes()).hexdigest()
        results=existing['seeds']
    ids=published_indices()
    assert len(ids)==len(centers)==97 and [str(i) for i in ids]==list(centers)
    four=json.loads((repo/'pursuits/mub6/notes/fourier-group00-tangent-residuals.json').read_bytes())['seeds']
    priority = [2681, 2683, 2685, 2687]
    for index in priority + [i for i in ids if i not in priority]:
        key=str(index)
        if key in results and 'inverse_spectral_upper' in results[key]:
            continue
        tables=centers[key]['tables']
        center=[[(Q(a,2**44),Q(b,2**44)) for a,b in zip(row_re,row_im,strict=True)]
                for row_re,row_im in zip(tables['re'],tables['im'],strict=True)]
        raw=atlas[index]
        stored=dyadic_rows(raw['U'],36,4)
        released=dyadic_rows(raw['Mth'],4,4)
        tangents=[adjust_tangent(stored,released,k) for k in range(4)]
        adjust=sum(error for _,error in tangents)
        defect=Q(0)
        for tangent,_ in tangents:
            mid,rad=gram_derivative(tangent,center)
            defect+=squared_norm(abs(x)+e for x,e in zip(mid,rad,strict=True))
        derivatives=[gram_derivative(column,center) for column in columns]
        rows=list(zip(*(mid for mid, _ in derivatives),strict=True))
        stored_inverse = four.get(key, results.get(key))
        inverse = stored_inverse['left_inverse_numerators'] if stored_inverse else propose_inverse(rows)
        inverse_squares = Q(sum(x*x for row in inverse for x in row), PROPOSAL_SCALE**2)
        inverse_bound = spectral_upper(inverse, PROPOSAL_SCALE, 2**12)
        identity_defect, row_caps = measure_inverse(inverse, derivatives)
        bounds = {'tangent_change':adjust<=ADJUSTMENT_LIMIT**2,
                  'tangent_residual':defect<=RESIDUAL_LIMIT**2,
                  'inverse_spectral':inverse_bound<=16,
                  'identity_defect':identity_defect<=Q(1,2048)**2}
        results[key]={'tangent_change_squared':str(adjust),'tangent_residual_squared':str(defect),
                      'inverse_squared':str(inverse_squares),'identity_defect_squared':str(identity_defect),
                      'inverse_spectral_upper':str(inverse_bound),'identity_defect_row_caps':row_caps,
                      'standard_bounds':bounds,
                      'left_inverse_numerators':inverse,'left_inverse_denominator':PROPOSAL_SCALE}
        temp=output.with_suffix('.writing')
        temp.write_text(json.dumps({'center_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),
                                    'kernel_verified':False,
                                    'seeds':{str(i):results[str(i)] for i in ids if str(i) in results}},indent=2)+'\n')
        temp.replace(output)
        print(index, len(results), 'inverse upper', float(inverse_bound),
              'inverse Frobenius', math.sqrt(inverse_squares), 'defect', math.sqrt(identity_defect),
              'outside standard estimates',[name for name, ok in bounds.items() if not ok],flush=True)
