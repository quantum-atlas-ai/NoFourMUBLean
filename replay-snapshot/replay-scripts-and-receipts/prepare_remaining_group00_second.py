"""Prepare each remaining Group00 second tensor from the published phase frame and exact dyadic center data."""
from hashlib import sha256
from pathlib import Path
from fractions import Fraction
import json
import re
import sys

from continue_proofs_dec03 import t

root=t.parent/'mub6-fourier-sc175-20261204'
experiments=root/'pursuits/mub6/experiments'
sys.path.insert(0,str(experiments))
import check_fourier_group00_quadratic as quad
import check_fourier_group00_tangent as source

sandbox=t/'group00-geometry-qa/MUB6Joint/PilotBox'
module_root=root/'pursuits/mub6/formalization/joint/MUB6Joint/PilotBox'
seed_data=json.loads(quad.RECEIPT.read_bytes())['seeds']
tangent_data=json.loads(source.RECEIPT.read_bytes())['seeds']
atlas=source.read_atlas()
frame=source.MUB6/'SeedAtlasFrozenFrameData.lean'
base=source.MUB6/'SeedAtlasFrozenBasisData.lean'
body=frame.read_text().split('def expanded : Fin 6 → Fin 6 → I → ℤ := ![',1)[1].split('\ndef xnum',1)[0]
frame_int=source.read_numbers(body)
x_den=36*int(re.search(r'^def denominator : ℤ := (\d+)$',base.read_text(),re.M)[1])
assert len(frame_int)==36*21
text=(module_root/'QuadraticFrameData.lean').read_text()
q_scale=2**int(re.search(r'^def scale : ℤ := 2\^(\d+)$',text,re.M)[1])

verified_grid=(sandbox/'QuadraticPhysical2346.lean').read_text()
verified_second=(sandbox/'CenteredSecond2346.lean').read_text()

def read_array(source_text,left,right):
    return source.read_numbers(source_text.split(left,1)[1].split(right,1)[0])

def render_data(values):
    return '\n'.join('  #[' + ', '.join(map(str,row)) + '],' for row in values).removesuffix(',')

for seed in (2346,2569,2598,2634):
    k=str(seed)
    q_values=source.read_numbers(text.split(f'def z{k} : Matrix (Fin 21) (Fin 16) ℤ := Matrix.of ![',1)[1].split('\n/--',1)[0])
    assert len(q_values)==21*16
    z=[q_values[i:i+16] for i in range(0,len(q_values),16)]
    original=seed_data[k]['quadratic_numerators']
    original_den=seed_data[k]['quadratic_denominator']
    assert all(z[i][j]*original_den==original[j][i]*q_scale for i in range(21) for j in range(16))
    g=[sum(x*z[i][j] for i,x in enumerate(frame_int[21*f:21*(f+1)])) for f in range(36) for j in range(16)]
    entry=[g[i:i+16] for i in range(0,len(g),16)]
    grid='\n'.join('  #[\n'+ '\n'.join('    #['+', '.join(map(str,a))+'],' for a in entry[6*i:6*(i+1)]).removesuffix(',')+'\n  ],' for i in range(6)).removesuffix(',')
    if seed==2346:
        assert g==read_array(verified_grid,'private def exactData : Array (Array (Array Int)) := #[','/-- Integer coordinates')
    else:
        left,right=verified_grid.split('private def exactData : Array (Array (Array Int)) := #[\n',1)
        rest='\n/-- Integer coordinates'+right.split('\n/-- Integer coordinates',1)[1]
        candidate=left.replace('2346',k)+'private def exactData : Array (Array (Array Int)) := #[\n'+grid+'\n]\n'+rest.replace('2346',k)
        (sandbox/f'QuadraticPhysical{k}.lean').write_text(candidate)
    ud,adjusted=quad.integer_frame(seed,atlas)
    weights,errors=quad.integer_weight(seed)
    projection=tangent_data[k]['left_inverse_numerators']
    common=quad.WEIGHT_SCALE*quad.PROJECTION_SCALE
    qc=[[[entry[6*i+j][d] for j in range(6)] for i in range(6)] for d in range(16)]
    qMid,qWidth=quad.tensor_derivative(weights,errors,projection,[quad.delta_columns(qc)])
    uMid,uWidth=quad.tensor_derivative(weights,errors,projection,[quad.delta_columns(adjusted)]*2)
    mid,scale=quad.plus(qMid,common*x_den*q_scale,uMid,common*ud**2)
    width,_=quad.plus(qWidth,common*x_den*q_scale,uWidth,common*ud**2)
    # Cancel only a common exact factor, and compare the entire matrix with the previously checked seed.
    from math import gcd
    factor=gcd(scale,*(abs(value) for rows in (mid,width) for col in rows for value in col))
    mid=[[value//factor for value in col] for col in mid]
    width=[[value//factor for value in col] for col in width]
    scale//=factor
    cap=Fraction(seed_data[k]['projected_jet_norm_upper'][1])
    assert quad.magnitude(mid,width,scale)<=cap
    if seed==2346:
        data=json.loads((t/'group00-2346-centred-first-second.json').read_bytes())['second']
        for val,field in ((mid,'midpoint_numerators'),(width,'box_width_numerators')):
            assert all(val[j][i]*data['scale']==data[field][j][i]*scale for j in range(16) for i in range(21))
    else:
        source_text=verified_second.replace('2346',k)
        source_text=re.sub(r'def scale : ℤ := \d+', f'def scale : ℤ := {scale}',source_text,count=1)
        for name,rows in (('midpointData',mid),('widthData',width)):
            pattern=rf'(private def {name} : Array \(Array Int\) := #\[\n).*?(?=\n\n/--)'
            source_text,n=re.subn(pattern,lambda m:m[1]+render_data(zip(*rows))+'\n]',source_text,flags=re.S)
            assert n==1,name
        source_text=source_text.replace('3/65536',str(cap))
        (sandbox/f'CenteredSecond{k}.lean').write_text(source_text)
    print(k,cap,scale,flush=True)
