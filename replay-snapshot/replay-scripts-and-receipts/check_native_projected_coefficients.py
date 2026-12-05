"""Check native phase-grid coefficient conventions against the established rational tensor boxes."""
from fractions import Fraction
from hashlib import sha256
from itertools import combinations, product
from math import lcm
from pathlib import Path
import json
import re
import sys

from continue_proofs_dec03 import t

root=t.parent/'mub6-fourier-sc175-20261204'
sys.path.insert(0,str(root/'pursuits/mub6/experiments'))
import check_fourier_group00_tangent as source
import check_fourier_group00_quadratic as quad

old=json.loads(quad.RECEIPT.read_bytes())['seeds']
row_data=json.loads(source.RECEIPT.read_bytes())['seeds']
atlas=source.read_atlas()
box=root/'pursuits/mub6/formalization/joint/MUB6Joint/PilotBox'
frame_path=source.MUB6/'SeedAtlasFrozenFrameData.lean'
basis_path=source.MUB6/'SeedAtlasFrozenBasisData.lean'
frame_text=frame_path.read_text()
x_den=36*int(re.search(r'^def denominator : ℤ := (\d+)$',basis_path.read_text(),re.M)[1])
values=source.read_numbers(frame_text.split('def expanded : Fin 6 → Fin 6 → I → ℤ := ![',1)[1].split('\ndef xnum',1)[0])
assert len(values)==36*21
basis=[[[values[21*(6*i+j)+k] for j in range(6)] for i in range(6)] for k in range(21)]
quadratic_text=(box/'QuadraticFrameData.lean').read_text()
q_dyad=2**int(re.search(r'^def scale : ℤ := 2\^(\d+)$',quadratic_text,re.M)[1])
published=(source.MUB6/'FourierSeedEnclosures/Group00.lean').read_text()
labels=['cubic_residual','quartic_residual','mixed_derivative','normal_derivative','quadratic_derivative']
common_projection=quad.WEIGHT_SCALE*quad.PROJECTION_SCALE


def rescale(rows,multiplier):
    return [[[k*multiplier for k in row] for row in col] for col in rows]


def combine(terms):
    common=lcm(*(entry[2] for entry in terms))
    merged=[]
    for component in (0,1):
        rows=[entry[component] for entry in terms]
        combined=[]
        for by_term in zip(*rows,strict=True):
            combined.append([sum(v*(common//entry[2]) for v,entry in zip(column,terms,strict=True))
                             for column in zip(*by_term,strict=True)])
        merged.append(combined)
    return merged[0],merged[1],common


def transfer(term,reindex):
    mid,rad,scale=term
    return [mid[k] for k in reindex],[rad[k] for k in reindex],scale


def seed_coefficients(seed):
    key=str(seed)
    _, columns=quad.integer_frame(seed,atlas)
    compact_du,_=quad.integer_frame(seed,atlas)
    block=published.split(f'def seed{seed} : Witness where\n',1)[1].split('\n  radius :=',1)[0]
    source_den=source.read_numbers(block.split('  frame := ⟨',1)[1])[0]
    native_du=36*2**80*source_den
    assert native_du%compact_du==0
    u=quad.delta_columns(rescale(columns,native_du//compact_du))
    z_flat=source.read_numbers(quadratic_text.split(f'def z{seed} : Matrix (Fin 21) (Fin 16) ℤ := Matrix.of ![',1)[1].split('\n/--',1)[0])
    assert len(z_flat)==21*16 and q_dyad==2**40
    native_q=quad.delta_columns(quad.apply_normal(basis,[z_flat[j::16] for j in range(16)]))
    native_dq=x_den*q_dyad
    normal=quad.delta_columns(basis)
    m,e=quad.integer_weight(seed)
    inv=row_data[key]['left_inverse_numerators']

    def tensor(components,den):
        mid,rad=quad.tensor_derivative(m,e,inv,components)
        return mid,rad,common_projection*den

    mixed=tensor([u,native_q],native_du*native_dq)
    cubic=tensor([u,u,u],native_du**3)
    trip=list(product(range(4),repeat=3))
    trip_index={indices:i for i,indices in enumerate(trip)}
    cubic_combined=combine([mixed,transfer(mixed,[trip_index[j,i,k] for i,j,k in trip]),
                            transfer(mixed,[trip_index[k,i,j] for i,j,k in trip]),cubic])
    q2=tensor([native_q,native_q],native_dq**2)
    u2q=tensor([u,u,native_q],native_du**2*native_dq)
    pure=tensor([u,u,u,u],native_du**4)
    cubes=list(product(range(4),repeat=4))
    cube_index={indices:i for i,indices in enumerate(cubes)}
    quadratic_pairings=[q2,transfer(q2,[cube_index[a,c,b,d] for a,b,c,d in cubes]),
                           transfer(q2,[cube_index[a,d,b,c] for a,b,c,d in cubes])]
    mixed_pairings=[]
    for i,j in combinations(range(4),2):
        k,l=tuple(k for k in range(4) if k not in (i,j))
        mixed_pairings.append(transfer(u2q,[cube_index[v[k],v[l],v[i],v[j]] for v in cubes]))
    quartic_combined=combine([*quadratic_pairings,*mixed_pairings,pure])
    j1=tensor([u,normal],native_du*x_den)
    n2=tensor([normal,normal],x_den**2)
    j2=combine([tensor([native_q,normal],native_dq*x_den),tensor([u,u,normal],native_du**2*x_den)])
    return dict(zip(labels,[cubic_combined,quartic_combined,j1,n2,j2],strict=True))


def equivalent(actual,expected):
    am,ar,ad=actual
    sm,sr,sd=expected
    return all(a*sd==x*ad for u,v in ((am,sm),(ar,sr))
               for t1,t2 in zip(u,v,strict=True) for a,x in zip(t1,t2,strict=True))

for s in (2346,2569,2598,2634):
    actual=seed_coefficients(s)
    checked={}
    original=quad.interval_operator
    def capture(mid,rad,den,known):
        name=labels[len(checked)]
        assert equivalent(actual[name],(mid,rad,den)),(s,name)
        checked[name]=sha256(json.dumps([mid,rad,den],separators=(',',':')).encode()).hexdigest()
        return original(mid,rad,den,known)
    try:
        quad.interval_operator=capture
        scale,rest=quad.scaled_columns(source.read_normal_columns(frame_path,basis_path))
        expected=quad.calc_one(s,row_data[str(s)],atlas,quad.delta_columns(rest),scale,old[str(s)])
        assert expected==old[str(s)] and set(checked)==set(labels)
    finally:
        quad.interval_operator=original
    cone={"source_boxes_sha256":source.sha(quad.RECEIPT),"tangent_source_sha256":source.sha(source.RECEIPT),
          "frozen_basis_sha256":source.sha(frame_path),"equivalent_native_coefficient_boxes":checked}
    (t/f'group00-native-higher-jet-boxes-{s}.json').write_text(json.dumps(cone,indent=2)+'\n')
    print(f'seed {s}: native denominator and all five signed tensor boxes agree exactly',flush=True)
