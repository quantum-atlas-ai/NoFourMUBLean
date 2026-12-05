"""Replay the exact third-order target readout on the original 2346 Cap001 sphere."""

from fractions import Fraction
from hashlib import sha256
from itertools import combinations_with_replacement, product
from pathlib import Path
import json
import re

from continue_proofs_dec03 import t
from stage_group00_core_frobenius_mass import array

SCALE = 2**32
BOUND = 13806
TERMS = list(combinations_with_replacement(range(4), 3))
COLUMNS = {term: [] for term in TERMS}
for i, column in enumerate(product(range(4), repeat=3)):
    COLUMNS[tuple(sorted(column))].append(i)


def coefficients():
    root = t/'group00-geometry-qa/MUB6Joint/PilotBox'
    source = root/'ProjectedCubic2346.lean'
    output = root/'Cap2346Output.lean'
    aa = t/'group00-cap001-2346-exact-output-matrices.json'
    cap = t/'group00-cap001-2346-original-affine-residual-pinned.json'
    proof = json.loads(aa.read_bytes())
    original = json.loads(cap.read_bytes())
    assert (proof['source'], proof['cap'], proof['target']) == (2346, 1, 2711)
    assert (original['source'], original['cap'], original['target']) == (2346, 1, 2711)
    phase_data = output.read_text().split('def normalData : Matrix (Fin 4) (Fin 21) ℤ :=',1)[1].split('/--',1)[0]
    rows = [[int(x) for x in re.findall(r'-?\d+',row)] for row in re.findall(r'!\[(-?\d[^\]\n]+)\]',phase_data)]
    assert rows == proof['normal']

    exact = source.read_text()
    _, mid = array(exact, 'midpoint')
    _, width = array(exact, 'width')
    scales = list(map(int, re.findall(r'^def (?:scale|widthScale) : ℤ := (\d+)$',exact,re.M)))
    assert scales[0] == scales[1]
    den = proof['normal_den']*scales[0]
    bounds = []
    full_mass = 0
    for row in rows:
        centers = [sum(a*mid[i][j] for i,a in enumerate(row)) for j in range(64)]
        radii = [sum(abs(a)*width[i][j] for i,a in enumerate(row)) for j in range(64)]
        full_mass += sum((abs(a)+b)**2 for a,b in zip(centers,radii,strict=True))
        coeff = []
        for triple in TERMS:
            which = COLUMNS[triple]
            c = sum(centers[j] for j in which)
            r = sum(radii[j] for j in which)
            coeff.append(((c-r)*SCALE//den, -(-(c+r)*SCALE//den)))
        bounds.append(coeff)
    assert full_mass > (BOUND*den)**2
    return bounds, original['normal'], Fraction(original['height']), {
        'source_sha256': {p.name:sha256(p.read_bytes()).hexdigest() for p in (source,output,aa,cap)},
        'full_cubic_matrix_frobenius_check_exceeds':BOUND,
        'full_cubic_matrix_frobenius_squared':str(Fraction(full_mass,den*den)),
    }


def multiply(first,second):
    corners = [x*y for x in first for y in second]
    return min(corners),max(corners)


def square(box):
    lo,hi=box
    extremities=(lo*lo,hi*hi)
    return (0 if lo<=0<=hi else min(extremities)),max(extremities)


def replay():
    coeff,normal,height,bindings=coefficients()
    stack=[(((-SCALE,SCALE),)*4,0)]
    tree=bytearray()
    depths=[0,0,0]
    while stack:
        box,depth=stack.pop()
        norm=[square(item) for item in box]
        if sum(lo for lo,_ in norm)>SCALE**2 or sum(hi for _,hi in norm)<SCALE**2:
            reason=0
        elif sum(max(n*lo,n*hi) for n,(lo,hi) in zip(normal,box,strict=True))*height.denominator < height.numerator*SCALE:
            reason=1
        else:
            monomials=[multiply(norm[i],box[k]) if i==j else
                       multiply(box[i],norm[j]) if j==k else
                       multiply(multiply(box[i],box[j]),box[k]) for i,j,k in TERMS]
            values=[]
            for row in coeff:
                ranges=[multiply(c,m) for c,m in zip(row,monomials,strict=True)]
                values.append((sum(lo for lo,_ in ranges),sum(hi for _,hi in ranges)))
            if sum(square(v)[1] for v in values)<=BOUND**2*SCALE**8:
                reason=2
            else:
                if depth>=44:
                    raise RuntimeError(f'Original cubic bound did not close at {box}')
                axis=max(range(4),key=lambda i:box[i][1]-box[i][0])
                lo,hi=box[axis]
                mid=(lo+hi)//2
                before,after=box[:axis],box[axis+1:]
                stack.append((before+((mid,hi),)+after,depth+1))
                stack.append((before+((lo,mid),)+after,depth+1))
                tree.append(3+axis)
                continue
        tree.append(reason)
        depths[reason]=max(depths[reason],depth)
    tag = t/'group00-cap001-2346-original-weighted-cubic'
    tag.with_suffix('.bin').write_bytes(tree)
    result = {
        'source':2346,'cap':1,'target':2711,'norm_limit':BOUND,'direction_scale':SCALE,
        'coefficient_intervals':coeff,'monomials':TERMS,'normal':normal,'height':str(height),
        'tree_nodes':len(tree),'leaf_counts':[tree.count(i) for i in range(3)],
        'leaf_max_depth':depths,'tree_sha256':sha256(tree).hexdigest(), **bindings,
    }
    tag.with_suffix('.json').write_text(json.dumps(result,indent=2)+'\n')
    print('Exact weighted cubic certificate for the published Cap001:',len(tree),'nodes;',
          result['leaf_counts'],'leaves by reason; norm at most',BOUND)


if __name__=='__main__':
    replay()
