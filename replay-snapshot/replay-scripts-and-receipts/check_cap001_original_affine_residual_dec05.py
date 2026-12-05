"""Certify the residual between the physical quadratic and original affine Cap001 predictors."""
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product
import json
from pathlib import Path

from check_cap001_quadratic_boxes import SCALE, data, interval, mul, square

root = Path(__file__).resolve().parent
replay = root/'group00-original-corner-bounds/Seed2346.json'
weight = root/'group00-cap001-2346-weighted-frobenius-budgets.json'
upper = Q(3,50)


def subtract(left,right):
    return left[0]-right[1],left[1]-right[0]


def coefficients():
    plan = json.loads(replay.read_bytes())
    record, = (row for row in plan['records'] if row['cap']==1)
    assert (record['kind'],record['target'])==('T1',2711)
    gram=record['rational_grams']['target']
    offset, coeff, normal, height=data()
    assert normal==gram['normal'] and height==Q(gram['cap_height'])
    affine=[[Q(v) for v in row] for row in gram['predictor']]
    residual_offset=[subtract(x,interval(row[4])) for x,row in zip(offset,affine,strict=True)]
    residual_coeff=[
        [subtract(x,interval(a)) for x,a in zip(row[:4],ref[:4],strict=True)]+row[4:]
        for row,ref in zip(coeff,affine,strict=True)
    ]
    return residual_offset,residual_coeff,normal,height,gram


def residual_pass(box,squares,offset,coeff):
    monomials=box+[squares[i] if i==j else mul(box[i],box[j])
                    for i in range(4) for j in range(i,4)]
    total=0
    for src,terms in zip(offset,coeff,strict=True):
        lo,hi=src
        for term,value in zip(terms,monomials,strict=True):
            a,b=mul(term,value)
            lo+=a
            hi+=b
        total+=square((lo,hi))[1]
        if total*upper.denominator**2>upper.numerator**2*SCALE:
            return False
    return True


def main():
    offset,coeff,normal,height,gram=coefficients()
    weights=json.loads(weight.read_bytes())
    assert (weights['source'],weights['cap'],weights['target'])==(2346,1,2711)
    margin=Q(gram['budget'])-(upper+Q(weights['normal_correction'])+Q(weights['center_bound']))
    assert margin>0
    stack=[([(-SCALE,SCALE)]*4,0)]
    depths=[0,0,0]
    tree=bytearray()
    while stack:
        box,depth=stack.pop()
        squares=[square(x) for x in box]
        if sum(x[0] for x in squares)>SCALE or sum(x[1] for x in squares)<SCALE:
            reason=0
        elif sum(max(v*a,v*b) for v,(a,b) in zip(normal,box,strict=True))*height.denominator<height.numerator*SCALE:
            reason=1
        elif residual_pass(box,squares,offset,coeff):
            reason=2
        else:
            if depth>=40:
                raise RuntimeError(f'unclosed cap residual box {box}')
            i=max(range(4),key=lambda j:box[j][1]-box[j][0])
            a,b=box[i]
            mid=(a+b)//2
            lo,hi=box.copy(),box.copy()
            lo[i],hi[i]=(a,mid),(mid,b)
            stack.extend([(hi,depth+1),(lo,depth+1)])
            tree.append(3+i)
            continue
        tree.append(reason)
        depths[reason]=max(depths[reason],depth)

    receipt={'source':2346,'cap':1,'target':2711,'scale':SCALE,'norm_limit':str(upper),
        'norm_limit_squared':str(upper**2),'original_gram_budget':gram['budget'],
        'remaining_after_all_errors':str(margin),'origin':offset,'coefficients':coeff,'normal':normal,
        'height':str(height),'reason_counts':[tree.count(i) for i in range(3)],
        'max_depths':depths,'length':len(tree),'tree_sha256':sha256(tree).hexdigest(),
        'original_corner_replay_sha256':sha256(replay.read_bytes()).hexdigest(),
        'weighted_bounds_sha256':sha256(weight.read_bytes()).hexdigest()}
    (root/'group00-cap001-2346-original-affine-residual-tree.bin').write_bytes(tree)
    (root/'group00-cap001-2346-original-affine-residual-boxes.json').write_text(json.dumps(receipt,indent=2)+'\n')
    print(len(tree),receipt['reason_counts'],str(margin),float(margin),flush=True)


if __name__=='__main__':
    main()
