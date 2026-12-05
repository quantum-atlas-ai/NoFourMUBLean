"""Bound stored-frame projection and center Gram derivative errors with exact dyadics."""
from fractions import Fraction as Q
from pathlib import Path
import hashlib
import json
import re
import sys

from check_atlas_tangent_norms import read_atlas
from check_seed_atlas_cap_rows import decode_dyadic
from export_fourier_chart_rows import render
from export_fourier_seed_enclosures import NOTES,WITNESS_SHA
import gzip

repo=Path(sys.argv[1])
output=Path(sys.argv[2])
original=(NOTES/'fourier-seed-enclosures.json.gz').read_bytes()
assert hashlib.sha256(gzip.decompress(original)).hexdigest()==WITNESS_SHA
groups=json.loads(gzip.decompress(original))[:4]
atlas=read_atlas()
certified_charts=repo/'pursuits/mub6/formalization/joint/MUB6Joint/Mixed/ChartRows/Group00.lean'
assert certified_charts.read_text()==render(0,groups,atlas)
centers=repo/'pursuits/mub6/formalization/joint/MUB6Joint/PilotBox'
seeds=[g['index'] for g in groups]
assert seeds==[2346,2569,2598,2634]
corners=[(1,1),(1,2),(2,1),(2,2)]
eta=Q(1,2**26)


def frac_matrix(xs, n, m):
    assert len(xs)==n*m
    return [[decode_dyadic(xs[i*m+j]) for j in range(m)] for i in range(n)]


def horizontal(x):
    rows=[sum(row) for row in x]
    cols=[sum(x[i][j] for i in range(6)) for j in range(6)]
    grand=sum(rows)
    return [[x[i][j]-rows[i]/6-cols[j]/6+grand/36 for j in range(6)] for i in range(6)]


def dephase(x,i,j):
    return x[i][j]-x[i][0]-x[0][j]+x[0][0]


def center(path):
    data=path.read_text()
    reals,part=data.split('  re := Matrix.of ![',1)[1].split('\n  im := Matrix.of ![',1)
    imags=part.split('\n  yr := Matrix.of ![',1)[0]
    nums=[]
    for section in (reals,imags):
        content=re.findall(r'-?\d+',section)
        assert len(content)==36
        nums.append([Q(int(v),2**44) for v in content])
    return [[tuple(arr[6*i+j] for arr in nums) for j in range(6)] for i in range(6)]


def squared(xs):
    return sum(x*x for x in xs)


def project(original, frame, k):
    x=[[original[6*i+j][k] for j in range(6)] for i in range(6)]
    coeffs=[frame[a][k]-dephase(x,i,j) for a,(i,j) in enumerate(corners)]
    new=horizontal([[x[i][j]+next((c for (r,s),c in zip(corners,coeffs) if (r,s)==(i,j)),Q(0))
                     for j in range(6)] for i in range(6)])
    assert all(sum(row)==0 for row in new)
    assert all(sum(new[i][j] for i in range(6))==0 for j in range(6))
    assert all(dephase(new,i,j)==frame[a][k] for a,(i,j) in enumerate(corners))
    return new,squared(new[i][j]-x[i][j] for i in range(6) for j in range(6))


def jacobian_column(x, H):
    # The initial factor i in the Gram derivative only exchanges real/imaginary parts and signs.
    mid, rad=[], []
    for i in range(6):
        for j in range(i+1,6):
            weights=[x[i][k]-x[j][k] for k in range(6)]
            products=[]
            halfwidth=Q(0)
            for k,w in enumerate(weights):
                a,b=H[i][k]
                c,d=H[j][k]
                products.append((w*(a*c+b*d), w*(b*c-a*d)))
                halfwidth += abs(w)*(eta*(abs(a)+abs(b)+abs(c)+abs(d))+2*eta**2)
            real,imag=map(sum,zip(*products))
            mid.extend((-imag,real))
            rad.extend((halfwidth,halfwidth))
    return mid,rad


def residual(x,H):
    mid,rad=jacobian_column(x,H)
    return squared(abs(a)+b for a,b in zip(mid,rad))


def frozen_columns(path,basis):
    den=int(re.search(r'^def denominator : ℤ := (\d+)$',basis.read_text(),re.M)[1])
    content=path.read_text().split('def expanded : Fin 6 → Fin 6 → I → ℤ := ![',1)[1].split('\ndef xnum',1)[0]
    values=[Q(int(a),36*den) for a in re.findall(r'-?\d+',content)]
    assert len(values)==36*21
    return [[[values[(6*i+j)*21+k] for j in range(6)] for i in range(6)] for k in range(21)]


def left_inverse(matrix):
    transposed = list(zip(*matrix))
    size = len(transposed)
    augmented = [
        [sum(a * b for a, b in zip(row, column)) for column in transposed] + list(row)
        for row in transposed
    ]
    for i, row in enumerate(augmented):
        pivot = row[i]
        assert pivot > 0
        augmented[i] = [value / pivot for value in row]
        for j, other in enumerate(augmented):
            if i != j:
                augmented[j] = [a - other[i] * b for a, b in zip(other, augmented[i])]
    return [row[size:] for row in augmented]


def preconditioner(H,columns):
    matrix, errors=list(zip(*(jacobian_column(x,H) for x in columns)))
    A=list(zip(*matrix))
    E=list(zip(*errors))
    den=2**16
    proposal=left_inverse(A)
    B=[[round(x*den) for x in row] for row in proposal]
    norm_sq=Q(sum(x*x for row in B for x in row),den**2)
    gap_sq=Q(0)
    for i,row in enumerate(B):
        for j in range(21):
            mid=sum(Q(w,den)*A[k][j] for k,w in enumerate(row))
            rad=sum(Q(abs(w),den)*E[k][j] for k,w in enumerate(row))
            gap_sq+=(abs(int(i==j)-mid)+rad)**2
    print('B norm', float(norm_sq)**.5, 'BA error', float(gap_sq)**.5, flush=True)
    return B,den,norm_sq,gap_sq


directory=repo/'QatlibOpenQuestions/OpenQuestions/MUB6'
frame_path=directory/'SeedAtlasFrozenFrameData.lean'
basis_path=directory/'SeedAtlasFrozenBasisData.lean'
norm_path=directory/'SeedAtlasFrozenFrameNorm.lean'
assert 'def frameBound : ℚ := 1+1/10^10' in norm_path.read_text()
columns=frozen_columns(frame_path,basis_path)
inputs={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in (frame_path,basis_path,norm_path)}
results={}
for index in seeds:
    row=atlas[index]
    U=frac_matrix(row['U'],36,4)
    M=frac_matrix(row['Mth'],4,4)
    file=centers/f'Seed{index}.lean'
    H=center(file)
    tangents=[project(U,M,k) for k in range(4)]
    adjust_sq=sum(err for _,err in tangents)
    gram_sq=sum(residual(x,H) for x,_ in tangents)
    assert adjust_sq<=Q(1,2**30)**2
    assert gram_sq<=Q(1,2**20)**2
    B,den,norm_sq,gap_sq=preconditioner(H,columns)
    preconditioned_sq=Q(0)
    for x,_ in tangents:
        mid,rad=jacobian_column(x,H)
        preconditioned_sq += squared(
            abs(sum(Q(w,den)*a for w,a in zip(row,mid)))+
            sum(Q(abs(w),den)*e for w,e in zip(row,rad)) for row in B
        )
    print('B times residual norm',float(preconditioned_sq)**.5,flush=True)
    tangent_bound=Q(8)/(1-Q(1,128))*(1+Q(1,10**10))*Q(1,2**20)+Q(1,2**30)
    print(index,'Gram residual square upper bound',float(gram_sq),'normal inverse residual square upper bound',float(gap_sq),flush=True)
    results[str(index)]={'adjusted_frame_squared_frobenius':str(adjust_sq),
                         'gram_derivative_squared_frobenius_upper':str(gram_sq),
                         'center_box_module_sha256':hashlib.sha256(file.read_bytes()).hexdigest(),
                         'left_proposal_denominator':den,'left_proposal_numerators':B,
                         'left_proposal_squared_frobenius':str(norm_sq),
                         'left_inverse_residual_squared_frobenius_upper':str(gap_sq),
                         'conditional_tangent_error_upper':str(tangent_bound)}
with output.open('x') as f:
    json.dump({'frozen_frame_input_sha256':inputs,'seeds':results},f,indent=2);f.write('\n')
