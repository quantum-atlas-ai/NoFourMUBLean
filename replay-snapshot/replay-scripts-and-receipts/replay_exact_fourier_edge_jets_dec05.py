"""Recover the exact linear and quadratic jets of the original F6-012 phase predictor."""
import gzip
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import subprocess
import sys

import numpy as np
from flint import arb, ctx, fmpq, fmpq_mat

from stage_original_fourier_edge_data_dec05 import original, pinned, source, t


def digest(payload):
    return sha256(payload).hexdigest()


def table(a):
    return [[str(a[i,j]) for j in range(a.ncols())] for i in range(a.nrows())]


def mat(n, m, entry):
    return fmpq_mat([[entry(i,j) for j in range(m)] for i in range(n)])


def diag(values):
    return mat(len(values), len(values), lambda i,j: values[i] if i==j else 0)


def eye(n):
    return diag([1]*n)


def rational_float(value):
    p,q = float(value).as_integer_ratio()
    return fmpq(p,q)


def check_operator(a, bound, square_scale=1):
    n = min(a.ncols(),a.nrows())
    gram = a.transpose()*a if a.ncols()==n else a*a.transpose()
    gap = eye(n)*(bound*bound) - gram*square_scale
    return all(mat(k,k,lambda i,j:gap[i,j]).det()>0 for k in range(1,n+1))


def contained(name, intervals, exact, factor=lambda i,j: 1):
    for i,j in product(range(exact.nrows()),range(exact.ncols())):
        entry = arb(exact[i,j])*factor(i,j)
        assert intervals[i,j].contains(entry), (name,i,j,intervals[i,j],entry)


def main():
    upstream = 'proof/seed_atlas/cert/'
    fixed_sources = {}
    for file in ('wholeball.py','edge_wholeball.py','patches.py'):
        path = upstream+file
        baseline = subprocess.check_output(['git','-C',pinned,'show',original+':'+path])
        assert (pinned/path).read_bytes()==baseline
        fixed_sources[path]=digest(baseline)
    fixed_data = subprocess.check_output(['git','-C',pinned,'show',original+':proof/seed_atlas/results/seed_atlas_certificate.json.gz'])
    assert source.read_bytes()==fixed_data
    edge, = json.loads(gzip.decompress(fixed_data))['edge']
    sys.path.insert(0,str(pinned/upstream))
    import edge_wholeball as release
    import wholeball as whole

    ctx.prec = 224
    assert all(float.fromhex(v)==0 for v in edge['q0'])
    M = np.array([float.fromhex(v) for v in edge['Mth']]).reshape(4,4)
    m = mat(4,4,lambda i,j:rational_float(M[i,j]))
    r = rational_float(float.fromhex(edge['r']))
    x_radius = rational_float(float.fromhex(edge['x_radius']))
    fixed = [(1,1),(1,2),(2,1)]
    free = [(i,j) for i,j in product(range(1,6),repeat=2) if (i,j) not in fixed]
    _, modes = whole.signature_terms()
    assert len(modes)==24
    Q0 = [i*j%6 for i,j in product(range(6),repeat=2)]
    cosine = (2,1,-1,-2,-1,1)
    sine = (0,1,1,0,-1,-1)

    def horizontal(indices):
        def at(k,j):
            i,l = divmod(k,6)
            a,b = indices[j]
            return fmpq(36*(i==a and l==b)-6*(i==a)-6*(l==b)+1,36)
        return mat(36,len(indices),at)

    V,X0 = horizontal(fixed),horizontal(free)
    _, proposed_r = np.linalg.qr(whole.mid_np(whole.horizontal_basis(free)))
    proposal = np.linalg.inv(proposed_r)
    T = mat(22,22,lambda i,j:rational_float(proposal[i,j]))
    assert T.det()!=0
    X = X0*T
    frequencies, weights, channel = [], [], []
    for p,(a,b) in enumerate(whole.PAIRS):
        for j in range(6):
            n = [0]*36
            n[6*a+j],n[6*b+j]=1,-1
            frequencies.append(n)
            channel.append((p,15+p))
            weights.append((1,1))
    for sign,mode in modes:
        n = [0]*36
        for a,b in product(range(3),repeat=2):
            n[6*a+3+b]=mode[3*a+b]
        frequencies.append(n)
        channel.append((None,30))
        weights.append((0,sign))
    N = fmpq_mat(frequencies)
    n = N.nrows()
    angle = [sum(a*b for a,b in zip(row,Q0,strict=True))%6 for row in frequencies]
    # Factor √3 from the first 15 Jacobian rows and from the last 16
    # rows of the table of real-amplitude second derivative coefficients.
    Jcoeff = mat(31,n,lambda i,j:
        -fmpq(sine[angle[j]],2)*weights[j][0] if i==channel[j][0] else
         fmpq(cosine[angle[j]],2)*weights[j][1] if i==channel[j][1] else 0)
    Rcoeff = mat(31,n,lambda i,j:
        fmpq(cosine[angle[j]],2)*weights[j][0] if i==channel[j][0] else
        fmpq(sine[angle[j]],2)*weights[j][1] if i==channel[j][1] else 0)
    J = Jcoeff*N
    AX = J*X
    G = AX.transpose()*diag([3]*15+[1]*16)*AX
    assert G.det()!=0
    Y = G.solve(AX.transpose())
    assert Y*diag([3]*15+[1]*16)*AX==eye(22)
    RHS = mat(31,4,lambda i,j:-m[3,j]/2 if i==30 else 0)
    base = V*mat(3,4,lambda i,j:m[i,j])
    U = base + X*Y*(RHS-diag([3]*15+[1]*16)*J*base)
    assert J*U==RHS

    angles = N*U
    squares = mat(n,16,lambda k,j:angles[k,j//4]*angles[k,j%4])
    H2 = X*Y*Rcoeff*squares
    assert diag([3]*15+[1]*16)*J*H2==Rcoeff*squares
    for i,j in product(range(H2.nrows()),range(H2.ncols())):
        assert H2[i,j]==H2[i,(j%4)*4+j//4]
    readout = mat(3,36,lambda k,j:
        int(j==6*fixed[k][0]+fixed[k][1])-int(j==6*fixed[k][0])
        -int(j==fixed[k][1])+int(j==0))
    assert readout*X==fmpq_mat(3,22)
    assert readout*U==mat(3,4,lambda i,j:m[i,j])
    assert readout*H2==fmpq_mat(3,16)

    beta,u,x = fmpq(6,5),fmpq(1001,1000),fmpq(1001,1000)
    for matrix,bound,scale in ((H2,beta,3),(U,u,1),(X,x,1)):
        assert check_operator(matrix,bound,scale), (bound,scale)
    correction = fmpq(1,50)
    image = u*r + beta*r*r/2 + x*correction
    assert image<x_radius

    bounds, intervals = release.certify(M,float(r))
    assert bounds['ok']
    assert arb(bounds['tau'])<arb(correction)
    with ctx.workprec(352):
        s3=arb(3).sqrt()
        contained('original normal basis',intervals['X'],X)
        contained('original left inverse',intervals['Y'],Y,lambda i,j:s3 if j<15 else 1)
        contained('original linear jet',intervals['U'],U)
        contained('original quadratic jet',intervals['H2'],H2,lambda i,j:s3)

    result = {
        'published_commit':original,'atlas_sha256':digest(fixed_data),'release_sources':fixed_sources,
        'radius':str(r),'x_radius':str(x_radius),'operators':{'linear':str(u),'quadratic':str(beta),'normal':str(x)},
        'physical_radius_from_normal_correction':{'normal_radius':str(correction),'image_radius':str(image)},
        'arithmetically_checked':{'normal_left_inverse':True,'all_31_linear_equations':True,
                                  'all_31_quadratic_equations':True,'first_three_cross_ratio_readouts':True},
        'original_interval_reference':{'tau_upper':bounds['tau'],'contraction_upper':bounds['q']},
        'normal_QR_binary_change':table(T),'normal_X':table(X),'left_Y_sqrt3_in_first_15_columns':table(Y),
        'parameter_U':table(U),'quadratic_H2_scaled_by_sqrt3':table(H2),
    }
    output=t/'fourier-edge-exact-augmented-jets-dec05.json'
    output.write_text(json.dumps(result,indent=2)+'\n')
    print('All 31 exact linear and quadratic equations checked.',bounds['tau'],bounds['q'],output,flush=True)


if __name__=='__main__':
    main()
