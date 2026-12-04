"""Rebuild each of the original Group00 corner-transfer bounds and its rational Gram data."""
import argparse
import gzip
from hashlib import sha256
import json
import os
from fractions import Fraction as Q
from math import ceil, isqrt
from pathlib import Path
import subprocess
import sys

from atlas_affine_transfers import ARCHIVE_SHA, ldl, matmul, read_dyadic

PIN = '827b48379bf52fc0272654afe54f682f7eb77036'
SEEDS = (2346,2569,2598,2634)
def frozen_proof(cap, witness, d, f, remainder):
    from flint import arb
    from wholeball import upper

    predictor = []
    roundup = arb(0)
    for i in range(f.nrows()):
        row = []
        for a in [*(f[i,j] for j in range(4)), d[i,0]]:
            exact = float(a.mid())
            row.append(Q.from_float(exact))
            roundup += abs(a-arb(exact))
        predictor.append(row)
    error = Q.from_float(upper(remainder+roundup))
    unit = 10**10
    b = Q(ceil(error*unit)+1, unit)
    h = read_dyadic(cap['h'])
    v = cap['v']
    assert 0 < b < 1 and all(type(x) is int for x in v)
    scale = 1-b
    maps = [[a/scale for a in row] for row in predictor]
    lam = read_dyadic(witness.get('lambda',witness.get('lambda_'))) / scale**2
    den = 2**64
    unit_normal = Q(den,isqrt(sum(x*x for x in v)*den**2)) / scale**2
    offset = read_dyadic(witness['mu'])*unit_normal
    linear = [(read_dyadic(x) if isinstance(x,str) else Q(x))*unit_normal
              for x in witness.get('multiplier_vec',[0]*4)]
    upper_bound = (1 + read_dyadic(witness['s'])/scale**2)/2
    assert 0 <= upper_bound < 1 and 0 <= offset and sum(x*x for x in linear) <= offset**2
    gram = matmul(list(zip(*maps,strict=True)),maps)
    matrix = [[-p for p in row] for row in gram]
    for i in range(4):
        matrix[i][i] += lam
        for j in range(4):
            matrix[i][j] -= (v[i]*linear[j]+v[j]*linear[i])/2
        matrix[i][4] -= (offset*v[i]-h*linear[i])/2
        matrix[4][i] = matrix[i][4]
    matrix[4][4] += upper_bound-lam+offset*h
    factors,pivots = ldl(matrix)
    assert all(x>0 for x in pivots)
    for i in range(5):
        for j in range(5):
            assert sum(pivots[k]*factors[k][i]*factors[k][j] for k in range(5))==matrix[i][j]
    return {'budget':b,'predictor':predictor,'maps':maps,'sphere_multiplier':lam,
            'cap_multiplier':offset,'cap_linear':linear,'cap_height':h,'normal':v,
            'norm_bound':upper_bound,'factors':factors,'pivots':pivots,
            'uncertainty_upper':error,'rounding_upper':Q.from_float(upper(roundup))}


def target_predictor(model,tr,cap):
    from flint import arb
    import cap_weighted
    import caps
    import patches

    mode = cap.get('mode','polynomial')
    normal,height,center,delta2 = caps.cap_geometry(cap,model['r'])
    if mode=='local_sphere':
        center = normal*model['r']
        delta2 = 2*model['r']**2*(1-height)
    if tr.linear:
        return tr.a0/tr.target_r, tr.B0*(model['r']/tr.target_r),arb(0)
    weighted = cap.get('weighted_target',False)
    bounds = None
    if weighted:
        bounds = getattr(tr, '_zc_weighted_target_bounds', None)
        if bounds is None:
            bounds = cap_weighted.target_bounds(tr)
    if mode=='polynomial':
        hc = patches.tensor_at(tr.AH,center)
        eps = tr.hnorm*delta2/2+(bounds['T0'] if bounds is not None else tr.xnorm*model['tau'])
        return (tr.a0-hc*center/2)/tr.target_r, (tr.B0+hc)*(model['r']/tr.target_r), eps/tr.target_r
    assert mode in ('local','local_sphere') and not model.get('edge_chart',False)
    qc,dc,_ = patches.centre_jet(model,center)
    coords = tr.A*dc
    hessian = bounds['local_hessian'] if bounds is not None else tr.hnorm+tr.xnorm*model['Z2']
    return ((tr.A*qc+tr.offset-coords*center)/tr.target_r, coords*(model['r']/tr.target_r),
            hessian*delta2/(2*tr.target_r))


def rational_grams(kind,model,tr,cap):
    import cap_t3

    if kind=='T1':
        return {'target':frozen_proof(cap,cap,*target_predictor(model,tr,cap))}
    prepared = cap_t3.prepare_cap(model,tr,cap)
    return {key:frozen_proof(cap,cap['t3_'+key],prepared[key+'_d'],prepared[key+'_F'],
                             prepared[key+'_error']) for key in ('parameter','distance')}


def process(raw,i,output):
    from flint import ctx
    import cap_t3
    import caps
    import edgecert
    import patches
    import seedcert

    ctx.prec = 224
    source = raw['seeds'][i]
    ball = seedcert.Ball(source)
    c1 = seedcert.certify_c1(ball)
    if not c1['ok']:
        raise ValueError((i,c1.get('reason')))
    model = patches.normal_form(ball,ctx.prec)
    transfers = {}
    audits = []
    a_count = 0
    for k,cap in enumerate(source['caps']['caps']):
        group = cap['group_index']
        info = source['transfers'][group]
        kind, target = info['kind'],info['target']
        if kind=='T0':
            audits.append({'cap':k,'group':group,'kind':kind,'target':target})
            continue
        if group not in transfers:
            if kind=='T1':
                transfers[group] = patches.Transfer(model,seedcert.Ball(raw['seeds'][target]),info)
            elif kind=='T3':
                transfers[group] = cap_t3.Transfer(model,edgecert.EdgeBall(raw['edge'][target]),info,group)
            else:
                raise ValueError((i,k,kind))
        tr = transfers[group]
        verdict = (caps if kind=='T1' else cap_t3).check_cap(model,tr,cap)
        proof = {'cap':k,'group':group,'kind':kind,'target':target,'verdict':verdict,
                 'source_geometry':{name:info[name] for name in ('g','rows','cols','wind')}}
        if verdict['ok']:
            try:
                grams = rational_grams(kind,model,tr,cap)
            except (AssertionError,ValueError,ZeroDivisionError) as exc:
                proof['rational_gram_diagnostic'] = str(exc) or type(exc).__name__
            else:
                proof['rational_grams'] = grams
                a_count += 1
        audits.append(proof)
        print(i,k,kind,target,verdict['ok'],'rational_grams' in proof,flush=True)
    payload = {'source_commit':PIN,'certificate_sha256':ARCHIVE_SHA,
               'seed':i,'precision_bits':ctx.prec,
               'conditional_on_original_matching_geometry':True,
               'c1':{name:c1[name] for name in ('ok','method','n_cert','boxes') if name in c1},
               'original_caps':len(audits),'rational_gram_caps':a_count,'records':audits}
    path = output/f'Seed{i}.json'
    pending = path.with_suffix('.writing')
    pending.write_text(json.dumps(payload,default=str, indent=2)+'\n')
    pending.replace(path)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('upstream', type=Path, help='complete checkout of the pinned NoFourMUBs release')
    parser.add_argument('--output-dir', type=Path, required=True, help='directory for the per-seed results')
    parser.add_argument('--seed', type=int, choices=SEEDS, action='append', help='restrict replay to listed seeds')
    args = parser.parse_args()

    upstream = args.upstream.resolve()
    git = ['git', '-C', str(upstream)]
    if subprocess.check_output([*git, 'rev-parse', 'HEAD'], text=True).strip() != PIN:
        raise ValueError('Unexpected NoFourMUBs commit')
    subprocess.run([*git, 'diff', '--quiet', 'HEAD', '--', 'proof', 'requirements.txt'], check=True)
    source = upstream / 'proof/seed_atlas/results/seed_atlas_certificate.json.gz'
    if sha256(source.read_bytes()).hexdigest() != ARCHIVE_SHA:
        raise ValueError('Unexpected seed-atlas data digest')
    with gzip.open(source) as stream:
        raw = json.load(stream)

    for name in ('OPENBLAS_NUM_THREADS', 'OMP_NUM_THREADS', 'MKL_NUM_THREADS'):
        os.environ[name] = '1'
    sys.path[:0] = [str(upstream / 'proof/seed_atlas/cert'), str(upstream / 'proof/atlas')]
    from flint import ctx

    ctx.prec = 224
    args.output_dir.mkdir(exist_ok=True, parents=True)
    for seed in (args.seed or SEEDS):
        process(raw, seed, args.output_dir)


if __name__=='__main__':
    main()
