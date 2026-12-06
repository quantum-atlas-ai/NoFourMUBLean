"""Screen strict whole-ball containment of released same-orientation seed charts.

Only the original seed data is used. Floating arithmetic proposes candidate
bounds; every accepted pair is rechecked with exact rational endpoint maps
and positive LDL pivots. Neither a negative screen nor this rational witness
inventory is a Lean proof or a replacement for boundary transfer consumers.
"""
import argparse
from fractions import Fraction as Q
import hashlib
import json
from pathlib import Path

import numpy as np

from atlas_affine_transfers import PI_RANGE, read_atlas, read_seed, inverse, matmul, ldl
from check_seed_atlas_cap_rows import ATLAS, EXPECTED_SHA256


def proposal(k):
    """Sufficient S-lemma bound for a full unit ball (no cap term)."""
    a, b = k[:, :4], k[:, 4]
    gram = a.T @ a
    cross = a.T @ b
    values, vectors = np.linalg.eigh(gram)
    upper = float(values[-1])
    bb = float(b @ b)
    # At lambda > ||A||^2, this is the Schur-complement bound.
    if upper >= 1 or bb >= 1:
        return None
    weights = (vectors.T @ cross)**2
    lo, hi = upper + 1e-12, 1.0
    if lo >= hi:
        return None
    for _ in range(50):
        mid = (lo+hi)/2
        derivative = 1-float(np.sum(weights/(mid-values)**2))
        if derivative < 0:
            lo = mid
        else:
            hi = mid
    lam = (lo+hi)/2
    bound = lam+bb+float(np.sum(weights/(lam-values)))
    if not bound < 1-1e-10:
        return None
    # Rational proposals; the exact positive LDL test is authoritative.
    den = 2**40
    return Q(round(lam*den), den), Q(round((1+bound)/2*den),den)


def exact_pair(source, target, winding, lam, s):
    cs, ms, rs, os = source
    ct, mt, rt, ot = target
    if os != ot or not (rs > 0 and rt > 0 and lam >= 0 and s < 1):
        return None
    inv = inverse(mt)
    records = []
    for pi in PI_RANGE if any(winding) else [Q(0)]:
        affine = [[rs*x/rt for x in row]+[(cs[i]-ct[i]+2*pi*winding[i])/rt]
                  for i,row in enumerate(ms)]
        k = matmul(inv, affine)
        # Check physical source-column identities, not just the norm inequality.
        assert matmul(mt, k) == affine
        gram = matmul(list(zip(*k)), k)
        p = [[-gram[i][j]+(lam if i==j<4 else s-lam if i==j==4 else 0)
              for j in range(5)] for i in range(5)]
        rows, pivots = ldl(p)
        assert all(v>0 for v in pivots)
        records.append(dict(pi=str(pi), matrix=[[str(v) for v in row] for row in k],
                            ldl_rows=[[str(v) for v in row] for row in rows],
                            pivots=[str(v) for v in pivots]))
    return records


def screen(path, all_pairs=False):
    raw = read_atlas(path)
    seeds = [read_seed(x) for x in raw['seeds']]
    n = len(seeds)
    centers = np.asarray([s[0] for s in seeds], dtype=float)
    frames = np.asarray([s[1] for s in seeds], dtype=float)
    radii = np.asarray([s[2] for s in seeds], dtype=float)
    signs = np.asarray([s[3] for s in seeds])
    inverses = np.linalg.inv(frames)
    trials = set()
    if not all_pairs:
        for i,row in enumerate(raw['seeds']):
            for cap in row['caps']['caps']:
                tr = row['transfers'][cap['group_index']]
                if tr['kind'] == 'T0' and i != tr['target']:
                    trials.add((i,tr['target'],tuple(tr['wind'])))
    else:
        # This is still a numerical screen: the nearest winding may not be
        # exhaustive for arbitrary input charts. Exact acceptance is unaffected.
        for j in range(n):
            diff = centers-centers[j]
            wind = np.rint(-diff/(2*np.pi)).astype(np.int64)
            b = ((diff+2*np.pi*wind) @ inverses[j].T) / radii[j]
            idx = np.flatnonzero((signs == signs[j]) & (np.sum(b*b,axis=1)<1+1e-9))
            for i in idx:
                if i != j:
                    trials.add((int(i),j,tuple(map(int,wind[i]))))
    accepted = []
    float_pass = 0
    for i,j,w in sorted(trials):
        if signs[i] != signs[j]:
            continue
        a = (inverses[j] @ frames[i]) * radii[i]/radii[j]
        b = inverses[j] @ (centers[i]-centers[j]+2*np.pi*np.asarray(w))/radii[j]
        # Necessary center and coordinate-axis tests reduce expensive eigensolves.
        if b@b>=1 or np.max(np.sum((a+b[:,None])**2,axis=0))>=1 or np.max(np.sum((a-b[:,None])**2,axis=0))>=1:
            continue
        props = []
        for pi in PI_RANGE if any(w) else [Q(0)]:
            bb = inverses[j] @ (centers[i]-centers[j]+2*float(pi)*np.asarray(w))/radii[j]
            test = proposal(np.column_stack((a,bb)))
            if test is None:
                break
            props.append(test)
        if not props:
            continue
        # The two pi endpoints use almost identical proposals; exact verification
        # of one common lambda/s is mandatory.
        lam,s = props[0]
        float_pass += 1
        try:
            result = exact_pair(seeds[i],seeds[j],w,lam,s)
        except (ValueError, StopIteration):
            continue
        if result:
            accepted.append(dict(source=i,target=j,winding=list(w),lam=str(lam),s=str(s),endpoints=result))
    return dict(scope='strict full-ball exact rational witnesses after numerical screen; no Lean proof',
                atlas_sha256=EXPECTED_SHA256,search='all center-near pairs' if all_pairs else 'used T0 groups',
                trials=len(trials),float_proposals=float_pass,accepted=len(accepted),
                entries=accepted)


if __name__ == '__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('output',type=Path)
    p.add_argument('--atlas',type=Path,default=ATLAS)
    p.add_argument('--all-pairs',action='store_true')
    args=p.parse_args()
    out=screen(args.atlas,args.all_pairs)
    args.output.write_text(json.dumps(out,indent=2)+'\n')
    print('screened',out['trials'],'proposals',out['float_proposals'],'exact',out['accepted'])
