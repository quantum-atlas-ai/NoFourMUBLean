"""Generate an exact *candidate* C1 direct-Jacobian packet from the pinned source.

Floating point SVDs and Cholesky are only proposal generators. Every reported
matrix bound is checked with integer/rational arithmetic. The packet does not
prove a physical center box, tangent/Hessian identity, or whole-ball C1. Those
need the independent Lean consumers. A candidate may fail the scalar tests.
"""
from __future__ import annotations

import argparse
from fractions import Fraction as F
import gzip
import hashlib
import itertools
import json
import math
from pathlib import Path

from check_seed_atlas_cap_rows import ATLAS, EXPECTED_SHA256
from export_atlas_frozen_basis import SOURCE_SHA
from check_first_tangent_error import frame_entry, flatten_binary, mm

Q = 2**20
FRAME_BOUND = 1 + F(1, 10**10)
CENTER_RADIUS = F(1, 2**18)
ROW_PAIRS = list(itertools.combinations(range(6), 2))


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def rounded_up(value, scale):
    """Round a rational upward on the specified rational grid."""
    q = F(value) * scale
    return F(-(-q.numerator // q.denominator), scale)


def sqrt_upper(square, scale):
    if square < 0:
        raise ValueError("negative square")
    n = rounded_up(square * scale**2, 1).numerator
    k = math.isqrt(n)
    return F(k + (k*k < n), scale)


def ldl(matrix):
    """Exact LDLᵀ, including a full independent equality check."""
    n = len(matrix)
    L = [[F(i == j) for j in range(n)] for i in range(n)]
    pivots = []
    for j in range(n):
        p = matrix[j][j] - sum(L[j][k]**2 * pivots[k] for k in range(j))
        if p <= 0:
            raise ValueError(f"nonpositive LDL pivot {j}")
        pivots.append(p)
        for i in range(j+1, n):
            L[i][j] = (matrix[i][j] -
                       sum(L[i][k]*L[j][k]*pivots[k] for k in range(j))) / p
    if any(matrix[i][j] != sum(L[i][k]*pivots[k]*L[j][k] for k in range(n))
           for i in range(n) for j in range(n)):
        raise ValueError("LDL identity failed")
    return {"lower": L, "pivots": pivots}


def gram(matrix):
    return mm(list(zip(*matrix, strict=True)), matrix)


def farray(matrix):
    import numpy as np
    return np.array([[float(v) for v in row] for row in matrix])


def upper_spectral(matrix, scale):
    import numpy as np
    proposal = float(np.linalg.svd(farray(matrix), compute_uv=False)[0])
    candidate = F(math.floor(proposal * scale) + 1, scale)
    g = gram(matrix)
    n = len(g)
    # Exact verification is authoritative. Round further if the float proposed
    # a bound too close to the boundary.
    for _ in range(8):
        try:
            witness = ldl([[(candidate**2 if i == j else 0)-g[i][j]
                            for j in range(n)] for i in range(n)])
            return candidate, witness
        except ValueError:
            candidate += F(1, scale)
    raise ValueError("unable to certify proposed spectral upper bound")


def exact_int(x, scale):
    v = x * scale
    if v.denominator != 1:
        raise ValueError("inexact common denominator")
    return v.numerator


def integer_matrix(matrix, scale):
    return [[exact_int(v, scale) for v in row] for row in matrix]


def source_frames(row, basis, tangent):
    cells = list(itertools.product(range(6), repeat=2))
    free = list(map(tuple, basis["free_indices"]))
    if free != [(i, j) for i in range(1, 6) for j in range(1, 6)
                if (i, j) not in list(itertools.product((1, 2), repeat=2))]:
        raise ValueError("frozen coordinate ordering changed")
    transform = [[F.from_float(float.fromhex(v)) for v in r] for r in basis["T_hex"]]
    X = mm([[frame_entry(a, p) for a in free] for p in cells], transform)
    V = [[frame_entry(a, p) for a in itertools.product((1, 2), repeat=2)]
         for p in cells]
    M = flatten_binary(row, "Mth", 4)
    Z = [[F(v, tangent["denominator"]) for v in r] for r in tangent["normal_tangent"]]
    H = [[F(v, tangent["denominator"]) for v in r] for r in tangent["normal_hessian"]]
    U0 = [[a+b for a, b in zip(r, s, strict=True)]
          for r, s in zip(mm(V, M), mm(X, Z), strict=True)]
    return X, U0, mm(X, H), H


def weight_tables(completion):
    H = [[tuple(F(z, completion["scale"]) for z in cell) for cell in row]
         for row in completion["completion"]]
    weight, second, radius = [], [], []
    for i in range(30):
        a, b = ROW_PAIRS[i % 15]
        wrow, srow, rrow = [], [], []
        for k in range(6):
            x, y = H[a][k]
            z, t = H[b][k]
            re, im = x*z+y*t, y*z-x*t
            rad = (abs(x)+abs(y)+abs(z)+abs(t))*CENTER_RADIUS+2*CENTER_RADIUS**2
            wrow.append(exact_int(-im if i < 15 else re, 2**62))
            srow.append(exact_int(-re if i < 15 else -im, 2**62))
            rrow.append(exact_int(rad, 2**49))
        weight.append(wrow)
        second.append(srow)
        radius.append(rrow)
    return weight, second, radius


def source_residuals(X, U, H, weight, second, radius, ref, stored):
    tg, hg, jg = F(0), F(0), F(0)
    entry_max = F(0)
    for i in range(30):
        a, b = ROW_PAIRS[i % 15]
        du = [[U[a*6+k][j]-U[b*6+k][j] for j in range(4)] for k in range(6)]
        dh = [[H[a*6+k][j]-H[b*6+k][j] for j in range(16)] for k in range(6)]
        dx = [[X[a*6+k][j]-X[b*6+k][j] for j in range(21)] for k in range(6)]
        w = [F(v, 2**62) for v in weight[i]]
        s = [F(v, 2**62) for v in second[i]]
        rad = [F(v, 2**49) for v in radius[i]]
        for j in range(21):
            mid = sum(w[k]*dx[k][j] for k in range(6))
            err = sum(rad[k]*abs(dx[k][j]) for k in range(6))
            r = abs(mid-ref[i][j])+err
            entry_max = max(entry_max, r)
            jg += r*r
        for j in range(4):
            r = abs(sum(w[k]*du[k][j] for k in range(6))) + sum(
                rad[k]*abs(du[k][j]) for k in range(6))
            tg += r*r
        for a0, b0 in itertools.product(range(4), repeat=2):
            j = 4*a0+b0
            mid = sum(s[k]*du[k][a0]*du[k][b0]+w[k]*dh[k][j] for k in range(6))
            err = sum(rad[k]*(abs(du[k][a0]*du[k][b0])+abs(dh[k][j])) for k in range(6))
            hg += (abs(mid)+err)**2
    stored_gap = sum((U[i][j]-stored[i][j])**2 for i in range(36) for j in range(4))
    return {"jacobian_entry_upper": entry_max, "jacobian_frob_square": jg,
            "tangent_residual_square": tg, "hessian_residual_square": hg,
            "stored_tangent_gap_square": stored_gap}


def cubic_packet(U, H, D, weight, second, radius):
    """Round the raw ordered 30×64 cubic tensor and verify its Gram defect."""
    import numpy as np
    scale = 2**62*D**3
    rounded, errors = [], []
    for i in range(30):
        a, b = ROW_PAIRS[i % 15]
        u = [[U[a*6+k][j]-U[b*6+k][j] for j in range(4)] for k in range(6)]
        h = [[H[a*6+k][j]-H[b*6+k][j] for j in range(16)] for k in range(6)]
        rr, ee = [], []
        for a0, b0, c0 in itertools.product(range(4), repeat=3):
            m = [D*(h[k][4*a0+b0]*u[k][c0]+h[k][4*b0+c0]*u[k][a0]+
                    h[k][4*a0+c0]*u[k][b0]) for k in range(6)]
            t = [-u[k][a0]*u[k][b0]*u[k][c0] for k in range(6)]
            mid = sum(second[i][k]*m[k]+weight[i][k]*t[k] for k in range(6))
            rad = 2**13*sum(radius[i][k]*(abs(m[k])+abs(t[k])) for k in range(6))
            v = round(F(Q*mid, scale))
            error = abs(Q*mid-v*scale)+Q*rad
            rr.append(v)
            ee.append(error)
        rounded.append(rr)
        errors.append(ee)
    max_entry = F(max(max(r) for r in errors), Q*scale)
    # Uniform per-entry certificate is deliberately simpler than the exact
    # Frobenius certificate. Both can be used by the Lean consumer.
    entry = max(F(1, 40000), rounded_up(max_entry, 10**6))
    frob = sqrt_upper(30*64*entry**2, 10**6)
    C = np.array(rounded, dtype=float)/Q
    op = float(np.linalg.svd(C, compute_uv=False)[0])
    s = F(math.floor(100*op)+2, 100)
    c = s+F(1,100)
    factor = np.rint(Q*np.linalg.cholesky(float(s*s)*np.eye(30)-C@C.T)).astype("int64").tolist()
    # No floating point result is trusted: exact integer defect identity.
    gram_defect = [[F(sum(rounded[i][k]*rounded[j][k] for k in range(64))+
                          sum(factor[i][k]*factor[j][k] for k in range(30)), Q**2) -
                      (s*s if i == j else 0) for j in range(30)] for i in range(30)]
    max_defect = max(abs(v) for row in gram_defect for v in row)
    defect = max(F(1,100000), rounded_up(max_defect, 10**6))
    if s*s+30*defect > c*c:
        raise ValueError("rounded cubic Gram defect exceeds proposed spectral margin")
    return {"scale": Q, "denominator": scale,
            "rounded": rounded, "factor": factor,
            "max_entry_error": max_entry, "entry_bound": entry, "frob_bound": frob,
            "exact_frob_square": F(sum(e*e for r in errors for e in r), (Q*scale)**2),
            "spectral_center": s, "spectral_bound": c, "max_gram_defect": max_defect,
            "gram_defect_bound": defect}


def solve_direct(r, budget, gapP, gapU, W, U, beta, t3, t4, l5):
    """Choose a grid tau with strict original radius and phase budget unchanged."""
    x = FRAME_BOUND
    cap = (budget-beta*r*r/2-gapP-r*gapU)/x
    residual = t3*r**3/6+t4*r**4/24+l5*r**5/120
    result = {"r":r, "budget":budget, "gapP":gapP, "gapU":gapU, "u":U, "x":x,
              "beta":beta, "t3":t3, "t4":t4, "l5":l5,
              "residual":residual,"tau_cap":cap}
    if cap <= 0:
        return {**result, "passes":False, "reason":"no positive phase slack"}
    best = None
    for k in range(1, 129):
        tau = rounded_up(cap*k/129, 10**6)
        if not 0 < tau < cap:
            continue
        rate = W*F(7,2)*x*(U*r+beta*r*r/2+x*tau)
        self_margin = tau-residual-rate*tau
        phase_margin = budget-(beta*r*r/2+x*tau+gapP+r*gapU)
        item = (min(self_margin, phase_margin), tau, rate, self_margin, phase_margin)
        if best is None or item > best:
            best = item
    if best is None:
        return {**result, "passes":False, "reason":"no positive grid tau"}
    _, tau, rate, self_margin, phase_margin = best
    return {**result, "tau":tau,"rate":rate,"self_margin":self_margin,
            "phase_margin":phase_margin, "passes":0<=rate<1 and self_margin>0 and phase_margin>0}


def packet(bpath, basis_path, atlas_path=ATLAS, gapP=F(1,7500), box_scale=512, inverse_grid=10):
    import numpy as np
    if sha(basis_path) != SOURCE_SHA or sha(atlas_path) != EXPECTED_SHA256:
        raise ValueError("unexpected pinned basis/atlas")
    bundle = json.loads(gzip.decompress(bpath.read_bytes()))
    if bundle["atlas_sha256"] != EXPECTED_SHA256 or not 0<=bundle["seed"]<2775:
        raise ValueError("unexpected bundle atlas/index")
    i=bundle["seed"]
    atlas=json.loads(gzip.decompress(atlas_path.read_bytes()))
    row=atlas["seeds"][i]
    if bundle["center"]["seed_index"] != i or bundle["center"]["source_atlas_sha256"] != EXPECTED_SHA256:
        raise ValueError("bundle center mismatch")
    basis=json.loads(basis_path.read_bytes())
    X, U, H, hnormal=source_frames(row,basis,bundle["tangent"])
    weight, second, radius=weight_tables(bundle["completion"])
    ref=[[F(v,4096) for v in r] for r in bundle["gram"]["reference_scaled_4096"]]
    residual=source_residuals(X,U,H,weight,second,radius,ref,flatten_binary(row,"U",4))
    if box_scale <= 0 or inverse_grid <= 0:
        raise ValueError("invalid rational grid")
    delta=max(F(1,box_scale),rounded_up(residual["jacobian_entry_upper"],box_scale))
    sigma=float(np.linalg.svd(farray(ref),compute_uv=False)[-1])
    mu=F(math.floor(100*(sigma-0.005)),100)
    g=gram(ref)
    if mu<=26*delta:
        raise ValueError("reference matrix has no useful robust lower bound")
    lower=ldl([[g[a][b]-(mu*mu if a==b else 0) for b in range(21)] for a in range(21)])
    W=rounded_up(1/(mu-26*delta),inverse_grid)
    assert W*(mu-26*delta)>=1
    tangent_op,tangent_ldl=upper_spectral(U,10**6)
    hessian_op,hessian_ldl=upper_spectral(hnormal,1000)
    tres=sqrt_upper(residual["tangent_residual_square"],10**6)
    hres=sqrt_upper(residual["hessian_residual_square"],10**6)
    dA=FRAME_BOUND*W*tres
    gapU=max(F(1,4000),rounded_up(dA+sqrt_upper(residual["stored_tangent_gap_square"],2**40),10**6))
    u=rounded_up(tangent_op+dA,1000)
    dB=FRAME_BOUND*W*(hres+F(7,2)*dA*(2*tangent_op+dA))
    B0=FRAME_BOUND*hessian_op
    beta=rounded_up(B0+dB,1000)
    D=math.lcm(*(v.denominator for m in (U,H) for r in m for v in r))
    uNum,hNum=integer_matrix(U,D),integer_matrix(H,D)
    cubic=cubic_packet(uNum,hNum,D,weight,second,radius)
    # Variation of true vs proposed directions at the same physical W and z.
    cubic_perturbation=W*(F(21,2)*(dA*beta+tangent_op*dB)+
                          5*dA*(u*u+tangent_op*u+tangent_op*tangent_op))
    t3=rounded_up(W*(cubic["spectral_bound"]+cubic["frob_bound"])+cubic_perturbation,10)
    # Integer mixed bounds for 0,1,2,3 additional direction factors.
    c0,c1,c2,c3=[sqrt_upper(W*W*12*2**k,1) for k in range(4)]
    r=F.from_float(float.fromhex(row["r"]))
    budget=F.from_float(float.fromhex(row["n"]))
    speed=u+r*beta
    t4=rounded_up(c2*u**4+3*c0*beta**2+6*c1*u*u*beta,1)
    l5=rounded_up(10*c2*speed**3*beta+c3*speed**5+15*c1*beta**2*speed,1)
    return {"schema_version":1,
            "scope":"Exact candidate arithmetic only; physical bindings and Lean kernel proof pending",
            "seed":i,"source":{"atlas_sha256":sha(atlas_path),"basis_sha256":sha(basis_path),
                               "bundle_sha256":sha(bpath)},
            "data":{"den":D,"u_num":uNum,"h_num":hNum,"weight_num":weight,
                    "second_num":second,"radius_num":radius},
            "residuals":residual,"lower":{"mu":mu,"delta":delta,"W":W,**lower},
            "tangent":{"op":tangent_op,"residual_bound":tres,"proposal_gap":dA,**tangent_ldl},
            "hessian":{"op":hessian_op,"residual_bound":hres,"proposal_gap":dB,**hessian_ldl},
            "cubic":{**cubic,"direction_perturbation":cubic_perturbation},
            "mixed_bounds":[c0,c1,c2,c3],
            "direct":solve_direct(r,budget,gapP,gapU,W,u,beta,t3,t4,l5)}


def encode(v):
    if isinstance(v,F):
        return str(v)
    raise TypeError(type(v))


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("bundle",type=Path)
    p.add_argument("basis",type=Path)
    p.add_argument("output",type=Path)
    p.add_argument("--atlas",type=Path,default=ATLAS)
    p.add_argument("--gap-p",type=F,default=F(1,7500))
    p.add_argument("--jacobian-box-scale",type=int,default=512,
                   help="entry radius grid; tighter grids require a new physical Jacobian box proof")
    p.add_argument("--inverse-grid",type=int,default=10,
                   help="rational grid for the checked inverse upper bound")
    a=p.parse_args()
    value=packet(a.bundle,a.basis,a.atlas,a.gap_p,a.jacobian_box_scale,a.inverse_grid)
    data=(json.dumps(value,default=encode,indent=2)+"\n").encode()
    a.output.write_bytes(gzip.compress(data,mtime=0) if a.output.suffix==".gz" else data)
    print("seed",value["seed"],"W",value["lower"]["W"],
          "direct passes (preflight only)",value["direct"]["passes"])
