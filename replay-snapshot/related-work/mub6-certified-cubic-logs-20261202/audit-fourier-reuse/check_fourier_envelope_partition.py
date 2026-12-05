"""Check all 2775 source envelopes against the closed Fourier radius 7/40.

Usage: python3 check_fourier_envelope_partition.py UPSTREAM BOUNDS POSITIVES DIRECTIONS

The original atlas is read from the pinned upstream Git blob. The three remaining
arguments are local JSON files (plain or gzip). No external Python packages,
floating-point arithmetic, search for directions or optimisation are used.

The space is 6x6 real phase matrices in radians. H denotes orthogonal
double centering, so |H Y| is the Frobenius quotient norm after independent
row and column phases. A relabelled Fourier lift has entries pi*k_ij/3,
k_ij = a_i b_j (mod 6), with arbitrary integer winding and permutations a,b.
The 97 positive rows use one relabelling and winding for the entire envelope.
A negative point allows the challenger to choose both afresh for that point.

For any 2x2 rectangle difference D, |D Y| <= 2 |H Y| by Cauchy-Schwarz.
Anchor D at row and column 0. A radius-R representative requires integer
m_ij with |D P - pi*m_ij/3| <= 2R. For R=7/40, 4R < pi/3, so normalized
lifts are unique. Normalizing Fourier residues gives
m_ij = (a_i-a_0)(b_j-b_0) mod 6. Conversely any such product with
permutation factors is a relabelled Fourier matrix up to row/column
phases and winding. Factor recovery is exhaustive: in a true factorization
there is a row of factor 1 and, in that row, a column of factor 1.
Two lifts with equal anchor differences differ by a row plus a column,
so they give the same H. This proves completeness of the negative center
tests over all independent row/column permutations, phases and windings.
Allowing simultaneous conjugation or transpose as additional actions gives
the same Fourier orbit: conjugation negates one permutation modulo six;
transpose exchanges the two permutations. The Frobenius norm is invariant
under both actions.

For the 32 negative directions check w=r*z/den is admissible. With the
permitted winding chosen at the center, let V=H(P-pi*k/3+U w) and take
nu=n*V/|V|. Its Frobenius norm is n, and it is horizontal. We check
R < |V|+n < pi/12. Every anchored rectangle error for this point is
therefore <pi/6. Any radius-R alternative must also have errors at most
2R < pi/6; uniqueness of the nearest multiple of pi/3 forces the same
anchor differences and the same over-radius horizontal norm.

All negative conclusions concern the full published affine envelopes, whose
w and nu independently range over their Euclidean balls. Their counterexample
points carry no claim of Hadamardness or physical realizability.
"""
import argparse
import gzip
import hashlib
import json
import subprocess
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations
from pathlib import Path

REV = "827b48379bf52fc0272654afe54f682f7eb77036"
ATLAS_SHA = "33ad9798eb7a5585c486f2427a6b223867a43b308b7f184467b4cd5956bd8baf"
R = F(7, 40)
PI = (F(314159265358979323846, 10**20), F(314159265358979323847, 10**20))
IX = range(6)
N = 2775


def check(ok, message):
    if not ok:
        raise ValueError(message)


def json_bytes(raw):
    return json.loads(gzip.decompress(raw) if raw.startswith(b"\x1f\x8b") else raw)


def indexed(rows):
    table = {}
    for row in rows:
        i = row["index"]
        check(type(i) is int and 0 <= i < N and i not in table, f"invalid or duplicate id {i}")
        table[i] = row
    return table


def dyadic(x):
    mant, power = x.lower().split("p")
    a, b = mant.split(".")
    return F(int(a+b, 16)) * F(2)**(int(power)-4*len(b))


def check_pi():
    # Machin: (5+i)^4(239-i) has argument pi/4. The arctan sum is in
    # (0,pi/2), since 0<atan(1/239)<atan(1/5)<1/5 and pi>3.
    re, im = 1, 0
    for a, b in [(5,1)]*4+[(239,-1)]:
        re, im = re*a-im*b, re*b+im*a
    check(re == im and re > 0, "Machin identity")
    def partial(d, n):
        return sum(F((-1)**j, (2*j+1)*d**(2*j+1)) for j in range(n))
    check(PI[0] < 16*partial(5,30)-4*partial(239,31)
          <= 16*partial(5,31)-4*partial(239,30) < PI[1], "pi bounds")


def dot(x, y):
    return sum(a*b for a,b in zip(x,y))


def horizontal(x):
    rs = [sum(x[6*i:6*i+6]) for i in IX]
    cs = [sum(x[j::6]) for j in IX]
    mean = F(sum(rs),36)
    return [x[h]-F(rs[h//6]+cs[h%6],6)+mean for h in range(36)]


def rectangle_energies(p, k):
    # Sum over the 225 unordered rectangles of D(Y)^2 is 36 |H(Y)|^2.
    terms = []
    for i,u in combinations(IX,2):
        for j,v in combinations(IX,2):
            a,b,c,d = 6*i+j,6*u+v,6*i+v,6*u+j
            terms.append((p[a]+p[b]-p[c]-p[d],k[a]+k[b]-k[c]-k[d]))
    return [sum((a-q*b/3)**2 for a,b in terms)/36 for q in PI]


def operator_bound(u, lam):
    scale = max(x.denominator for x in [lam]+u)
    a = [int(x*scale) for x in u]
    l = int(lam*scale)
    G = [[(l*l if i == j else 0)-dot(a[i::4],a[j::4]) for j in range(4)] for i in range(4)]
    for m in range(1,5):
        det = 0
        for perm in permutations(range(m)):
            value = (-1)**sum(perm[i]>perm[j] for i,j in combinations(range(m),2))
            for i,j in enumerate(perm):
                value *= G[i][j]
            det += value
        if det <= 0:
            return False
    return lam >= 0


def anchor_lift(p):
    k = []
    for h in range(36):
        y = p[h]-p[(h//6)*6]-p[h%6]+p[0]
        # Integer enclosure for 3*(y+[-2R,2R])/pi; no candidate search.
        lo = min(3*(y-2*R)/q for q in PI)
        hi = max(3*(y+2*R)/q for q in PI)
        first = -((-lo.numerator)//lo.denominator)
        last = hi.numerator//hi.denominator
        if first > last:
            return None
        check(first == last, "ambiguous anchored integer")
        k.append(first)
    return k


def factors_exist(k):
    for i in IX:
        c = [v%6 for v in k[6*i:6*i+6]]
        if sorted(c) != list(IX):
            continue
        a = [k[6*h+c.index(1)]%6 for h in IX]
        if sorted(a) == list(IX) and all((k[h]-a[h//6]*c[h%6])%6==0 for h in range(36)):
            return True
    return False


def range_square(v, g):
    # Exact extrema of |v-tg|^2 over the (rational) closed pi interval.
    b = dot(g,g)
    vertex = max(PI[0], min(PI[1], dot(v,g)/b)) if b else PI[0]
    def sq(t):
        return sum((x-t*y)**2 for x,y in zip(v,g))
    return sq(vertex), max(sq(t) for t in PI)


def positive(row, p, u, r, n, lam):
    a,c,z = row["rows"],row["columns"],row["winding"]
    check(all(type(i) is int for i in a+c+z) and sorted(a)==sorted(c)==list(IX) and len(z)==36, "positive relabelling")
    k = [a[h//6]*c[h%6]%6+6*z[h] for h in range(36)]
    b = R-r*lam-n
    check(min(lam,b)>0 and b==F(row["budget"]), "positive budget")
    sq = rectangle_energies(p,k)
    check(sq==[F(row["center_square_lo"]),F(row["center_square_hi"])] and max(sq)<b*b, "positive center")
    check(operator_bound(u,lam), "positive operator bound")


def negative(row, v, g, u, r, n):
    z,d = row["z"],row["den"]
    check(type(d) is int and d>0 and len(z)==4 and all(type(t) is int for t in z)
          and dot(z,z)<=d*d, "inadmissible direction")
    w = [r*t/d for t in z]
    disp = horizontal([dot(u[i:i+4],w) for i in range(0,144,4)])
    lo,hi = range_square([x+y for x,y in zip(v,disp)],g)
    check(n<R and lo>(R-n)**2 and n<PI[0]/12 and hi<(PI[0]/12-n)**2, "outside certificate")
    return lo-(R-n)**2


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    for name in ("upstream","bounds","positives","directions"):
        parser.add_argument(name,type=Path)
    args = parser.parse_args()
    check_pi()
    blob = subprocess.check_output(["git","-C",str(args.upstream),"show",REV+":proof/seed_atlas/results/seed_atlas_certificate.json.gz"])
    check(hashlib.sha256(blob).hexdigest()==ATLAS_SHA,"atlas sha256")
    seeds = json_bytes(blob)["seeds"]
    bounds = json_bytes(args.bounds.read_bytes())
    pos = indexed(json_bytes(args.positives.read_bytes()))
    dirs = json_bytes(args.directions.read_bytes())
    check(bounds["upstream"]==dirs["upstream"]==REV and bounds["atlas_sha256"]==ATLAS_SHA,"source provenance")
    neg = indexed(dirs["directions"])
    check(len(seeds)==len(bounds["bounds"])==N,"source row counts")
    check(len(pos)==97 and len(neg)==32 and pos.keys().isdisjoint(neg),"row sets")
    counts = Counter()
    seen_pos,seen_neg = set(),set()
    gaps = []
    for idx,s in enumerate(seeds):
        try:
            p=list(map(dyadic,s["P"]))
            check(len(p)==36,"center dimension")
            r,n = dyadic(s["r"]),dyadic(s["n"])
            check(min(r,n)>=0,"empty affine envelope")
            k = anchor_lift(p)
            if k is None:
                counts["anchor_excluded"]+=1
                continue
            if not factors_exist(k):
                counts["residue_excluded"]+=1
                continue
            v = horizontal(p)
            g = horizontal([F(t,3) for t in k])
            lo,hi = range_square(v,g)
            if lo>R**2:
                counts["center_excluded"]+=1
                continue
            check(hi<=R**2,"insufficient pi precision at center")
            u=list(map(dyadic,s["U"]))
            check(len(u)==144,"frame dimension")
            if idx in pos:
                positive(pos[idx],p,u,r,n,dyadic(bounds["bounds"][idx][1]))
                seen_pos.add(idx)
                counts["whole_envelope_inside"]+=1
            else:
                check(idx in neg,"missing outside direction")
                gaps.append((negative(neg[idx],v,g,u,r,n),idx))
                seen_neg.add(idx)
                counts["explicit_outside"]+=1
        except (ValueError,KeyError,TypeError) as err:
            raise ValueError(f"seed {idx}: {err}") from err
    check(seen_pos==set(pos) and seen_neg==set(neg),"unused certificate record")
    check(sum(counts.values())==N,"incomplete partition")
    gap,i = min(gaps)
    print(json.dumps({"upstream":REV,"source":ATLAS_SHA,"total":N,"counts":dict(counts),
                      "minimum_outside_squared_gap_seed":i,
                      "minimum_outside_squared_gap":str(gap)}, indent=2))


if __name__ == "__main__":
    main()
