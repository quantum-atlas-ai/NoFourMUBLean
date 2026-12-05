"""Check exact local neighbor certificates sufficient to bound the spherical polar."""

import argparse
from functools import reduce
from itertools import combinations
import json
from math import gcd
from multiprocessing import get_context
from pathlib import Path

from check_seed_atlas_cap_rows import ATLAS, EXPECTED_SHA256
from cover_seed_atlas_spheres import load_cert, read_caps

PAIRS = list(combinations(range(5), 2))
# Use complementary 2x2 minors to compute all five 4x4 minors of four 5-vectors.
MINORS = [((i,j),(k,l),(i,k),(j,l),(i,l),(j,k))
          for i,j,k,l in combinations(range(5),4)]


def dual_vertex(rows):
    u,v,w,x = rows
    uv = {(i,j): u[i]*v[j] - u[j]*v[i] for i,j in PAIRS}
    wx = {(i,j): w[i]*x[j] - w[j]*x[i] for i,j in PAIRS}
    values = []
    for ij,kl,ik,jl,il,jk in MINORS:
        values.append(uv[ij]*wx[kl] + uv[kl]*wx[ij] - uv[ik]*wx[jl] -
                      uv[jl]*wx[ik] + uv[il]*wx[jk] + uv[jk]*wx[il])
    # Lexicographic quadruples omit coordinates 4,3,2,1,0.
    signs = [1,-1,1,-1,1]
    q = tuple(s*x for s,x in zip(signs,reversed(values)))
    if q[4] == 0:
        raise ValueError("singular set of active normal vectors")
    g = reduce(gcd,q) * (1 if q[4] > 0 else -1)
    return tuple(x//g for x in q)


def slack(row, s):
    return -sum(a*b for a,b in zip(row,s))


def certify(record, export=False):
    caps = read_caps(record)
    rows = [tuple(v*c.denominator for v in c.normal) + (-c.numerator,) for c in caps]
    table = record["caps"]["coverage"]
    if table.get("dimension") != 4 or table.get("cap_count") != len(caps):
        raise ValueError("invalid dimension or cap count")
    cells = table["simplices"]
    if not cells:
        raise ValueError("empty list of candidate extrema")
    vertices = []
    unique = set()
    norm_boundary = 0
    for raw in cells:
        ids = tuple(raw)
        if len(ids)!=4 or len(set(ids))!=4 or any(type(i) is not int or not 0<=i<len(caps) for i in ids):
            raise ValueError("malformed extremum")
        key = tuple(sorted(ids))
        if key in unique:
            raise ValueError("duplicate extremum")
        unique.add(key)
        active = [rows[i] for i in ids]
        s = dual_vertex(active)
        if any(slack(row,s) != 0 for row in active):
            raise ValueError("incident plane does not pass through its listed vertex")
        room = s[4]**2 - sum(z*z for z in s[:4])
        if room < 0:
            raise ValueError("extremum outside the unit ball")
        norm_boundary += int(room == 0)
        vertices.append(s)

    ridges = {}
    closed = set()
    neighbors = [[None]*4 for _ in cells] if export else None
    for i, ids in enumerate(cells):
        for k in range(4):
            key = tuple(sorted(ids[:k] + ids[k+1:]))
            if key in closed:
                raise ValueError("a ridge has more than two incident extrema")
            if key not in ridges:
                ridges[key] = (i,k)
                continue
            j,l = ridges.pop(key)
            if slack(rows[ids[k]],vertices[j]) <= 0 or slack(rows[cells[j][l]],vertices[i]) <= 0:
                raise ValueError("one adjacent vertex does not strictly release the opposite plane")
            closed.add(key)
            if export:
                neighbors[i][k] = j
                neighbors[j][l] = i
    if ridges:
        raise ValueError("open ridge")
    result = {"caps":len(rows), "vertices":len(cells), "ridges":len(closed),
              "strict_directed_edges":2*len(closed), "unit_norm_vertices":norm_boundary,
              "max_integer_bits":max(abs(x).bit_length() for s in vertices for x in s)}
    if export:
        result["integer_vertices"] = vertices
        result["active_caps"] = cells
        result["neighbors"] = neighbors
    return result


SOURCE = None


def check(key):
    kind,i = key
    return (f"{kind}-{i:04d}", certify(SOURCE["seeds" if kind=="seed" else "edge"][i]))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--jobs", type=int, default=1)
    p.add_argument("--report", type=Path)
    args = p.parse_args()
    if args.jobs < 1:
        p.error("--jobs must be positive")
    SOURCE = load_cert(ATLAS)
    keys = [("edge",0)] + [("seed",i) for i in range(len(SOURCE["seeds"]))]
    if args.jobs == 1:
        rows = dict(map(check,keys))
    else:
        with get_context("fork").Pool(args.jobs) as pool:
            rows = dict(pool.imap_unordered(check,keys))
    if args.report:
        args.report.write_text(json.dumps({"atlas_sha256":EXPECTED_SHA256, "records":rows},
                                          sort_keys=True) + "\n")
    for field in ("caps","vertices","ridges","strict_directed_edges","unit_norm_vertices"):
        print(field, sum(x[field] for x in rows.values()))
    print("maximum integer bit length",max(x["max_integer_bits"] for x in rows.values()))
    print("edge",rows["edge-0000"])
    print("accepted",len(rows))
