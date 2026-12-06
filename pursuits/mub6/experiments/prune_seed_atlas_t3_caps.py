"""Try removing expensive T3 caps, using exact integer polar certificates.

An attempted deletion is accepted only if a fresh closed neighbor certificate
passes the existing exact checker. No approximate hull calculation is trusted.
An outside supporting vertex is a rigorous obstruction to that deletion.
Results are candidate data until the corresponding Lean coverage and transfer
consumers are checked, and preserve every retained original cap index.
"""
import argparse
from collections import Counter
from itertools import combinations
import hashlib
import json
from pathlib import Path

from check_atlas_edge_closure import check as edge_closure
from check_seed_atlas_cap_rows import ATLAS, EXPECTED_SHA256
from check_seed_atlas_polar_neighbors import certify, dual_vertex, slack
from cover_seed_atlas_spheres import load_cert, read_caps


def rows_of(record):
    return [tuple(v*c.denominator for v in c.normal)+(-c.numerator,)
            for c in read_caps(record)]


def try_remove(record, index):
    cells = [tuple(sorted(c)) for c in record["caps"]["coverage"]["simplices"]]
    caps = record["caps"]["caps"]
    rows = rows_of(record)
    if not 0 <= index < len(caps):
        raise ValueError("cap index out of range")
    remain = [j for j in range(len(caps)) if j != index]
    if len(remain) < 5:
        return None, {"status":"too-few-caps"}
    incident = [c for c in cells if index in c]
    neighbors = sorted({j for c in incident for j in c if j != index})
    facets = {c for c in cells if index not in c}
    added = 0
    # For a simplicial hull, replacement facets lie within the removed
    # vertex's link. For degeneracies we only rely on the final exact
    # certificate, never on candidate enumeration being complete.
    for cell in combinations(neighbors,4):
        if cell in facets:
            continue
        try:
            vertex = dual_vertex([rows[j] for j in cell])
        except ValueError:
            continue
        if any(slack(rows[j],vertex) < 0 for j in remain):
            continue
        if vertex[4]**2 < sum(x*x for x in vertex[:4]):
            return None, {"status":"outside-supporting-vertex",
                          "active":cell, "integer_vertex":vertex}
        facets.add(cell)
        added += 1
    remake = {old:new for new,old in enumerate(remain)}
    # All retained cap data (including group_index and transfer witnesses)
    # stay byte-for-byte identical as JSON values.
    reduced = {**record,"caps":{**record["caps"],"caps":[caps[j] for j in remain],
        "coverage":{**record["caps"]["coverage"],"cap_count":len(remain),
                    "simplices":[[remake[j] for j in c] for c in sorted(facets)]}}}
    try:
        exact = certify(reduced)
    except ValueError as err:
        return None, {"status":"certificate-not-found","reason":str(err)}
    return reduced, {"status":"exact-neighbor-certificate","added_facets":added,
                     "removed_incident_facets":len(incident),"certificate":exact}


def prune(record):
    current = record
    kept = list(range(len(record["caps"]["caps"])))
    candidates = [i for i,cap in enumerate(record["caps"]["caps"])
                  if record["transfers"][cap["group_index"]]["kind"] == "T3"]
    attempts = []
    for original in candidates:
        local = kept.index(original)
        reduced, info = try_remove(current,local)
        if "active" in info:
            info["original_active"] = [kept[j] for j in info.pop("active")]
        info["original_cap"] = original
        info["remaining_before"] = kept.copy()
        attempts.append(info)
        if reduced is not None:
            current = reduced
            kept.pop(local)
    checked = certify(current)
    return {"retained_original_indices":kept,"attempts":attempts,
            "simplices":current["caps"]["coverage"]["simplices"],
            "certificate":checked}


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("output",type=Path)
    p.add_argument("--atlas",type=Path,default=ATLAS)
    p.add_argument("--start",type=int,default=0)
    p.add_argument("--stop",type=int,default=2775)
    args=p.parse_args()
    if not 0 <= args.start < args.stop <= 2775:
        p.error("invalid original seed range")
    atlas=load_cert(args.atlas)
    keep=set(map(int,edge_closure(args.atlas)["reachability_parent"]))
    args.output.mkdir(parents=True,exist_ok=True)
    for i in range(args.start,args.stop):
        if i not in keep:
            continue
        row=atlas["seeds"][i]
        if not any(row["transfers"][c["group_index"]]["kind"]=="T3" for c in row["caps"]["caps"]):
            continue
        result=prune(row)
        result.update(seed=i,atlas_sha256=EXPECTED_SHA256,
                      scope="exact source-level polar certificate candidate; no Lean hcover/htransfer claim")
        path=args.output/f"Seed{i:04}.json"
        body=json.dumps(result,indent=2)+"\n"
        if path.exists():
            if path.read_text()!=body:raise ValueError(f"changed prior result: {path}")
        else:path.write_text(body)
        print(i,Counter(a["status"] for a in result["attempts"]),flush=True)


if __name__=="__main__":
    main()
