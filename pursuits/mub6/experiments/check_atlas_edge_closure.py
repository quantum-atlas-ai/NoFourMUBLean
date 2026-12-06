"""Check the smallest subset closed under the *used* atlas cap targets.

This is an exact finite source-inventory analysis, not a certificate of the
analytic cap transfers or the global theorem. It tests whether the existing
Fourier-anchored clopen atlas construction can omit unreachable seed balls.
"""
import argparse
from collections import Counter, deque
import gzip
import hashlib
import json
from pathlib import Path

from check_seed_atlas_cap_rows import ATLAS, EXPECTED_SHA256


def inventory(path):
    raw = path.read_bytes()
    if hashlib.sha256(raw).hexdigest() != EXPECTED_SHA256:
        raise ValueError("unexpected released atlas")
    data = json.loads(gzip.decompress(raw))
    n = len(data["seeds"])
    if n != 2775 or len(data["edge"]) != 1 or data["records"]:
        raise ValueError("unexpected atlas dimensions")
    # Index n denotes the Fourier-containing edge ball, not a seed.
    adj = [set() for _ in range(n+1)]
    cap_counts = [Counter() for _ in range(n+1)]
    target_rows = []
    for i, row in enumerate([*data["seeds"], *data["edge"]]):
        targets = []
        for j, cap in enumerate(row["caps"]["caps"]):
            g = cap["group_index"]
            if not isinstance(g, int) or not 0 <= g < len(row["transfers"]):
                raise ValueError(f"invalid cap group at {i}:{j}")
            tr = row["transfers"][g]
            kind, k = tr["kind"], tr["target"]
            if kind in ("T0","T1"):
                if not isinstance(k,int) or not 0 <= k < n:
                    raise ValueError(f"invalid seed target at {i}:{j}")
                dst = k
            elif kind == "T3" and k == 0 and i < n:
                dst = n
            else:
                raise ValueError(f"unexpected target {kind}:{k} at {i}:{j}")
            adj[i].add(dst)
            cap_counts[i][kind] += 1
            targets.append([j,g,kind,k])
        if not targets:
            raise ValueError(f"missing cap inventory at {i}")
        target_rows.append(targets)
    return n, adj, cap_counts, target_rows


def check(path):
    n, adj, counts, target_rows = inventory(path)
    # Deterministic BFS provides explicit parent witnesses for every reached node.
    parent = {n:None}
    todo = deque([n])
    while todo:
        i = todo.popleft()
        for j in sorted(adj[i]):
            if j not in parent:
                parent[j] = i
                todo.append(j)
    keep = set(parent)
    missing = sorted(set(range(n+1))-keep)
    if any(adj[i]-keep for i in keep):
        raise AssertionError("reachable set is not closed")
    # Reachability establishes minimality among sets containing n and closed
    # under every used target. It does not rule out replacement certificates.
    total = Counter()
    retained = Counter()
    for i,c in enumerate(counts):
        total.update(c)
        if i in keep:
            retained.update(c)
    digest = hashlib.sha256(json.dumps(target_rows,separators=(",",":")).encode()).hexdigest()
    return {"scope":"exact source graph only; no geometric cap or global exclusion proof",
            "atlas_sha256":EXPECTED_SHA256,"cap_target_rows_sha256":digest,
            "edge_index":n,"original_vertices":n+1,"retained_vertices":len(keep),
            "retained_seed_count":len(keep)-1,"omitted_seeds":missing,
            "all_used_caps":dict(total),"retained_used_caps":dict(retained),
            "omitted_caps":dict(total-retained),"closure":True,
            "reachability_parent":{str(i):parent[i] for i in sorted(parent)},
            "retained_adjacency_sha256":hashlib.sha256(json.dumps(
                [[i,sorted(adj[i])] for i in sorted(keep)],separators=(",",":")).encode()).hexdigest()}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output",type=Path)
    parser.add_argument("--atlas",type=Path,default=ATLAS)
    args = parser.parse_args()
    r = check(args.atlas)
    args.output.write_text(json.dumps(r,indent=2)+"\n")
    print("Retained:",r["retained_seed_count"],"seeds and edge; omitted:",r["omitted_seeds"])
    print("Retained used caps:",r["retained_used_caps"],"omitted:",r["omitted_caps"])
