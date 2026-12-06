"""Minimum nonempty closure under every *used original* atlas cap target.

This finite source-inventory check does not prove any physical transfer.
It complements the Fourier-forward closure with reverse reachability from
all original seed vertices, and emits explicit two-direction tree witnesses.
"""
import argparse
from collections import Counter, deque
import hashlib
import json
from pathlib import Path

from check_atlas_edge_closure import inventory
from check_seed_atlas_cap_rows import ATLAS, EXPECTED_SHA256


def walk(adj, root):
    parent = {root: None}
    work = deque([root])
    while work:
        u = work.popleft()
        for v in sorted(adj[u]):
            if v not in parent:
                parent[v] = u
                work.append(v)
    return parent


def audit(parent, adj, root):
    assert parent[root] is None
    assert all(u == root or (p in parent and u in adj[p]) for u, p in parent.items())
    for u in parent:
        seen = set()
        while u != root:
            assert u not in seen
            seen.add(u)
            u = parent[u]
        assert u == root
    assert all(v in parent for u in parent for v in adj[u])


def run(path):
    n, adj, counts, target_rows = inventory(path)
    rev = [set() for _ in adj]
    for u, out in enumerate(adj):
        for v in out:
            rev[v].add(u)
    forward = walk(adj, n)
    reverse = walk(rev, n)
    audit(forward, adj, n)
    audit(reverse, rev, n)
    # For any original vertex v, reverse[v] follows an ORIGINAL edge v -> p
    # to the edge vertex. Every nonempty forward-closed set must therefore
    # contain the edge and its entire forward closure. Conversely that
    # closure is itself closed. Bidirectional reach for vertices inside it
    # makes it a single strongly connected component.
    assert set(reverse) == set(range(n + 1))
    sink = set(forward)
    assert all(adj[u] <= sink for u in sink)
    cap_counts = Counter()
    for u in sink:
        cap_counts.update(counts[u])
    digest = hashlib.sha256(json.dumps(target_rows, separators=(',', ':')).encode()).hexdigest()
    return {
        'scope': 'Exact original used-target graph; minimal nonempty forward-closed subset and unique terminal SCC only. Physical caps and geometry are not proved.',
        'atlas_sha256': EXPECTED_SHA256,
        'cap_target_rows_sha256': digest,
        'vertex_count': n + 1,
        'edge_vertex': n,
        'vertices_reaching_edge': len(reverse),
        'minimum_nonempty_closed_vertices': len(sink),
        'minimum_nonempty_closed_seed_count': len(sink) - 1,
        'retained_used_caps': dict(cap_counts),
        'omitted_seeds': sorted(set(range(n)) - sink),
        'forward_parent_from_edge': {str(i): forward[i] for i in sorted(forward)},
        'next_original_edge_toward_edge': {str(i): reverse[i] for i in sorted(reverse)},
        'independent_tree_checks': True,
    }


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    parser.add_argument('--atlas', type=Path, default=ATLAS)
    a = parser.parse_args()
    d = run(a.atlas)
    a.output.write_text(json.dumps(d, indent=2) + '\n')
    print('All vertices reach edge:', d['vertices_reaching_edge'], 'minimum nonempty closure:', d['minimum_nonempty_closed_vertices'], 'seeds:', d['minimum_nonempty_closed_seed_count'])
