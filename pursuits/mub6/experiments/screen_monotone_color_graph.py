"""Conservatively enlarge a captured Stage C graph using its exact color masks.

An O/U edge is never removed. This does not assert that the original capture's
omitted pair comparisons hold, and a new no-two-six proof is necessary for the
new graph. The original capture and color source are read-only.
"""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def table(text, name):
    prefix = f'def {name}Table : Array (Array Nat) := #['
    suffix = f'noncomputable def {name} '
    body = text.split(prefix, 1)[1].split(suffix, 1)[0]
    return [int(x, 0) for x in re.findall(r'0x[0-9a-f]+|\b\d+\b', body)]


def run(graph_path, color_source, numeric, out):
    original = json.loads(graph_path.read_text())
    text = color_source.read_text()
    orth, cross, ranks, domains, masks, choices = (table(text, k) for k in
        ('orth', 'cross', 'rankValue', 'domain', 'mask', 'choiceIndex'))
    assert orth == [int(x, 16) for x in original['O']]
    assert cross == [int(x, 16) for x in original['U']]
    n = len(orth)
    full = (1 << n) - 1
    # This exact maximization is for single-round color certificates only.
    assert len(cross) == len(ranks) == n and ranks == [0] * n
    assert domains == [full] and len(choices) == 5 * n
    assert all(0 <= c < len(masks) for c in choices)
    assert all(0 <= m <= full for m in masks)
    assert all(0 <= x <= full for x in orth + cross)
    forbid = [0] * n
    for mask in masks:
        for i in range(n):
            if mask >> i & 1:
                assert orth[i] & mask == 0
                forbid[i] |= mask
    covered = [0] * n
    for i in range(n):
        for k in range(5):
            covered[i] |= masks[choices[5*i+k]]
        assert cross[i] & ~covered[i] == 0
    new_o = [full ^ m for m in forbid]
    new_u = [sum(1 << j for j in range(n) if covered[i] >> j & 1 and covered[j] >> i & 1) for i in range(n)]
    # Recheck all original and new edge implications independently.
    for i in range(n):
        assert orth[i] & ~new_o[i] == 0 and cross[i] & ~new_u[i] == 0
        assert new_u[i] & ~covered[i] == 0
        for j in range(n):
            assert (orth[i] >> j & 1) == (orth[j] >> i & 1)
            assert (cross[i] >> j & 1) == (cross[j] >> i & 1)
            assert (new_o[i] >> j & 1) == (new_o[j] >> i & 1)
            assert (new_u[i] >> j & 1) == (new_u[j] >> i & 1)
            # Independently evaluate the exact mask constraints on every row.
        assert all(new_o[i] & mask == 0 for mask in masks if mask >> i & 1)
    if out.exists():
        raise ValueError('use a fresh candidate output directory')
    out.mkdir(parents=True)
    variant = out / 'numeric-variant'
    variant.mkdir()
    source_hashes = {k: sha(numeric/k) for k in ('Data.lean', 'T2Data.lean', 'L2Data.lean')}
    for k, h in source_hashes.items():
        (variant/k).write_bytes((numeric/k).read_bytes())
        assert sha(variant/k) == h
    counters = Counter()
    provenance = []
    for i in range(n):
        oldpath = numeric/f'PhysicalRow{i:04}.json'
        record = json.loads(oldpath.read_text())
        row = record['row']
        assert record['label_count'] == n and row['index'] == i
        assert record['source_sha256'] == source_hashes
        changed = {}
        for kind, old, new in [('O', orth[i], new_o[i]), ('U', cross[i], new_u[i])]:
            lower = (1 << i) - 1
            assert row['retained'][kind] == old & ~lower
            add = (new & ~old) & ~lower
            assert row['retained'][kind] & add == 0
            removed_hints = []
            new_hints = {}
            for key, word in row['joint_hints'][kind].items():
                j = int(key)
                assert i <= j < n and not (old >> j & 1)
                if add >> j & 1:
                    removed_hints.append(j)
                else:
                    new_hints[key] = word
            js = len(removed_hints)
            ds = add.bit_count() - js
            stats = row['stats']
            for cat, count in [('joint',js),('direct',ds)]:
                k = cat+kind
                before = stats.get(k,0)
                assert 0 <= count <= before
                counters[k+'_original'] += before
                counters[k+'_saved'] += count
                if before-count:
                    stats[k] = before-count
                else:
                    stats.pop(k,None)
            stats['kept'+kind] = stats.get('kept'+kind,0)+add.bit_count()
            row['retained'][kind] |= add
            row['joint_hints'][kind] = new_hints
            assert row['retained'][kind] == new & ~lower
            assert stats.get('joint'+kind,0) == len(new_hints)
            assert sum(stats.get(cat+kind,0) for cat in ('kept','direct','joint')) == n-i
            changed[kind] = {'added_ascending_bits': hex(add),'removed_unnecessary_joint_hint_indices': removed_hints}
        newpath = variant/oldpath.name
        newpath.write_text(json.dumps(record,sort_keys=True,separators=(',', ':'))+'\n')
        provenance.append({'index':i,'original_capture_sha256':sha(oldpath),'conservative_variant_sha256':sha(newpath),'changes':changed})
    graph = out/'conservative-graph.json'
    graph.write_text(json.dumps({'O':[hex(x) for x in new_o],'U':[hex(x) for x in new_u]},separators=(',', ':'))+'\n')
    report = {'scope':'Conservative new graph numerical/source variant. All original edges preserved, only added kept edges; new Lean graph proof and remaining row checks required.',
        'input_graph_sha256':sha(graph_path),'original_color_source_sha256':sha(color_source),'source_hashes':source_hashes,
        'new_graph_sha256':sha(graph),'vertices':n,'independent_masks':len(masks),'rounds':1,
        'added_ascending_edges':{k: sum((b>>i).bit_count()-(a>>i).bit_count() for i,(a,b) in enumerate(zip(old,new))) for k,old,new in [('O',orth,new_o),('U',cross,new_u)]},
        'checks':dict(counters),'rows':provenance}
    (out/'provenance.json').write_text(json.dumps(report,indent=2)+'\n')
    print('vertices',n,'added',report['added_ascending_edges'],'saved',dict(counters))
    return report


if __name__ == '__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for name in ('graph','color_source','numeric','output'):
        p.add_argument(name,type=Path)
    a=p.parse_args();run(a.graph,a.color_source,a.numeric,a.output)
