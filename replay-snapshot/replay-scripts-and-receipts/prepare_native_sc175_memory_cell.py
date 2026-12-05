"""Recompose an unchanged SC175 statement from the authentic bounded hint traversals."""
from pathlib import Path
import hashlib
import json
import re
import sys

from continue_proofs_dec03 import t, w

upstream = t.parent / 'mub6-intake-20261201/no-four'
repo = t.parent / 'mub6-fourier-sc175-20261204'
sys.path[:0] = [str(repo / 'pursuits/mub6/experiments'), str(upstream / 'kernel_atlas/generators')]
from export_sc175_physical_cell import released_words, physical_parts, physical_source, write_parts, hint_boundaries, source_text
from kpack import split_text

relative = Path('KernelAtlas/X/SC175')
native = w / '.lake/mub6-upstream/kernel_atlas/lean' / relative


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def prepare(a, b):
    name = f'Cell{a:02d}_{b:02d}'
    base = t / 'native-sc175-bounded-short-cells'
    root = base / relative
    root.mkdir(parents=True, exist_ok=True)
    partition = json.loads((t / 'sc175-partitions' / (name + '.json')).read_bytes())
    release = source_text(upstream, f'X/SC175/H2Slab{a:02}')
    decl, width, packed, words = released_words(release, a, b, split_text)
    assert partition['cell'] == [a, b] and words == partition['words']
    assert len(partition['cuts']) == 1729
    children = {tuple(map(int, key.split(','))): value for key, value in partition['children'].items()}
    write_parts(root,a,b,decl,width,packed,words,hint_boundaries(partition['cuts'],children,257),split_text)
    physical_parts(root,a,b,words,physical_source(a,b,words,partition['cuts'],children,release))
    data = root / 'PhysicalParts' / name / 'Part000.lean'
    source = data.read_text()
    branch = 'import KernelAtlas.SC175Replay.Data\n'
    assert source.count(branch)==1
    notation = 'local notation "ℕ" => Nat\n'
    assert source.count(notation) == 1
    source = source.replace(notation, '').replace('ℕ', 'Nat')
    data.write_text(source.replace(branch, 'import KernelAtlas.X.SC175.L2Data\nimport KernelAtlas.Tangent2L\n'))
    checked=Path('Subslabs') / (name + '.lean')
    statement=re.search(rf'^theorem sub2_{a}_{b} : .*?(?= := by decide \+kernel$)',release,re.M)[0]
    assert f'{statement} := by\n' in (root / checked).read_text()
    previous=(native/checked).read_bytes()
    assert f'{statement} := by decide +kernel\n'.encode() in previous
    assert decl.encode() in previous
    files = [root/checked,root/'HintData'/(name+'.lean')]
    for kind in ('HintParts','PhysicalParts'):
        files.extend(sorted((root/kind/name).glob('*.lean')))
    sources={str(f.relative_to(root)):digest(f.read_bytes()) for f in files}
    manifest={'words':len(words),'published_statement':statement,'original_source_sha256':digest(previous),'sources':sources}
    (base / f'{name}-sources.json').write_text(json.dumps(manifest,indent=2)+'\n')
    print(f'{name}: {len(words)} original hints, {len(files)} bounded source modules, unchanged theorem.',flush=True)


if __name__=='__main__':
    prepare(*map(int,sys.argv[1:]))
