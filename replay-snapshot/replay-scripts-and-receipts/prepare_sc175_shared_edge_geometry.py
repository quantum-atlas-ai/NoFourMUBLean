"""Give the checked SC175 edge arithmetic and continuous soundness one declaration owner."""

import hashlib
import json
from pathlib import Path
import re
import sys

from project_sc175_joint_arithmetic import declarations, out, src, t


SPLIT = t / 'sc175-shared-edge-geometry-source'
SOURCES = {
    'Bins': ('m1', 'm2', 'm3', 'm4', 'm5', 'sumAcc', 'ParQ'),
    'Tables': ('rdiv', 'gmul', 'allNat', 'allI6', 'Tab', 'Tab.eu', 'Tab.ep', 'Tab.pq', 'colB', 'nodeB'),
    'Tangent': ('TParQ',),
    'Tangent2K': ('zv',),
    'X/SC175/Data': ('pq', 'tab'),
    'X/SC175/T2Data': ('tq2',),
}
CHECKER = 'SC175Replay/EdgeBase'
TABLES = 'SC175Replay/EdgeTables'
DIRECT = ('dIdx', 'gadd', 'zsum', 'znorm2', 'edgeC', 'edgeOB', 'edgeUB', 'labD')
DOCSTRING = re.compile(r'/--(?:(?!-/).)*-/\s*\Z', re.S)


def digest(payload):
    return hashlib.sha256(payload.encode()).hexdigest()


def remove_original(text, body):
    """Move one full source declaration and its immediately preceding documentation."""
    assert text.count(body) == 1
    prefix, suffix = text.split(body)
    assert prefix.endswith('\n')
    return DOCSTRING.sub('', prefix) + suffix


def read(root, relative):
    return (root / (relative + '.lean')).read_text()


def render():
    arithmetic = out / 'KernelAtlas'
    bindings = json.loads((out / 'edge-input-binding.json').read_text())
    outputs = {m: read(arithmetic, m) for m in
               (CHECKER, TABLES, 'Joint2K', 'X/SC175/SparseEdgeChecks')}
    shared_base = declarations(outputs[CHECKER])
    shared_tables = declarations(outputs[TABLES])
    all_names = set()
    for module, names in SOURCES.items():
        text = read(src, module)
        original = declarations(text)
        is_table_data = module.startswith('X/')
        for name in names:
            owners = shared_tables if is_table_data else shared_base
            assert digest(original[name]) == bindings[f'{module}:{name}']
            assert owners[name] == original[name]
            text = remove_original(text, original[name])
            all_names.add(name)
        if module == 'Tables':
            start = text.index('lemma allNat_spec')
            after_theorem = '\nlemma allI6_spec'
            stop = text.index(after_theorem, start)
            proof = text[start:stop].strip()
            assert digest(proof) == bindings['Tables:allNat_spec']
            assert proof.replace('lemma allNat_spec', 'theorem allNat_spec', 1) in outputs[CHECKER]
            text = remove_original(text, proof)
        owner = TABLES if is_table_data else CHECKER
        outputs[module] = 'import KernelAtlas.' + owner.replace('/', '.') + '\n' + text

    original_checks = declarations(read(src, 'EdgeCheckData'))
    for name in DIRECT:
        assert digest(original_checks[name]) == bindings[f'EdgeCheckData:{name}']
        assert shared_base[name] == original_checks[name]
    all_names.update(DIRECT)
    outputs['EdgeCheckData'] = (
        'import KernelAtlas.SC175Replay.EdgeBase\n'
        'import KernelAtlas.Labels\n'
        'import KernelAtlas.Tables\n'
    )
    soundness = read(src, 'Joint2S')
    assert soundness.count('import KernelAtlas.Joint2K\n') == 1
    outputs['Joint2S'] = soundness.replace(
        'import KernelAtlas.Joint2K\n',
        'import KernelAtlas.Tangent2K\nimport KernelAtlas.EdgeCheckData\nimport KernelAtlas.Joint2K\n',
    )
    original_joint = read(src, 'Joint2K')
    start = original_joint.index('namespace NoFourMUBs.KernelAtlas')
    original_joint = original_joint[start:]
    assert digest(original_joint) == bindings['Joint2K:full numerical section']
    assert original_joint in outputs['Joint2K']
    for name in all_names:
        assert sum(name in declarations(text) for text in outputs.values()) == 1, name
    return outputs


if __name__ == '__main__':
    target = Path(sys.argv[1]) if len(sys.argv) > 1 else SPLIT
    outputs = render()
    target.mkdir()
    for module, text in outputs.items():
        path = target / 'KernelAtlas' / (module + '.lean')
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)
    (target / 'source-digests.json').write_text(json.dumps({
        name: digest(text) for name, text in outputs.items()
    }, indent=2, sort_keys=True) + '\n')
    print(len(outputs), 'Lean source transitions with verified single owners', flush=True)
