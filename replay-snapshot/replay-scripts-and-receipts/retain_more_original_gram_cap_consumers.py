"""Retain original Fourier caps with their Lean kernel checks and source identity."""
from pathlib import Path
import json
import re

from retain_verified_group00_sources_dec05 import (
    actual, archive, axe, dump, hash_file, local_imports, notes, repo, run, source,
    successful, white, work,
)


def retain_closure(module, copied):
    rel = source(module)
    target = (archive if module.startswith('MUB6Joint.') else repo) / rel
    if target.exists() or target in copied:
        assert (target.read_bytes() if target.exists() else copied[target]) == (work/rel).read_bytes(), module
        return
    actual(module, copied)
    for dependency in re.findall(r'^(?:public )?import ([\w.]+)$', (work/rel).read_text(), re.M):
        if dependency.startswith(('MUB6Joint.', 'QatlibOpenQuestions.')):
            retain_closure(dependency, copied)


def main():
    copied = {}
    seeds = {}
    for seed in (2569, 2598, 2634):
        if not successful(f'group00-bind-original-gram-caps-{seed}'):
            continue
        prefix = f'MUB6Joint.PilotBox.BoundaryGram.Seed{seed}'
        combined = prefix + '.All'
        retain_closure(combined, copied)
        _, imports, all_info = actual(combined, copied)
        replay = run / 'group00-original-corner-bounds' / f'Seed{seed}.json'
        rows = json.loads(replay.read_bytes())['records']
        checked_caps = [row for row in rows if row['kind'] != 'T0']
        expected = {f"{prefix}.Cap{row['cap']:03}.{mode.capitalize()}.norm_lt_one"
                    for row in checked_caps for mode in row['rational_grams']}
        got = set()
        shards = {}
        for module in re.findall(r'^import (MUB6Joint\.[\w.]+)$', (work/source(combined)).read_text(), re.M):
            event, setup, info = actual(module, copied)
            audit = axe(event)
            assert not (got & audit.keys()), module
            assert all(set(v) == white for v in audit.values()), module
            got |= audit.keys()
            artifact = Path(imports['importArts'][module][0][0])
            assert hash_file(artifact) == info['olean_sha256'], module
            info.update({'declarations': sorted(audit), 'axioms': sorted(white),
                         'actual_imports': local_imports(module, setup, copied)})
            shards[module] = info
        assert expected == got, expected ^ got
        seeds[str(seed)] = {'checked_caps': len(checked_caps), 'verified_declarations': len(got),
                            'published_replay_sha256': hash_file(replay), 'combined': all_info, 'shards': shards}
    assert {'2569', '2598'} <= seeds.keys()
    for path, data in copied.items():
        path.parent.mkdir(exist_ok=True, parents=True)
        path.write_bytes(data)
    dump(notes/'fourier-group00-additional-boundary-gram-consumers.json', {
        'scope': 'Original cap Grams bound physical normalized outputs if their residuals meet the published budgets.',
        'mathlib_revision': '56a005855ea17e0b0958f73ec801ae140b0a1679',
        'lean_toolchain': 'leanprover/lean4:v4.35.0', 'seeds': seeds,
    })
    print({s: (v['checked_caps'], v['verified_declarations']) for s, v in seeds.items()})


if __name__ == '__main__':
    main()
