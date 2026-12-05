"""Record the exact new-lock build and transitive audits of the requested endpoints."""

from pathlib import Path
import hashlib
import json
import re
import subprocess
import time

from continue_proofs_dec03 import done, env, t


ROOT = t.parent / 'mub6-fourier-sc175-20261204'
TARGETS = ('QatlibOpenQuestions.OpenQuestions.MUB6.CompleteAtlasMaximum',
           'QatlibOpenQuestions.OpenQuestions.MUB6.FourierTube.Affine',
           'QatlibOpenQuestionsTests.MUB6PublishedFourierEdgeRegression')
DECLS = ('QatlibDev.OpenQuestions.MUB6.greatest_complete_iff_no_atlas_quartet',
         'QatlibOpenQuestions.MUB6.FourierTube.Group00.original_tubes')
REQUIRED = ('mub6-93adf0b6-formal-targets', 'mub6-93adf0b6-transitive-axioms',
            'mub6-93adf0b6-affine-fresh-source')
TOOL = Path.home() / '.elan/toolchains/leanprover--lean4---v4.35.0'
LOCKED = '93adf0b6c772cbd59b1197a7b3b9135548edb82f'


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def fresh(name):
    log = t / (name + '.log')
    result = t / (name + '.exit')
    return log.is_file() and result.is_file() and result.stat().st_mtime_ns >= log.stat().st_mtime_ns


def wait():
    while not all(fresh(n) for n in REQUIRED):
        if any(fresh(n) and not done(n) for n in REQUIRED):
            raise SystemExit('The latest directed new-lock run is terminal and needs repair.')
        time.sleep(20)
    assert all(done(n) for n in REQUIRED)


def actual_obj(module):
    file = Path(*module.split('.'))
    srcdir = ROOT / 'verification' if module.startswith('QatlibOpenQuestionsTests.') else ROOT
    src = srcdir / file.with_suffix('.lean')
    dst = ROOT / '.lake/build/lib/lean' / file.with_suffix('.olean')
    raw = json.loads(dst.with_suffix('.trace').read_text())
    name, = [name for name in raw['outputs']['o'] if name.endswith('.olean')]
    actual = TOOL / 'lake/cache/artifacts' / name
    if dst.exists():
        assert sha(actual) == sha(dst)
    receipt = {'source_sha256': sha(src), 'olean_sha256': sha(actual)}
    if raw['synthetic']:
        assert module == TARGETS[1], module
        replay = t / 'mub6-93adf0b6-source-replay/Affine.olean'
        stdout = (t / (REQUIRED[2] + '.log')).read_text()
        match = re.search(re.escape(f"'{DECLS[1]}' depends on axioms: [") + r'([^\]]+)\]', stdout)
        assert match, DECLS[1]
        used = [a.strip() for a in match[1].split(',')]
        assert set(used) <= {'propext', 'Classical.choice', 'Quot.sound'}
        receipt['source_replay_olean_sha256'] = sha(replay)
        receipt['source_replay_axioms'] = used
        receipt['cached_trace_synthetic'] = True
    else:
        source, = [h for name, h in raw['inputs'] if name == str(src.resolve())]
        receipt['lake_source_hash'] = source
    return receipt


if __name__ == '__main__':
    wait()
    manifest = json.loads((ROOT / 'lake-manifest.json').read_text())
    packages = {item['name']: item['rev'] for item in manifest['packages']}
    assert packages['Qatlib'] == LOCKED
    for name, pin in packages.items():
        actual = subprocess.check_output(['git', '-C', ROOT / '.lake/packages' / name, 'rev-parse', 'HEAD'],
                                         text=True, env=env).strip()
        assert actual == pin, name
    log = (t / (REQUIRED[1] + '.log')).read_text()
    axioms = {}
    for thm in DECLS:
        match = re.search(re.escape(f"'{thm}' depends on axioms: [") + r'([^\]]+)\]', log)
        assert match, thm
        used = [name.strip() for name in match[1].split(',')]
        assert set(used) <= {'propext', 'Classical.choice', 'Quot.sound'}
        axioms[thm] = used
    record = {'qatlib': LOCKED, 'packages': packages,
              'lean_toolchain': (ROOT / 'lean-toolchain').read_text().strip(),
              'targets': {module: actual_obj(module) for module in TARGETS}, 'axioms': axioms,
              'scope': 'Complete-basis equivalence, four affine enclosures, and the published Fourier edge regression.'}
    path = t / 'mub6-93adf0b6-kernel-receipt.json'
    path.write_text(json.dumps(record, indent=2) + '\n')
    print('Checked three modules and two named transitive axiom closures on the new Qatlib lock.', flush=True)
