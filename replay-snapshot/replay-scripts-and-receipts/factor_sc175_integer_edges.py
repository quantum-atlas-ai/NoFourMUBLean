"""Stage row checks without importing the direct or joint continuous soundness proofs."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import hashlib
import json
import shutil
import subprocess
import sys

from continue_proofs_dec03 import build, t, w

source = t / 'sc175-factored-release'
project = t / 'sc175-arithmetic-edge-replay'
repo = t.parent / 'mub6-fourier-sc175-20261204'
base = Path('kernel_atlas/lean/KernelAtlas')
sc = base / 'X/SC175'
pins = {
    'Edges': '44dcf946907028c031e2622099944f7a70b22c43fc64ef83ea28db84e3d2ffe9',
    'StageCK': 'a3c367e1c1443d3683ab94f271d8ecb3dbdaa99c355ba15232d8f567c6eeb68d',
    'Joint2K': '31772aa2eb5ef73c5b34860a3975dfb4a78d74a50bd766db432dd3b455a119fa',
    'Joint2S': 'f2121ae8d67a04e76aa065af10dce34b16fa34207627c1747984749593be9458',
}


def pinned(name):
    path = source / base / (name + '.lean')
    raw = path.read_bytes()
    if hashlib.sha256(raw).hexdigest() != pins[name]:
        raise ValueError(f'published file {name} differs from the recorded source')
    return raw.decode()


def configure():
    edges, stage, decisions, sound = map(pinned, pins)
    start = edges.index('/-- `(a − b) mod 192`')
    finish = edges.index('/-! ### Soundness -/')
    default = 'def labD : Lab := ⟨0, 0, 0, 0, 0, 0⟩\n'
    assert stage.count(default) == 1
    numerical = ('import KernelAtlas.Labels\nimport KernelAtlas.Tables\n\n'
                 '/-! The original integer direct edge predicates and the default label. -/\n\n'
                 'namespace NoFourMUBs.KernelAtlas\n\n'
                 + edges[start:finish] + default + '\nend NoFourMUBs.KernelAtlas\n')
    split = edges[:start] + edges[finish:]
    split = split.replace('import KernelAtlas.Labels\nimport KernelAtlas.Tables', 'import KernelAtlas.EdgeCheckData')
    assert decisions.count('import KernelAtlas.StageCK\n') == 1
    assert sound.count('import KernelAtlas.Joint2K\n') == 1
    changed = {'EdgeCheckData': numerical, 'Edges': split, 'StageCK': stage.replace(default, ''),
               'Joint2K': decisions.replace('import KernelAtlas.StageCK\n', 'import KernelAtlas.EdgeCheckData\n'),
               'Joint2S': sound.replace('import KernelAtlas.Joint2K\n', 'import KernelAtlas.Joint2K\nimport KernelAtlas.StageCK\n')}
    project.mkdir()
    for f in ('lean-toolchain', 'lakefile.toml', 'lake-manifest.json'):
        shutil.copyfile(source / f, project / f)
    for d in ('lean', 'kernel_atlas'):
        shutil.copytree(source / d, project / d)
    for name, contents in changed.items():
        (project / base / (name + '.lean')).write_text(contents)
    generated = t / 'sc175-arithmetic-rows-sources'
    subprocess.run([sys.executable, '-B', repo / 'pursuits/mub6/experiments/export_sc175_pair_checks.py',
                    w / '.lake/mub6-upstream', generated], check=True)
    for f in generated.rglob('*.lean'):
        rel = f.relative_to(generated)
        target = project / rel
        target.parent.mkdir(parents=True, exist_ok=True)
        if f.name == 'RowValues.lean' and target.read_bytes() != f.read_bytes():
            raise ValueError('factored replay is serving another graph')
        target.write_bytes(f.read_bytes())
    deps = project / '.lake/packages'; deps.mkdir(parents=True)
    packages = json.loads((project / 'lake-manifest.json').read_bytes())['packages']

    def local(spec):
        name, rev, url = (spec[k] for k in ('name', 'rev', 'url'))
        src = source / '.lake/packages' / name
        dst = deps / name
        subprocess.run(['git', 'clone', '--local', '--quiet', '--no-checkout', src, dst], check=True)
        subprocess.run(['git', '-C', dst, 'remote', 'set-url', 'origin', url], check=True)
        subprocess.run(['git', '-C', dst, 'checkout', '--quiet', '--detach', rev], check=True)
    with ThreadPoolExecutor(max_workers=3) as pool:
        list(pool.map(local, packages))
    print('The original Stage C soundness proofs are outside the bounded row build.', flush=True)
    (project / 'edge-source-binding.json').write_text(json.dumps({k: {'source': pins.get(k),
        'transformed': hashlib.sha256(v.encode()).hexdigest()} for k,v in changed.items()}, indent=2)+'\n')


if __name__ == '__main__':
    if '--configure' in sys.argv:
        configure()
    if '--check' in sys.argv:
        from continue_proofs_dec03 import done
        name = 'KernelAtlas.X.SC175.'
        probe = (project / sc / 'PhysicalRows/Row000.lean').read_text()
        start = probe.index('/-- Both original physical edge tests')
        probe = probe[:start].split('private theorem window0',1)[0] + '''/-- Check one original pair with nonzero multipliers in both tests. -/
theorem pair_0_297 : checkPair 0 orth unbiased 297 = true := by decide +kernel

#print axioms pair_0_297
end Row000
end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
'''
        (project / sc / 'PhysicalRows/Pair0297.lean').write_text(probe)
        build('sc175-direct-and-joint-integer-pair-0297', project, [name + 'PhysicalRows.Pair0297'], 4)
        build('sc175-all-integer-pairs-from-label-000', project, [name + 'PhysicalRows.Row000'], 4)
        if not done('fourier-source-group00-direct-exclusion'):
            for lo in range(0,408,24):
                if done('fourier-source-group00-direct-exclusion'):
                    break
                block = f'Block{lo:03d}'
                build('sc175-numerical-only-' + block, project, [name + 'PhysicalRows.' + block], 4)
