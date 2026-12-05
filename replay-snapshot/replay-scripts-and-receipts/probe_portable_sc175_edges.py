"""Read back the source archive and replay the complete ordered arithmetic proof."""
import json
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import tarfile
import time

from assemble_actual_sc175_upper_join import copy_git_deps
from continue_proofs_dec03 import build, t

name = 'sc175-original-upper-all'
bundle = t / 'sc175-ordered-edges-source.tar.gz'
dest = t / 'sc175-portable-ordered-edges-replay'
target = 'KernelAtlas.X.SC175.UpperPairs.Rows.All'
theorem = 'NoFourMUBs.KernelAtlas.X.SC175.UpperPairs.edges_checked'
sha = lambda path: sha256(path.read_bytes()).hexdigest()
trusted = {'propext', 'Classical.choice', 'Quot.sound'}


def prepare():
    dest.mkdir()
    with tarfile.open(bundle) as archive:
        archive.extractall(dest, filter='data')
    manifest = json.loads((dest/'MANIFEST.json').read_bytes())
    assert manifest['target'] == target
    files = {str(p.relative_to(dest)): sha(p) for p in dest.rglob('*') if p.is_file() and p.name != 'MANIFEST.json'}
    assert manifest['source_sha256'] == files
    project = dest/'sc175-pure-edge-arithmetic'
    deps = json.loads((project/'lake-manifest.json').read_bytes())['packages']
    copy_git_deps(project, deps, (t/'sc175-pure-edge-arithmetic',))
    return project,manifest


def run(project, manifest):
    status = t/(name + '.exit')
    while not status.is_file():
        time.sleep(30)
    if status.read_text().strip() != '0':
        raise RuntimeError('The original ordered edge build ended before verification.')
    relative = Path(*target.split('.'))
    original=(t/'sc175-pure-edge-arithmetic/.lake/build/lib/lean'/relative.with_suffix('.olean'))
    built=(project/'.lake/build/lib/lean'/relative.with_suffix('.olean'))
    key='portable-all-sc175-ordered-edge-checks'
    build(key,project,[target],4)
    trace=json.loads(built.with_suffix('.trace').read_text())
    log=' '.join(x['message'] for x in trace['log'])+' '+(t/(key+'.log')).read_text()
    match=re.search(re.escape(f"'{theorem}' depends on axioms:")+r'\s*\[([^\]]+)\]',log)
    assert match and set(axioms:=re.findall(r'[\w.]+',match[1])) <= trusted
    receipt={'theorem':theorem,'target':target,'ascending_pairs':83436,'axioms':axioms,
             'original_olean_sha256':sha(original),'portable_olean_sha256':sha(built),
             'archive_sha256':sha(bundle),'source_count':len(manifest['source_sha256']),
             'mathlib':manifest['mathlib'],'lean_toolchain':manifest['lean_toolchain']}
    with (t/'portable-all-sc175-ordered-edge-checks.json').open('x') as f:
        json.dump(receipt,f,indent=2);f.write('\n')


if __name__=='__main__':
    run(*prepare())
