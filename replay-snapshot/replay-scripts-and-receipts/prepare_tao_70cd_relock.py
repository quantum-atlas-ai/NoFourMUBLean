"""Set up a separate exact Tao replay driven by the branch's own public lock."""
from hashlib import sha256
from pathlib import Path
import json
import re
import shutil
import subprocess
from continue_proofs_dec03 import t, strict, build

from time import sleep

source = t / 'oq-mub6-70cd56c9'
target = source
strict = t / 'tao-current-lock-oq'
log=t/'mub6-70cd56c9-prepare.log'
status=log.with_suffix('.exit')
while not (status.is_file() and log.is_file() and status.stat().st_mtime_ns>=log.stat().st_mtime_ns):
    sleep(20)
assert status.read_text().strip()=='0', log
rel = Path('.lake/mub6-joint/work/package')
old = strict / rel
joint = target / rel
upstream_path = Path('.lake/mub6-upstream')
preflight = json.loads((t / 'tao-orbit-current-lock-preflight.json').read_bytes())
revision = '70cd56c9acc34b252bae8bc44fa8ed7329d655c2'

def digest(file):
    return sha256(file.read_bytes()).hexdigest()

def head(pkg):
    return subprocess.check_output(['git','-C',pkg,'rev-parse','HEAD'], text=True).strip()

assert (target/'AGENTS.md').is_file() and head(target).startswith('45e88c9d61')
root_manifest = json.loads((target/'lake-manifest.json').read_bytes())
root_packages = {entry['name']:entry for entry in root_manifest['packages']}
assert root_packages['Qatlib']['rev'] == revision
joint.mkdir(parents=True, exist_ok=True)
for name in ('lakefile.toml', 'lean-toolchain'):
    shutil.copy2(old/name,joint/name)
shutil.copytree(strict/upstream_path, target/upstream_path, dirs_exist_ok=True, ignore=shutil.ignore_patterns('.lake'))
for path, checksum in preflight['source_sha256'].items():
    prior, dest = (old/path,joint/path) if path.startswith('MUB6Joint/') else (strict/path,target/path)
    if not dest.is_file():
        dest.parent.mkdir(parents=True,exist_ok=True)
        shutil.copy2(prior,dest)
    assert digest(dest)==checksum,path

closure = dict(preflight['source_sha256'])
queue = ['MUB6Joint/Mixed/WithTaoCorrected.lean']
seen = set()
while queue:
    path = queue.pop()
    if path in seen:
        continue
    seen.add(path)
    prior, dest = (old/path,joint/path) if path.startswith('MUB6Joint/') else (strict/path,target/path)
    if not prior.exists():
        raise FileNotFoundError(prior)
    if not dest.exists():
        dest.parent.mkdir(parents=True,exist_ok=True)
        shutil.copy2(prior,dest)
    # Keep sources available in the new branch, and retain the exact physical Tao closure checked above.
    closure[path] = digest(dest)
    imports = re.findall(r'^(?:(?:public|meta) )?import ([\w.]+)', dest.read_text(),re.M)
    queue.extend(str(Path(*module.split('.')).with_suffix('.lean')) for module in imports
                 if module.startswith(('MUB6Joint.', 'QatlibOpenQuestions.')))
(t/'tao-70cd-global-inputs.json').write_text(json.dumps(closure,indent=2,sort_keys=True)+'\n')

manifest=json.loads((old/'lake-manifest.json').read_bytes())
for pkg in manifest['packages']:
    if pkg['name'] in root_packages:
        pkg.update(root_packages[pkg['name']])
        pkg['inherited']=True
    if pkg['type']!='git':
        continue
    package=pkg['name']
    seed=source/'.lake/packages'/package if package in root_packages else old/'.lake/packages'/package
    dest=joint/'.lake/packages'/package
    assert head(seed)==pkg['rev'],package
    if not dest.is_dir():
        dest.parent.mkdir(parents=True,exist_ok=True)
        subprocess.run(['git','clone','-q','--shared','--no-checkout',seed,dest],check=True)
        subprocess.run(['git','-C',dest,'remote','set-url','origin',pkg['url']],check=True)
        subprocess.run(['git','-C',dest,'checkout','-q','--detach',pkg['rev']],check=True)
    assert head(dest)==pkg['rev'],package
(joint/'lake-manifest.json').write_text(json.dumps(manifest,indent=1)+'\n')
print('Isolated Tao source closure now pinned to Qatlib '+revision,flush=True)
build('tao-orbit-relocked-70cd-global-consumer',joint,['MUB6Joint.Mixed.WithTaoCorrected'],4)
