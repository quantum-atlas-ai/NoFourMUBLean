"""Read back the completed Tao orbit proof and bind all finite classifications."""
from hashlib import sha256
import json
from pathlib import Path
import re
import time

from continue_proofs_dec03 import t,r

project = r/'.lake/mub6-joint/work/package'
key = 'tao-orbit-kernel'
theorem = 'MUB6Joint.tao_excludes'
qname = 'QatlibOpenQuestions.OpenQuestions.MUB6'
file = Path('MUB6Joint/TaoExclusion.lean')
lib = project/'.lake/build/lib/lean'
cache = Path.home()/'.elan/toolchains/leanprover--lean4---v4.35.0/lake/cache/artifacts'
data_file=t/'finite-progress/pursuits/mub6/notes/tao-original-refinements/named-local-continuation.json'


def sha(path):
    return sha256(path.read_bytes()).hexdigest()


def read(path):
    return json.loads(path.read_bytes())


def wait():
    mark=t/(key+'.exit')
    log = t/(key+'.log')
    while not (mark.is_file() and log.is_file() and mark.stat().st_mtime_ns >= log.stat().st_mtime_ns):
        time.sleep(30)
    assert mark.read_text().strip()=='0'


def audit():
    wait()
    source=project/file
    used=read(t/'tao-final-orbit-source-preflight.json')['source_bindings']
    assert all(sha(project/path)==digest for path,digest in used.items())
    assert '∀ H, Hadamard6.IsHadamard H → IsTaoOrbit H → ¬ QuartetEdge H' in source.read_text()
    splits=read(data_file)['batches']
    assert splits[-1]['batch']==55 and splits[-1]['level']==96 and splits[-1]['stop']==261120
    assert splits[-1]['start']==splits[-2]['stop']==245760
    imported=read(project/'.lake/build/ir'/file.with_suffix('.setup.json'))['importArts']
    object_path=lib/file.with_suffix('.olean')
    trace=read(object_path.with_suffix('.trace'))
    assert not trace['synthetic'] and any(path==str(source) for path,_ in trace['inputs'])
    log=' '.join(m['message'] for m in trace['log'])
    match=re.search(re.escape(f"'{theorem}' depends on axioms:")+r'\s*\[([^\]]+)\]',log)
    assert match and set(axioms:=re.findall(r'[\w.]+',match[1]))=={'propext','Classical.choice','Quot.sound'}
    token,=[f for f in trace['outputs']['o'] if f.endswith('.olean')]
    assert sha(cache/token)==sha(object_path)
    verified={}
    for level,index in [(24,31),(48,48),(96,55)]:
        name=f'{qname}.TaoRefinedSuite.All{level}'
        batch,=[batch for batch in splits if batch['batch']==index]
        frozen,=[o for o in batch['outputs'] if o['module']==name]
        assert sha(r/Path(*name.split('.')).with_suffix('.lean'))==frozen['source_sha256']
        endpoint,=[project/p for group in imported[name] for p in group if p.endswith('.olean')]
        assert sha(endpoint)==frozen['olean_sha256']
        verified[name]=frozen
    manifest=read(project/'lake-manifest.json')
    qatlib,=[dep['rev'] for dep in manifest['packages'] if dep['name']=='Qatlib']
    assert qatlib=='4e8ad0ff0c86d3f869146d488f93ab1a3eec961f'
    receipt={'theorem': theorem,'source_sha256':sha(source),'olean_sha256':sha(object_path),
             'physically_checked_inputs':verified,'axioms':axioms,'qatlib_revision':qatlib,
             'lean_toolchain':(project/'lean-toolchain').read_text().strip(),
             'original_sources':used}
    with (t/'verified-tao-orbit-exclusion-imports.json').open('x') as f:
        json.dump(receipt,f,indent=2);f.write('\n')
    print(theorem,'audited with the exact three cumulative classifications.',flush=True)


if __name__=='__main__':
    audit()
