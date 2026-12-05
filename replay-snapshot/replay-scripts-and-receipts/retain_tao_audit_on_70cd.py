"""Read back the actual Tao proof object loaded under the new Qatlib lock."""
import json
from pathlib import Path
import re
from time import sleep

from bind_current_first_ball_and_tao import admitted, digest, module_path, obj, pkg, read, tao_receipt
from continue_proofs_dec03 import t

job = 'tao-70cd-audit-of-actual-imported-orbit-proof'
oq = t/'oq-mub6-70cd56c9'
project = oq/pkg
module = 'MUB6Joint.TaoAudit70'
dependency = 'MUB6Joint.TaoExclusion'
theorem = 'MUB6Joint.tao_excludes_at_lock'
revision = '70cd56c9acc34b252bae8bc44fa8ed7329d655c2'


def main():
    while not admitted(job):
        sleep(30)
    for path in (project, oq):
        actual, = [d['rev'] for d in read(path/'lake-manifest.json')['packages'] if d['name']=='Qatlib']
        assert actual == revision
    old = read(tao_receipt)['tao']
    src = project/module_path(module)
    artifact = obj(project,module)
    trace_path = artifact.with_suffix('.trace')
    trace = read(trace_path)
    assert not trace['synthetic'] and any(Path(p)==src for p,_ in trace['inputs'])
    audit = re.sub(r'\s+', ' ', '\n'.join(line['message'] for line in trace['log']))
    assert f"'{theorem}' depends on axioms: [propext, Classical.choice, Quot.sound]" in audit
    setup = read(project/'.lake/build/ir'/module_path(module).with_suffix('.setup.json'))['importArts']
    imported, = [project/p for group in setup[dependency] for p in group if p.endswith('.olean')]
    exact = {'module': dependency, 'source_sha256': digest(project/module_path(dependency)),
             'olean_sha256': digest(imported)}
    assert exact['source_sha256'] == old['source_sha256']
    assert exact['olean_sha256'] == old['olean_sha256']
    report = {'qatlib_revision': revision, 'theorem': theorem,
              'source_sha256': digest(src), 'olean_sha256': digest(artifact),
              'trace_sha256': digest(trace_path), 'actual_import': exact,
              'verified_previous_classifier_imports': read(tao_receipt)['tao_classifier_imports'],
              'axioms': ['propext','Classical.choice','Quot.sound']}
    (t/'verified-tao-exclusion-on-70cd56c9.json').write_text(json.dumps(report,indent=2)+'\n')


if __name__ == '__main__':
    main()
