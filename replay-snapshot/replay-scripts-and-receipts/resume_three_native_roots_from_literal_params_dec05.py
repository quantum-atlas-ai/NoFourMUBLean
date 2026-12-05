"""Apply the original continuous cover to three already audited native checks."""
from hashlib import sha256
import json
from pathlib import Path
import re

from assemble_actual_sc175_upper_join import put
from bind_original_native_sc175_three_dec05 import body, digest, index, local_source, owner, parent, project, root_inputs
from continue_proofs_dec03 import build, t


kernel_module = 'NativeRecoveredLiteral'
param_source = t/'native-three-interval-proof-alternative'
original = 'NoFourMUBs.KernelAtlas.X.SC175.AuditCover'
namespace = 'NoFourMUBs.KernelAtlas.X.SC175.NativeRecoveredLiteral'
job = 'sc175-three-native-roots-at-bars-with-literal-parameters'
source_rel = parent/(kernel_module+'.lean')
names = (
    ('NativeAtBars','NativeAtBarsFromLiterals'),
    ('NativeBoundParams','NativeBoundParams'),
    ('NativeLiteralParams','NativeLiteralParams'),
)
standard = ['propext','Classical.choice','Quot.sound']


def stage():
    records = root_inputs()
    for src, dest in names:
        put(local_source(parent/(dest+'.lean')),(param_source/(src+'.lean')).read_bytes())
    declaration = body(records).replace(
        'import SC175Consumer.WindowAtPublished', f'import {owner}.NativeAtBarsFromLiterals'
    ).replace('namespace '+original,'namespace '+namespace).replace('end '+original,'end '+namespace)
    word = '  window_at_bars (recovered.get i)'
    assert declaration.count(word)==1
    declaration = declaration.replace(word,'  AuditCover.window_at_bars (recovered.get i)',1)
    put(local_source(source_rel),declaration.encode())
    return records


def audit(records):
    artifact = project/'.lake/build/lib/lean'/source_rel.with_suffix('.olean')
    trace = artifact.with_suffix('.trace')
    receipt = json.loads(trace.read_bytes())
    assert not receipt['synthetic']
    assert any(p==str(local_source(source_rel)) for p,_ in receipt['inputs'])
    text = ' '.join('\n'.join(m['message'] for m in receipt['log']).split())
    thm = namespace+'.recovered_at_bars'
    assert f"'{thm}' depends on axioms: [{', '.join(standard)}]" in text
    imports = json.loads((project/'.lake/build/ir'/source_rel.with_suffix('.setup.json')).read_bytes())['importArts']
    actual_roots = {}
    for cell, record in records.values():
        key = owner+'.Subslabs.'+cell
        obj, = [project/q for art in imports[key] for q in art if q.endswith('.olean')]
        assert digest(obj)==record['olean_sha256'], cell
        actual_roots[cell] = {'olean_sha256':digest(obj),'source_sha256':record['source_sha256'],
                              'words':record['words']}
    payload = {'theorem':thm,'axioms':standard,'source_sha256':digest(local_source(source_rel)),
               'olean_sha256':digest(artifact),'trace_sha256':digest(trace),'roots':actual_roots,
               'index_sha256':digest(index)}
    put(t/'sc175-three-native-windows-at-bars-via-literal-parameters.json',
        (json.dumps(payload,indent=2)+'\n').encode())


if __name__ == '__main__':
    data = stage()
    build(job,project,[owner+'.'+kernel_module],12)
    audit(data)
