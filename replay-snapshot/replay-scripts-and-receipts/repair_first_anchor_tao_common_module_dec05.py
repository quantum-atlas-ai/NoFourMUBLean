"""Join certified first and Tao consumers while keeping the audited first proof imports intact."""
from pathlib import Path
import json
import re

from bind_first_installed_atlas_and_tao_dec05 import (
    digest, first, joint, module_path, obj, pkg, read, release, t, tao, tao_receipt,
    entry, theorem, seed_module, tao_module,
)
from continue_proofs_dec03 import build

mub = 'QatlibOpenQuestions.OpenQuestions.MUB6.'
support = mub+'StageCTerminalLabels'
renamed = mub+'TaoStageCTerminalLabels'
old_name = r'\bStageCTerminal\b'


def imports(p):
    return re.findall(r'^(?:public |meta )?import ([\w.]+)', p.read_text(), re.M)


def origin(module):
    return (tao/pkg if module.startswith('MUB6Joint.') else tao)/module_path(module)


def combined(module):
    return (joint if module.startswith('MUB6Joint.') else first)/module_path(module)


def clone_closure():
    todo=[tao_module]
    visited={}
    while todo:
        module=todo.pop()
        if module in visited:
            continue
        visited[module]=[x for x in imports(origin(module)) if x.startswith(('MUB6Joint.', 'QatlibOpenQuestions.'))]
        todo.extend(visited[module])
    affected={support}
    while True:
        expanded=affected | {m for m,x in visited.items() if any(n in affected for n in x)}
        if expanded==affected:
            break
        affected=expanded
    assert len(affected)==10 and not any('First' in m for m in affected), affected
    records={}
    for m in sorted(affected):
        src=origin(m)
        destination=combined(renamed if m==support else m)
        text=src.read_text()
        replacement=re.sub(old_name,'TaoStageCTerminal',text.replace(support,renamed))
        assert re.sub(r'\bTaoStageCTerminal\b','StageCTerminal',replacement.replace(renamed,support))==text
        if destination.is_file() and destination.read_text()==replacement:
            pass
        else:
            destination.parent.mkdir(parents=True,exist_ok=True)
            destination.write_text(replacement)
        if replacement!=text:
            records[m]={'destination_module':renamed if m==support else m,
                        'audited_source_sha256':digest(src),'joined_source_sha256':digest(destination)}
    return records


def inspect(root,module,decl):
    src=root/module_path(module)
    artifact=obj(root,module)
    trace=read(artifact.with_suffix('.trace'))
    assert not trace['synthetic'] and any(Path(p)==src for p,_ in trace['inputs'])
    msgs=' '.join('\n'.join(item['message'] for item in trace['log']).split())
    assert f"'{decl}' depends on axioms: [propext, Classical.choice, Quot.sound]" in msgs, decl
    return {'source_sha256':digest(src),'olean_sha256':digest(artifact),
            'trace_sha256':digest(artifact.with_suffix('.trace'))}


def restore_first_phase_import():
    source = combined(mub+'StageCLabelPair')
    old = 'import '+mub+'TaoTerminalMembership\n'
    new = old+'import '+support+'\n'
    text = source.read_text()
    if new not in text:
        assert text.count(old) == 1
        source.write_text(text.replace(old, new))
    assert 'open TaoLinearEdge TaoQuadratic StageCTerminal\n' in text
    return {'source_sha256': digest(source), 'changes': ['explicit StageCTerminal.phase import']}


if __name__=='__main__':
    prev=read(tao_receipt)
    assert prev['qatlib_revision']==release
    first_olean=obj(joint,seed_module)
    former_first=digest(first_olean)
    first_src = digest(combined(seed_module))
    compatibility=clone_closure()
    compatibility[mub+'StageCLabelPair'] = restore_first_phase_import()
    print('Separated the real Tao terminal support namespace from the previously checked first-ball declarations.',flush=True)
    (t/'first-tao-port-source-bindings-dec05.json').write_text(json.dumps(compatibility,indent=2)+'\n')
    build('global-mixed-uses-certified-initial-ball-and-tao',joint,[entry],8)
    proof=inspect(joint,entry,theorem)
    tao_proof=inspect(joint,tao_module,'MUB6Joint.tao_excludes')
    assert tao_proof['source_sha256']==prev['tao']['source_sha256']==digest(origin(tao_module))
    first_proof=inspect(joint,seed_module,'MUB6Joint.MixedFirst.greatest_from_first')
    assert first_proof['source_sha256']==first_src
    setup=read(joint/'.lake/build/ir'/module_path(entry).with_suffix('.setup.json'))['importArts']
    recorded={}
    for module in (seed_module,tao_module):
        artifact,=[joint/p for files in setup[module] for p in files if p.endswith('.olean')]
        assert digest(artifact)==digest(obj(joint,module))
        recorded[module]={'source_sha256':digest(combined(module)),'olean_sha256':digest(artifact)}
    assert recorded[seed_module]['olean_sha256']==first_proof['olean_sha256']
    payload={'qatlib_revision':release,'theorem':theorem,**proof,
             'actual_imports':recorded,'tao_rebuilt':tao_proof,'namespace_port':compatibility,
             'first_rechecked':first_proof, 'previous_first_olean_sha256':former_first,
             'axioms':['propext','Classical.choice','Quot.sound']}
    (t/'verified-global-first-anchor-with-tao.json').write_text(json.dumps(payload,indent=2)+'\n')
