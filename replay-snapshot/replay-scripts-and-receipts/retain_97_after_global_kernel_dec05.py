"""Retain all 97 rows only after the local and global theorems are accepted."""
from hashlib import sha256
import json
import re
import subprocess
import time

from assemble_actual_sc175_upper_join import JOINT, NEW, put
from continue_97_after_exact_roots_dec05 import pending
from continue_proofs_dec03 import t
from retain_ordered_fourier_stage import checked_inputs, module_path, read_audit
from stage_97_with_checked_roots_dec05 import coverage, package, placement


result = t/'fourier-97-local-and-global-conditional-on-original-roots.json'
archive = NEW/'pursuits/mub6/formalization/joint'
note_name = 'pursuits/mub6/notes/fourier-97-exclusions-from-published-root-checks.json'
topology = 'MUB6Joint.MixedFourier.Checked97'
original = 'MUB6Joint.MixedFourier.SourceTube.Published'


def file_hash(path):
    return sha256(path.read_bytes()).hexdigest()


def root_lock(work):
    manifest = json.loads((work/'lake-manifest.json').read_bytes())
    version, = [p['rev'] for p in manifest['packages'] if p['name']=='Qatlib']
    return version


def git(*command):
    subprocess.run(['git',*command],cwd=NEW,check=True)


def main():
    while not result.is_file():
        time.sleep(30)
    record = json.loads(result.read_bytes())
    release = json.loads((pending/'source-bindings.json').read_bytes())
    assert record['indices']==release['original_indices']
    assert len(record['indices'])==len(set(record['indices']))==97
    files = []
    for path,digest in release['sources'].items():
        if '/Direct97' in path:
            continue
        joint = path.startswith('MUB6Joint/')
        source = (JOINT if joint else NEW)/path
        assert file_hash(source)==digest, path
        destination = (archive if joint else NEW)/path
        if joint:
            put(destination,source.read_bytes())
        files.append(str(destination.relative_to(NEW)))
    decls = {placement:[original+'.original_placement',original+'.all_exclude'],
             coverage:[topology+'.excludes_affine',topology+'.rows_at_fourier',topology+'.greatest']}
    result_record = {}
    for module,names in decls.items():
        relative = module_path(module).with_suffix('.lean')
        source = JOINT/relative
        audit = [read_audit(JOINT,module,name) for name in names]
        key = 'local' if module==placement else 'coverage'
        assert all(item['olean_sha256']==record[key]['olean_sha256'] for item in audit)
        inputs = [(dep,JOINT if dep.startswith('MUB6Joint.') else None)
                  for dep in re.findall(r'^import ((?:MUB6Joint|QatlibOpenQuestions)\.[\w.]+)$',
                                        source.read_text(),re.M)]
        bound = checked_inputs(JOINT,module,inputs)
        if module==coverage:
            assert bound[placement]==record['local']['olean_sha256']
        result_record[module]={'declarations':audit,'actual_imports':bound}
        target = archive/relative
        put(target,source.read_bytes())
        files.append(str(target.relative_to(NEW)))
    summary = {
        'qatlib_revision_for_geometry':root_lock(JOINT),
        'qatlib_revision_for_source_fit_builds':root_lock(NEW),
        'original_indices':record['indices'],
        'source_sha256': {f:file_hash(NEW/f) for f in sorted(files)},
        'verified_modules':result_record,
        'remaining_global_inputs':['Complete physical SC175 root checks',
            'Matched phase representatives', 'Other seed certificates', 'Edge ball',
            'Seed and edge boundary transfer covers', 'Separate Tao exclusion'],
    }
    put(NEW/note_name,(json.dumps(summary,indent=2)+'\n').encode())
    files.append(note_name)
    text_path = NEW/'pursuits/mub6/HANDOVER.md'
    text = text_path.read_text()
    line = '97 个原始 Fourier 包络已逐行通过 Lean 内核检查。全局图谱已核准在其 97 个原发布下标上调用对应的 SC175 局部排除。证书仍需全部 SC175 根检验、匹配相位、其余种子与边球及边界转移。该消费者还接受独立的 Tao 轨道排除。[97 行核验与实际导入](notes/fourier-97-exclusions-from-published-root-checks.json)\n\n'
    marker = 'Tao 轨道排除已在新 Qatlib 锁'
    if line not in text:
        assert text.count(marker)==1
        text_path.write_text(text.replace(marker,line+marker,1))
    files.append(str(text_path.relative_to(NEW)))
    git('diff','--check')
    subprocess.run(['env','PYTHONPATH=python',
                    str(t.parent/'oq-frame-hybrid-qml-generalization-tools/bin/python'),
                    '-B','-m','qatlib_oq.ci_static'],cwd=NEW,check=True)
    git('add','--',*files)
    git('diff','--cached','--check')
    git('commit','-m','Verify all published Fourier enclosures and their SC175 atlas entries','--',*files)


if __name__ == '__main__':
    main()
