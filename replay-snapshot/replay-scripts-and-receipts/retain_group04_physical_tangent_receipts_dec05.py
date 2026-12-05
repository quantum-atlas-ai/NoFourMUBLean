"""Retain the completed physical tangent proofs for the four released Group04 centers."""
from hashlib import sha256
from pathlib import Path
import json
import re
import shutil

from continue_proofs_dec03 import t

pkg = t / 'group00-geometry-qa'
repo = t.parent / 'mub6-fourier-sc175-20261204'
pursuit = repo / 'pursuits/mub6'
project = pursuit / 'formalization/joint'
prefix = 'MUB6Joint.PilotBox.'
whitelist = ('propext','Classical.choice','Quot.sound')
physical = json.loads((pursuit/'notes/fourier-group04-center-rectangle-kernel.json').read_bytes())['records']
log_path = t/'published-fourier-group04-checked-physical-tangent-controls.log'
path = pursuit/'notes/fourier-group04-physical-tangent-kernel.json'


def sha(p):
    return sha256(p.read_bytes()).hexdigest()


def rel(name, extension):
    return Path(*name.split('.')).with_suffix(extension)


def source(name):
    return pkg/rel(name,'.lean')


def artifact(name, extension):
    return pkg/'.lake/build/lib/lean'/rel(name, extension)


def get_artifacts(name):
    p = pkg/'.lake/build/ir'/rel(name,'.setup.json')
    s = json.loads(p.read_bytes())
    assert s['name']==name
    return s['importArts']


def readback(name, log, fields):
    s, a, tp = source(name), artifact(name,'.olean'), artifact(name,'.trace')
    trace = json.loads(tp.read_bytes())
    assert not trace['synthetic'] and any(Path(p)==s for p,_ in trace['inputs'])
    printed = ' '.join(' '.join(i['message'].split()) for i in trace['log'])
    for field in fields:
        assert f"'{name}.{field}' depends on axioms: [{', '.join(whitelist)}]" in printed
        assert f"'{name}.{field}' depends on axioms: [{', '.join(whitelist)}]" in log
    return {'source_sha256':sha(s),'olean_sha256':sha(a),'trace_sha256':sha(tp),
            'audited_theorems':[name+'.'+f for f in fields],'axioms':list(whitelist)}


def import_hash(loaded, name):
    item = pkg/loaded[name][0][0]
    return {'source_sha256':sha(source(name)),'olean_sha256':sha(item)}


def save(index, log):
    ctrl, calc = (prefix + tag + str(index) for tag in ('TangentControl','TangentArithmetic'))
    ctrldata = readback(ctrl, log, ('correction','phase_norm','projection','tangent_residual'))
    calcdata = readback(calc, log, ())
    predicate = 'physical_defect'
    assert f'``{predicate}' in source(calc).read_text() and 'Lean.collectAxioms' in source(calc).read_text()
    assert f'Built {calc} ' in log
    calcdata['audited_theorems'] = [prefix+f'TangentArithmetic.Seed{index}.{predicate}']
    calcdata['audit'] = 'Whitelist checked in the source during elaboration.'
    controlled = get_artifacts(ctrl)
    ctrldata['imports'] = {calc: import_hash(controlled, calc)}
    assert ctrldata['imports'][calc]['olean_sha256']==calcdata['olean_sha256']
    center = prefix+f'PublishedCenters.Seed{index}'
    enclosure = 'QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group04'
    calcdata['imports'] = {m: import_hash(get_artifacts(calc), m) for m in (center,enclosure)}
    assert calcdata['imports'][center]['source_sha256']==physical[str(index)]['source_sha256']
    assert calcdata['imports'][center]['olean_sha256']==physical[str(index)]['olean_sha256']
    for name in (calc,ctrl):
        dest = project/rel(name,'.lean')
        if dest.is_file():
            assert sha(dest)==sha(source(name))
        else:
            shutil.copyfile(source(name),dest)
    return {'arithmetic':calcdata,'physical_bounds':ctrldata}


if __name__=='__main__':
    log = ' '.join(log_path.read_text().split())
    if path.is_file():
        payload = json.loads(path.read_bytes())
    else:
        manifest = json.loads((pkg/'lake-manifest.json').read_bytes())
        payload = {'scope':'The original Group04 chart tangent and frozen normal defect on the certified physical center rectangle.',
                   'lean_toolchain':(pkg/'lean-toolchain').read_text().strip(),
                   'mathlib_revision':next(item['rev'] for item in manifest['packages'] if item['name']=='mathlib'),
                   'records':{}}
    for index in (2681,2683,2685,2687):
        if f'Built {prefix}TangentControl{index} ' not in log:
            continue
        result = save(index,log)
        previous = payload['records'].get(str(index))
        assert previous is None or previous==result
        payload['records'][str(index)]=result
    assert payload['records']
    path.write_text(json.dumps(payload,indent=2)+'\n')
    print('Retained',list(payload['records']))
