"""Retain the physical linear estimates on the original completed center matrices."""
from hashlib import sha256
from pathlib import Path
import json
import shutil

from continue_proofs_dec03 import t

pkg = t/'group00-geometry-qa'
pursuit = t.parent/'mub6-fourier-sc175-20261204/pursuits/mub6'
archive = pursuit/'formalization/joint'
scope = 'MUB6Joint.PilotBox.'
centers = scope+'PublishedCenters.'
axes = ['propext','Classical.choice','Quot.sound']
base = pursuit/'notes/fourier-group04-physical-tangent-kernel.json'
bound = pursuit/'notes/fourier-group04-center-linear-kernel.json'


def sha(p):
    return sha256(p.read_bytes()).hexdigest()


def read(p):
    return json.loads(p.read_bytes())


def verify(i, name, baseline):
    log = t/(name+'.log')
    marker = t/(name+'.exit')
    if not marker.is_file() or marker.read_text().strip() != '0' or marker.stat().st_mtime_ns < log.stat().st_mtime_ns:
        return None
    module = centers+f'Linear{i}'
    theorem = centers+f'Seed{i}.center_gram_linear'
    rel=Path(*module.split('.'))
    src=pkg/rel.with_suffix('.lean')
    obj=pkg/'.lake/build/lib/lean'/rel.with_suffix('.olean')
    trace=obj.with_suffix('.trace')
    event=read(trace)
    assert not event['synthetic'] and any(Path(name)==src for name,_ in event['inputs'])
    line=' '.join(' '.join(x['message'].split()) for x in event['log'])
    assert f"'{theorem}' depends on axioms: [{', '.join(axes)}]" in line
    env=read(pkg/'.lake/build/ir'/rel.with_suffix('.setup.json'))
    assert env['name']==module
    imports={}
    for k in (centers+f'Seed{i}', scope+f'TangentControl{i}', scope+f'TangentArithmetic{i}'):
        imports[k]=sha(pkg/env['importArts'][k][0][0])
    assert imports[scope+f'TangentControl{i}']==baseline['physical_bounds']['olean_sha256']
    assert imports[scope+f'TangentArithmetic{i}']==baseline['arithmetic']['olean_sha256']
    assert imports[centers+f'Seed{i}']==baseline['arithmetic']['imports'][centers+f'Seed{i}']['olean_sha256']
    dest=archive/rel.with_suffix('.lean')
    if dest.exists():
        assert sha(dest)==sha(src)
    else:
        shutil.copyfile(src,dest)
    return {'theorem':theorem,'source_sha256':sha(src),'trace_sha256':sha(trace),'olean_sha256':sha(obj),
            'axioms':axes,'actual_oleans':imports}


if __name__=='__main__':
    direct=read(base)
    payload={'scope':'The same original center matrix satisfies both the projected tangent residual bound 1/65536 and normal left-inverse defect 1/2048.',
             'lean_toolchain':direct['lean_toolchain'],'mathlib_revision':direct['mathlib_revision'],
             'records':{}}
    for i in (2681,2683,2685,2687):
        job=('fourier-2681-center-gram-linear-bounds-on-published-sides' if i==2681
             else 'fourier-group04-center-gram-linear-bounds-on-published-sides')
        result=verify(i, job, direct['records'][str(i)])
        if result:
            payload['records'][str(i)]=result
    assert payload['records']
    bound.write_text(json.dumps(payload,indent=2)+'\n')
    print('Retained',list(payload['records']))
