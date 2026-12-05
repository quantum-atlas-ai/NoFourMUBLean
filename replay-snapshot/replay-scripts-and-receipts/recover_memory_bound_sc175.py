"""Retry native SC175 targets whose compiler explicitly exceeded its memory allowance."""
import concurrent.futures
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import time

from continue_proofs_dec03 import t,w,native,e,env,build,done,script

def memory_failure(k):
    status=t/(k+'.exit')
    if not status.is_file() or status.read_text().strip()=='0':return False
    f=t/(k+'.log')
    if not f.is_file():return False
    out=f.read_text()
    return ('memory_exception' in out or 'out of memory' in out.lower()
            or 'oom-kill' in out.lower() or 'Error: Lean exited with code 137'.lower() in out.lower())

def other_root_succeeded():
    return any(done(k) for k in ('shared-global97','fourier97-global','sparse-global97','factored-global97'))

def native_geometry():
    stages=[('factored-release-physics',['KernelAtlas.X.SC175.Subslabs.Cell00_01','KernelAtlas.X.SC175.L2Data',
        'KernelAtlas.Tangent2L','KernelAtlas.X.SC175.ColorCertificate.Released']),
        ('factored-release-dense04',['KernelAtlas.X.SC175.Subslabs.Cell00_04']),
        ('factored-release-radius',['NoFourMUBs.X.Radius0175'])]
    while not any(memory_failure(k) for k,_ in stages):
        if done(stages[-1][0]) or other_root_succeeded():return
        time.sleep(20)
    assert all(hashlib.sha256((native/rel).read_bytes()).hexdigest()==proof['after']
               for rel,proof in json.loads((t/'factored-original-row-bindings.json').read_bytes()).items())
    for k,mods in stages:
        build(k,native,mods,10)
    if not other_root_succeeded():
        script('continue-actual-radius-consumers','consume_factored_radius',w,t,e)

def shared_geometry():
    p=t/'sc175-native-shared-geometry';k='shared-slab-geometry'
    while not memory_failure(k):
        if (t/'shared-geometry-source-binding.json').is_file() or other_root_succeeded():return
        time.sleep(20)
    build(k,p,['SC175Consumer'],10)
    setup=json.loads((p/'.lake/build/ir/SC175Consumer.setup.json').read_bytes())['importArts']
    name='KernelAtlas.X.SC175.Subslabs.Cell00_04'
    imports=[p/f for fs in setup[name] for f in fs if f.endswith('.olean')]
    assert len(imports)==1
    digest=lambda x:hashlib.sha256(x.read_bytes()).hexdigest()
    num=t/'sc175-light-qa/.lake/build/lib/lean/KernelAtlas/X/SC175/Subslabs/Cell00_04.olean'
    assert digest(num)==digest(imports[0])
    obj=p/'.lake/build/lib/lean/SC175Consumer.olean'
    trace=json.loads(obj.with_suffix('.trace').read_bytes())
    assert not trace['synthetic'] and any('Continuous.covered04\' depends on axioms:' in m['message'] for m in trace['log'])
    data={'module':name,'imported_object_sha256':digest(imports[0]),'consumer_sha256':digest(obj)}
    (t/'shared-geometry-source-binding.json').write_text(json.dumps(data,indent=2)+'\n')

def signed_geometry():
    while not memory_failure('native-signature-formula') and not memory_failure('pilot-signs-actual-c1'):
        if done('pilot-signs-actual-c1') or other_root_succeeded():return
        time.sleep(20)
    data=(t/'continue_pilot_signed_consumers.py').read_text()
    for module in ('Native','MatchedCharts'):
        name='MUB6Joint.SideSigns.'+module
        assert data.count("['"+name+"'])")==1
        data=data.replace("['"+name+"'])","['"+name+"'],10)")
    f=t/'continue_checked_signed_geometry_larger.py';f.write_text(data)
    subprocess.run([sys.executable,'-Bu',str(f)],cwd=t,env=env,check=True)

with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
    jobs={pool.submit(f):f.__name__ for f in [native_geometry,shared_geometry,signed_geometry]}
    for result in concurrent.futures.as_completed(jobs):
        try:result.result()
        except Exception as ex:print('Check failed stage',jobs[result],repr(ex),flush=True)
