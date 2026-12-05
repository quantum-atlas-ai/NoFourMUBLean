from pathlib import Path
import hashlib,os,re,shutil,subprocess,sys,json
w,q,t,e=map(Path,sys.argv[1:5])
proj=w/'.lake/mub6-joint/work/package'
qr=q/'.lake/mub6-joint/work/package'
ns=Path('MUB6Joint/Mixed')
for name in ['FourierRows','SourceRow','Group00Charts','Group00Coverage','SeedAnchor']:
    src=t/(name+'.lean')
    for where in [proj,qr]:
        dst=where/ns/src.name
        if not dst.exists() or dst.read_bytes()!=src.read_bytes():shutil.copy2(src,dst)
for rel in ['FourierChart.lean','ChartRows/Group00.lean']:
    src=qr/ns/rel;dest=proj/ns/rel
    dest.parent.mkdir(exist_ok=True)
    if not dest.exists() or dest.read_bytes()!=src.read_bytes():shutil.copy2(src,dest)
base=w/'.lake/mub6-upstream/kernel_atlas/lean/KernelAtlas/X/SC175'
original=t/'fresh-sc175/kernel_atlas/lean/KernelAtlas/X/SC175/Subslabs'
passed=w/'.lake/mub6-upstream/.lake/build/lib/lean/KernelAtlas/X/SC175/Subslabs'
assert len(list(passed.glob('*.olean')))>=4
helper=t/'sc175-scoped/ReplaySteps.lean'
shutil.copy2(helper,base/helper.name)
# Keep established proof objects. Reduce the dense cells with their exact original suffix boundaries.
for name in ['Cell00_03','Cell00_04','Cell00_05','Cell00_06','Cell00_07']:
    f=(base/'Subslabs'/name).with_suffix('.lean')
    assert not (passed/(name+'.olean')).exists()
    ref=original/f.name; record=json.loads((t/'sc175-partitions'/(name+'.json')).read_bytes())
    src=(t/'sc175-scoped/Subslabs'/f.name).read_text()
    text=ref.read_text()
    decl=next(v for v in text.splitlines() if v.startswith('noncomputable def hs_'))
    statement=next(v.split(' := by decide +kernel')[0] for v in text.splitlines() if v.startswith('theorem sub2_'))
    assert decl in src and statement+' := by' in src
    assert f.read_text()==text or f.read_text()==src
    f.write_text(src)
env=dict(os.environ,TMPDIR=str(t),XDG_RUNTIME_DIR='/run/user/1002',DBUS_SESSION_BUS_ADDRESS='unix:path=/run/user/1002/bus',QATLIB_POOL_WAIT_TIMEOUT='86400')
def run(name,modules):
    with (t/(name+'.log')).open('w') as out:
        code=subprocess.call([str(e),'--project','.','run','--no-prepare','--allow-local-heavy','--jobs','1','--lean-threads','1','--memory-budget','12GiB','--module-timeout','21600','--stage-timeout','604800','--','lake','build',*modules],cwd=proj,env=env,stdout=out,stderr=subprocess.STDOUT)
    (t/(name+'.exit')).write_text(str(code)+'\n')
    return code
# A separate status for the source-slot consumer and the physical split, even if one needs another fix.
run('fixed-group00-interface',['MUB6Joint.Mixed.Group00Coverage'])
run('sc175-bounded-cell03',['KernelAtlas.X.SC175.Subslabs.Cell00_03'])
