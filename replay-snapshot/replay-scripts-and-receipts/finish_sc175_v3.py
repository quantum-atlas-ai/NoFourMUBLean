"""Resume the physical SC175 checks, then build the certificate consuming the original four enclosures."""
import json,os,subprocess,sys,time
from pathlib import Path
w,t,e=map(Path,sys.argv[1:4])
project=w/'.lake/mub6-joint/work/package'
art=w/'.lake/mub6-upstream/.lake/build/lib/lean/KernelAtlas/X/SC175/Subslabs'
env=dict(os.environ,TMPDIR=str(t),XDG_RUNTIME_DIR='/run/user/1002',DBUS_SESSION_BUS_ADDRESS='unix:path=/run/user/1002/bus',QATLIB_POOL_WAIT_TIMEOUT='172800')
def build(key,modules):
    log=t/(key+'.log')
    with log.open('w') as f:
        result=subprocess.run([str(e),'--project','.','run','--no-prepare','--allow-local-heavy','--jobs','1','--lean-threads','1','--memory-budget','12GiB','--module-timeout','86400','--stage-timeout','604800','--','lake','build',*modules],cwd=project,env=env,stdout=f,stderr=subprocess.STDOUT)
    (t/(key+'.exit')).write_text(str(result.returncode)+'\n')
    print(key,result.returncode,flush=True)
    return result.returncode
for name in ['stage-sc-bounded','sc175-bounded-cell03']:
    while not (t/(name+'.exit')).is_file():time.sleep(20)
assert int((t/'stage-sc-bounded.exit').read_bytes())==0
def checked(cell):
    path=art/(cell+'.olean')
    return path.is_file() and path.stat().st_size>0 and path.with_suffix('.trace').is_file() and not json.loads(path.with_suffix('.trace').read_bytes())['synthetic']
allcells=[f'Cell{a:02}_{b:02}' for a in range(12) for b in range(12)]
dense=json.loads((t/'sc175-short-fingerprints.json').read_bytes())
def run_cells(name,cells,size):
    for i in range(0,len(cells),size):
        subset=[c for c in cells[i:i+size] if not checked(c)]
        if subset:
            build(name+'-'+subset[0],['KernelAtlas.X.SC175.Subslabs.'+c for c in subset])
build('fixed-group00-interface-pass3',['MUB6Joint.Mixed.Group00Coverage'])
run_cells('sc175-small',[c for c in allcells if c not in dense],12)
if int((t/'sc175-bounded-cell03.exit').read_bytes())!=0:
    print('The bounded pilot needs repair before expanding the dense cells.',flush=True);sys.exit(1)
run_cells('sc175-dense',[c for c in allcells if c in dense],8)
if not all(checked(c) for c in allcells):
    raise RuntimeError('unproved SC175 cells: '+', '.join(c for c in allcells if not checked(c)))
sys.exit(build('sc175-bounded-all',['MUB6Joint.Mixed.FourierGroup00']))
