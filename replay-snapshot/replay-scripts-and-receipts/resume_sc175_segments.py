"""Install genuine segmented digit identities, then run the Fourier pilot and its dependents."""
import hashlib,json,os,shutil,signal,subprocess,sys,time
from pathlib import Path
w,t,e,upstream=map(Path,sys.argv[1:5]); project=w/'.lake/mub6-joint/work/package'
source=w/'.lake/mub6-upstream/kernel_atlas/lean/KernelAtlas/X/SC175'
objects=w/'.lake/mub6-upstream/.lake/build/lib/lean/KernelAtlas/X/SC175/Subslabs'
original=t/'sc175-concat/KernelAtlas/X/SC175';emit=t/'sc175-segmented';generated=emit/'KernelAtlas/X/SC175'
def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()
def wait_exit(key):
    path=t/(key+'.exit')
    while not path.is_file():time.sleep(6)
    return int(path.read_text())
def checked(cell):
    path=objects/(cell+'.olean');trace=path.with_suffix('.trace')
    return path.is_file() and path.stat().st_size and trace.is_file() and not json.loads(trace.read_bytes())['synthetic']
env=dict(os.environ,TMPDIR=str(t),XDG_RUNTIME_DIR='/run/user/1002',DBUS_SESSION_BUS_ADDRESS='unix:path=/run/user/1002/bus',QATLIB_POOL_WAIT_TIMEOUT='172800')
def build(key,modules):
    assert not (t/(key+'.exit')).exists(),key
    with (t/(key+'.log')).open('w') as f:
        ret=subprocess.call([str(e),'--project','.','run','--no-prepare','--allow-local-heavy','--jobs','1','--lean-threads','1','--memory-budget','8GiB','--module-timeout','43200','--stage-timeout','604800','--','lake','build',*modules],cwd=project,env=env,stdout=f,stderr=subprocess.STDOUT)
    (t/(key+'.exit')).write_text(str(ret)+'\n'); print(key,ret,flush=True)
    return ret
assert wait_exit('packed-segments-cell03')==0
assert "Replay00_03.original' depends on axioms: [propext]" in (t/'packed-segments-cell03.log').read_text()
manifest=json.loads((t/'sc175-concat-fingerprints.json').read_bytes())
with (t/'sc175-segmented-generation.log').open('w') as f:
    subprocess.run([sys.executable,'-B',str(t/'partition_packed.py'),str(t/'sc175-concat'),str(t/'sc175-partitions'),str(emit),str(upstream),*sorted(manifest)],check=True,stdout=f)
pilot=t/'packed-qa/KernelAtlas/X/SC175';cert='HintData/Cell00_03.lean';prefix='HintParts/Cell00_03'
for p in [pilot/cert,*(pilot/prefix).glob('*.lean')]:assert p.read_bytes()==(generated/p.relative_to(pilot)).read_bytes()
print('Regenerated and matched all of the pilot modules',flush=True)
first=wait_exit('sc175-bounded-cell03'); print('Original v2 pilot exit',first,flush=True)
for name,digests in manifest.items():
    if checked(name):continue
    data=Path('HintData')/(name+'.lean'); phys=Path('Subslabs')/(name+'.lean'); gen=generated/data
    assert sha(original/data)==digests[0] and sha(source/phys)==digests[1] and (source/data).read_bytes() in [(original/data).read_bytes(),gen.read_bytes()]
    shutil.copytree(generated/'HintParts'/name,source/'HintParts'/name,dirs_exist_ok=True)
    shutil.copy2(gen,source/data)
index={str(p.relative_to(generated)):sha(p) for p in sorted(generated.rglob('*.lean'))}
(t/'sc175-segmented-fingerprints.json').write_text(json.dumps(index,indent=2)+'\n')
print('Staged checked proof layout for',len(manifest),'dense cells,',len(index),'source fingerprints',flush=True)
# Release the real slot consumer as soon as it has independently passed. The physical pilot follows in the same warm worktree.
chart=build('fixed-group00-interface-pass3',['MUB6Joint.Mixed.Group00Coverage'])
if not checked('Cell00_03'):
    build('sc175-segmented-cell03',['KernelAtlas.X.SC175.Subslabs.Cell00_03'])
cells=[f'Cell{x:02}_{y:02}' for x in range(12) for y in range(12)]
order=[c for c in cells if c not in manifest]
if checked('Cell00_03'):order += [c for c in cells if c in manifest]
for k in range(0,len(order),8):
    batch=[n for n in order[k:k+8] if not checked(n)]
    if batch:build('sc175-certified-cells-'+batch[0],['KernelAtlas.X.SC175.Subslabs.'+c for c in batch])
missing=[c for c in cells if not checked(c)]
if missing:raise RuntimeError('unverified SC175 cells: '+', '.join(missing))
sys.exit(build('sc175-bounded-all',['MUB6Joint.Mixed.FourierGroup00']))
