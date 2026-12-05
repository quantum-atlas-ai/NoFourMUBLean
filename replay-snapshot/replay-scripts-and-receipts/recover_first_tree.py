"""Keep successful proof objects; split the remaining dense bins at all recorded child boundaries."""
import hashlib,json,os,re,shutil,signal,subprocess,sys,time
from pathlib import Path
q,w,t,e=map(Path,sys.argv[1:5])
project=q/'.lake/mub6-joint/work/package'
rel=Path('MUB6Joint/Seed0Native')
before,after=t/'seed0-reviewed',t/'seed0-short'
oldlog=t/'first-seed-complete-tree.log'
assert int((t/'seed0-short.exit').read_text())==0
assert len(list(after.glob('Slab*.lean')))==144
for f in after.glob('native-*.json'):
    assert f.read_bytes()==(before/f.name).read_bytes()
assert (after/'Whole.lean').read_bytes()==(before/'Whole.lean').read_bytes()
# Every already completed declaration stays in its checked layout.
owner=Path('/proc/1879679'); sig=owner/'cmdline'
if sig.exists() and b'MUB6Joint.Seed0Native.Whole' in sig.read_bytes():
    scope=next(Path('/sys/fs/cgroup/user.slice/user-1002.slice/user@1002.service/qatlib.slice/qatlib-lean.slice').glob('*-1879679-*.scope'))
    current=None
    for n in (scope/'cgroup.procs').read_text().split():
        p=Path('/proc')/n
        try:
            args=(p/'cmdline').read_bytes().split(b'\0')
            if args[0].endswith(b'/lean') and any(a.endswith(b'.lean') and b'/Seed0Native/' in a for a in args):current=p;break
        except FileNotFoundError:pass
    while current and current.exists() and sig.exists():time.sleep(3)
    if sig.exists() and b'MUB6Joint.Seed0Native.Whole' in sig.read_bytes():os.kill(1879679,signal.SIGTERM)
while sig.exists() and b'MUB6Joint.Seed0Native.Whole' in sig.read_bytes(): time.sleep(3)
for k in range(60):
    if (t/'first-seed-complete-tree.exit').exists():break
    time.sleep(1)
if (t/'first-seed-complete-tree.exit').is_file():
    (t/'first-seed-complete-tree.exit').rename(t/'first-tree-original-layout.exit')
logs='\n'.join([oldlog.read_text(),(t/'sc175-cell-and-seed0-composed.log').read_text()])
good=set(re.findall(r"'MUB6Joint\.Seed0Native\.(Slab\d+_\d+)\.checked' depends on axioms: \[(?:propext, )?(?:Classical.choice, )?Quot.sound\]",logs))
bad=set(re.findall(r"^error: MUB6Joint/Seed0Native/(Slab\d+_\d+)\.lean:",oldlog.read_text(),re.M))
assert good.isdisjoint(bad)
prev=set()
for f in after.glob('Slab*.lean'):
    current=project/rel/f.name
    assert current.read_bytes() in [(before/f.name).read_bytes(),f.read_bytes()]
    if f.stem in good:
        assert current.read_bytes()==(before/f.name).read_bytes()
    elif current.read_bytes()!=f.read_bytes():
        shutil.copy2(f,current);prev.add(f.stem)
assert not (bad-prev)
print('retained',sorted(good),'repaired',sorted(bad),'changed',len(prev),flush=True)
env=dict(os.environ,TMPDIR=str(t),XDG_RUNTIME_DIR='/run/user/1002',DBUS_SESSION_BUS_ADDRESS='unix:path=/run/user/1002/bus',QATLIB_POOL_WAIT_TIMEOUT='172800')
def build(key,names):
    with (t/(key+'.log')).open('w') as out:
        rc=subprocess.call([str(e),'--project','.','run','--no-prepare','--allow-local-heavy','--jobs','1','--lean-threads','1','--memory-budget','8GiB','--module-timeout','21600','--stage-timeout','604800','--','lake','build',*['MUB6Joint.Seed0Native.'+x for x in names]],cwd=project,env=env,stdout=out,stderr=subprocess.STDOUT)
    (t/(key+'.exit')).write_text(str(rc)+'\n')
    return rc
pending=sorted(bad)
for i in range(12):
    names=[f'Slab{i:02}_{j:02}' for j in range(12) if f'Slab{i:02}_{j:02}' not in good and f'Slab{i:02}_{j:02}' not in bad]
    pending.extend(names)
for start in range(0,len(pending),4):
    subset=pending[start:start+4];key='first-short-'+subset[0]
    rc=build(key,subset)
    print(key,rc,flush=True)
    if rc:continue
rc=build('first-seed-complete-tree',['Whole'])
sys.exit(rc)
