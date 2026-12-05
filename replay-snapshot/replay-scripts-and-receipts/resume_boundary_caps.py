"""Retain the original directions-only certificate schedule in the local finite worktree after its Tao replay."""
import bisect,gzip,hashlib,json,os,re,shutil,subprocess,sys,time
from pathlib import Path
w,r,t,e=map(Path,sys.argv[1:5]);notes=w/'pursuits/mub6/notes';exp=w/'pursuits/mub6/experiments'
sys.path.insert(0,str(exp))
from assemble_phase_atlas_polar import inspect
from export_seed_atlas_polar_shards import BASE
pin='44efd655b69eaa46b728ceba5eac488ddf483f9d'
for f in ['export_seed_atlas_polar_shards.py','assemble_phase_atlas_polar.py','check_seed_atlas_polar_neighbors.py','cover_seed_atlas_spheres.py']:
 rel=Path('pursuits/mub6/experiments')/f
 assert (w/rel).read_bytes()==subprocess.check_output(['git','-C',str(w),'show',pin+':'+str(rel)])
inv=notes/'phase-atlas-polar-lean-inputs.json.gz';source=json.loads((notes/'phase-atlas-polar-resume.json').read_bytes())
assert hashlib.sha256(inv.read_bytes()).hexdigest()==source['inventory_sha256']
expected=json.load(gzip.open(inv))['records'];repo=r/'QatlibOpenQuestions/OpenQuestions/MUB6/PolarAtlasBatch';qa=t/'polar-staged-all';qa.mkdir(exist_ok=True)
prev=set()
for f in (notes/'phase-atlas-polar-kernel').glob('*.json.gz'):
 doc=json.load(gzip.open(f));assert doc['input_inventory_sha256']==source['inventory_sha256']
 for key,entry in doc['records'].items():
    assert entry['input']==expected[key] and '.sphereCovered' in ' '.join(entry['theorem_output'])
    prev.add(key)
prev|={f'Seed{j:04}' for j in source['local_indices']};assert len(prev)==854
keys=[f'Seed{i:04}' for i in range(1210,1260)]
first=t/'polar-local-24'
assert all(inspect(first/k)==expected[k] for k in keys)
(t/'polar-inputs-local24.json').write_text(json.dumps({k:expected[k] for k in keys},indent=2)+'\n')
print('Reconciled 854 historical spheres and 50 exact source inputs for local batch 24',flush=True)
while not (t/'tao-orbit-kernel.exit').is_file():time.sleep(40)
env=dict(os.environ,TMPDIR=str(t),XDG_RUNTIME_DIR='/run/user/1002',DBUS_SESSION_BUS_ADDRESS='unix:path=/run/user/1002/bus',QATLIB_POOL_WAIT_TIMEOUT='172800')
geo=json.load(gzip.open(notes/'phase-atlas-polar-neighbor-check.json.gz'))['records'];prefix=[0]
for i in range(2775):prefix.append(prefix[-1]+geo[f'seed-{i:04}']['vertices'])
def build(name,targets):
 with (t/(name+'.log')).open('w') as out:
    result=subprocess.call([str(e),'--project','.','run','--no-prepare','--allow-local-heavy','--jobs','1','--lean-threads','1','--memory-budget','2GiB','--local-pool-cpu','4','--local-pool-mib','24576','--module-timeout','7200','--stage-timeout','604800','--','lake','build',*targets],cwd=r,env=env,stdout=out,stderr=subprocess.STDOUT)
 (t/(name+'.exit')).write_text(str(result)+'\n');return result
plan=[*range(24,65),*range(3,24),0,1,2]
for batch in plan:
 key=f'polar-local-batch{batch:02}';stored=t/(key+'-receipt.json')
 if stored.exists():continue
 a,b=([bisect.bisect_left(prefix,(prefix[-1]*j+63)//64) for j in [batch,batch+1]] if batch<64 else (0,0))
 tags=[f'Seed{i:04}' for i in range(a,b)] if batch<64 else ['Edge0000'];assert tags
 staged_root=first if batch==24 else qa
 missing=[tag for tag in tags if not (staged_root/tag).is_dir()]
 if missing:
    if batch==64:
        intervals=[(0,0,['--with-edge'])]
    else:
        indices=[int(tag[4:]) for tag in missing];intervals=[]
        lo=hi=indices[0]
        for index in indices[1:]:
            if index==hi+1:hi=index
            else:intervals.append((lo,hi+1,[]));lo=hi=index
        intervals.append((lo,hi+1,[]))
    for lo,hi,extra in intervals:
        subprocess.run([sys.executable,'-B',str(exp/'export_seed_atlas_polar_shards.py'),str(staged_root),'--start',str(lo),'--stop',str(hi),*extra],env=env,cwd=w,check=True,stdout=subprocess.DEVNULL)
 for tag in tags:
    staged=staged_root/tag
    assert inspect(staged)==expected[tag]
    dest=repo/tag
    if dest.is_dir():assert inspect(dest)==expected[tag]
    else:shutil.copytree(staged,dest)
 # Complete batches in the historical schedule so that the final local consumer can import every result.
 targets=[BASE+'.PolarAtlasBatch.'+tag+'.Result' for tag in tags]
 if build(key,targets):sys.exit(1)
 verified={}
 for tag in tags:
    obj=r/'.lake/build/lib/lean/QatlibOpenQuestions/OpenQuestions/MUB6/PolarAtlasBatch'/tag/'Result.olean';trace=json.loads(obj.with_suffix('.trace').read_bytes())
    msg=' '.join(v['message'] for v in trace['log'])
    decl='QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.'+tag+'.sphereCovered'
    audit=re.search("'"+re.escape(decl)+r"' depends on axioms: \[([^\]]*)\]",msg,re.S)
    assert audit and set(ax.strip() for ax in audit[1].split(','))<={'propext','Classical.choice','Quot.sound'} and not trace['synthetic']
    verified[tag]={'input':expected[tag],'olean_sha256':hashlib.sha256(obj.read_bytes()).hexdigest()}
 stored.write_text(json.dumps(verified,indent=2)+'\n');print('verified',batch,len(tags),flush=True)
receipt=t/'polar-all-generated.json.gz'
subprocess.run([sys.executable,'-B',str(exp/'assemble_phase_atlas_polar.py'),str(repo),'--receipt',str(receipt),'--assemble'],env=env,cwd=w,check=True)
assert receipt.read_bytes()==inv.read_bytes()
sys.exit(build('all-boundary-spheres',[BASE+'.PolarAtlasBatch.AllBoundaryCaps']))
