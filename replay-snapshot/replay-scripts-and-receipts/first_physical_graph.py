"""Consume all 274170 original pair decisions and the source coloring independently of the first bin tree."""
from pathlib import Path
import fcntl,hashlib,json,os,re,shutil,subprocess,sys,time
w,r,t,e=map(Path,sys.argv[1:5]);key='first-complete-physical-graph';marker=t/'first-graph034-resumed.exit'
while not marker.exists():time.sleep(8)
assert marker.read_text().strip()=='0'
guard=(t/'first-physical-graph-delivery.lock').open('a')
fcntl.flock(guard,fcntl.LOCK_EX)
previous=w/'pursuits/mub6/notes/seed0-physical-graph.json'
if previous.is_file():
 info=json.loads(previous.read_bytes())
 assert info['physical_pairs']==274170 and info['labels']==741
 obj=r/'.lake/build/lib/lean/QatlibOpenQuestions/OpenQuestions/MUB6/Seed0SourceLabelObstruction.olean'
 assert hashlib.sha256(obj.read_bytes()).hexdigest()==info['object_sha256']
 assert (t/(key+'.exit')).read_text().strip()=='0'
 sys.exit(0)
name='QatlibOpenQuestions.OpenQuestions.MUB6.Seed0SourceLabelObstruction';rel=Path(*name.split('.')).with_suffix('.lean')
source=w/rel if (w/rel).is_file() else w/'pursuits/mub6/formalization'/rel.name;target=r/rel;target.parent.mkdir(parents=True,exist_ok=True)
if target.exists():assert target.read_bytes()==source.read_bytes()
else:shutil.copy2(source,target)
if not (r/'QatlibOpenQuestions/OpenQuestions/MUB6/Seed0PairRows/AllRows.lean').is_file():sys.exit('original AllRows not found')
from continue_proofs_dec03 import env
log=t/(key+'.log')
with log.open('w') as f:
 rc=subprocess.call([e,'run','--no-prepare','--allow-local-heavy','--jobs','1','--lean-threads','1','--memory-budget','4GiB','--local-pool-cpu','4','--local-pool-mib','24576','--module-timeout','21600','--stage-timeout','604800','--','lake','build',name],cwd=r,env=env,stdout=f,stderr=subprocess.STDOUT)
(t/(key+'.exit')).write_text(str(rc)+'\n')
if rc:sys.exit(rc)
decl='QatlibOpenQuestions.MUB6.Seed0Support.no_two_bases_in_actual_labels';sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
obj=r/'.lake/build/lib/lean'/rel.with_suffix('.olean');trace=json.loads(obj.with_suffix('.trace').read_bytes())
ax=re.search("'"+re.escape(decl)+r"' depends on axioms: \[([^\]]*)\]",' '.join(m['message'] for m in trace['log']))
assert not trace['synthetic'] and ax
axs=[s.strip() for s in ax[1].split(',')];assert set(axs)<={'propext','Classical.choice','Quot.sound'}
base=Path('pursuits/mub6');doc=base/'notes/seed0-physical-graph.json';note=base/'HANDOVER.md'
with (t/'local-delivery.lock').open('a') as lock:
 fcntl.flock(lock,fcntl.LOCK_EX)
 d=dict(module=name,theorem=decl,source_sha256=sha(source),object_sha256=sha(obj),axioms=axs,physical_pairs=274170,labels=741,tree_required_to_cover_all_vectors=True)
 (w/doc).write_text(json.dumps(d,indent=2,ensure_ascii=False)+'\n')
 h=w/note;s=h.read_text();j=s.index('## 上一轮交接时的结果');h.write_text(s[:j]+'首球的全部 274,170 对物理检查及五色排除已经在同一定理中接合。对于落入这 741 个原标签的两组正交向量，`no_two_bases_in_actual_labels` 排除了交叉互无偏性。要把这一结论用于整颗首球，还需整树证明其中的全部候选向量进入这些标签。[原标签物理图回执](notes/seed0-physical-graph.json)\n\n'+s[j:])
 paths=[str(doc),str(note)];subprocess.run(['git','add','--',*paths],cwd=w,check=True);subprocess.run(['git','diff','--cached','--check','--',*paths],cwd=w,check=True);subprocess.run(['git','commit','--only','-qm','mub6: exclude mutually unbiased orthogonal sextuples throughout the complete first-seed label graph','--',*paths],cwd=w,check=True)
print('Closed physical obstruction over all source labels',decl,axs,flush=True)
