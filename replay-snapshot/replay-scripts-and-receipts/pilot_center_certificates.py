"""Check the two real side roots and their prescribed orientations at each of the four pilot charts."""
from pathlib import Path
import hashlib,subprocess,os,sys,shutil,json,gzip,re,time
w,t,e=map(Path,sys.argv[1:4]);source=t/'group00-center-qa-source'
p=t/'group00-geometry-qa';sys.path.insert(0,str(w/'pursuits/mub6/experiments'));from export_atlas_center_records import module,packed_records
notes=Path('pursuits/mub6/notes');root=Path('QatlibOpenQuestions/OpenQuestions/MUB6');repo='cd5db8fd2e8320ae4b9f67730938f47196cea39f';bundle=t/'group00-actual-center-archive.jsonl.gz'
if not bundle.exists():
 with bundle.open('wb') as stream:subprocess.run(['git','-C',w,'show',repo+':'+str(notes/'phase-atlas-all-center-witnesses.jsonl.gz')],stdout=stream,check=True)
inv=json.load(gzip.open(w/notes/'phase-atlas-all-center-lean-inputs.json.gz'));sha=lambda v:hashlib.sha256(v).hexdigest()
assert sha(bundle.read_bytes())==inv['bundle_sha256']=='0c1f95515080e3cc98b3d31a9caf7942e71b68f25a13c5c2feae3ffd944af6f2'
seeds=[2346,2569,2598,2634];todo=[];records={};mods=[]
for data,digest in packed_records(bundle,w/notes/'phase-atlas-all-center-witnesses-manifest.json.gz'):
 n=data['seed_index']
 if n not in seeds:continue
 raw=module(data,digest).encode();tag=f'Record{n}';assert [n,len(raw),sha(raw)]==inv['records'][n]
 dst=source/root/'CenterAtlasBatch'/(tag+'.lean');dst.parent.mkdir(exist_ok=True,parents=True);dst.write_bytes(raw)
 scope='QatlibOpenQuestions.MUB6.SeedAtlas.Trig.'+tag
 records[str(n)]={'source_sha256':sha(raw),'source_orientation':data['source_orientation'],'source_record_sha256':digest,'declarations':[scope+'.'+side+'_oriented_root' for side in ['horizontal','vertical']]}
 assert data['source_orientation']==1
 mods.append('.'.join(dst.relative_to(source).with_suffix('').parts));todo.extend(re.findall(rb'^(?:public )?import (QatlibOpenQuestions\.[\w.]+)',raw,re.M))
assert len(records)==4
todo=[n.decode() for n in todo];seen=set()
while todo:
 n=todo.pop()
 if n in seen:continue
 seen.add(n);rel=Path(*n.split('.')).with_suffix('.lean');dst=source/rel;dst.parent.mkdir(exist_ok=True,parents=True);shutil.copy2(w/rel,dst)
 todo.extend(re.findall(r'^(?:public )?import (QatlibOpenQuestions\.[\w.]+)',dst.read_text(),re.M))
l=[*('import '+n for n in mods),'import Lean.Util.CollectAxioms','','set_option autoImplicit false','set_option warningAsError true']
ns=[n for v in records.values() for n in v['declarations']];l.extend('#print axioms '+n for n in ns)
l+=['run_cmd do','  for decl in #['+', '.join(chr(96)*2+n for n in ns)+'] do','    for ax in ← Lean.collectAxioms decl do','      unless #['+', '.join(chr(96)*2+a for a in ['propext','Classical.choice','Quot.sound'])+'].contains ax do','        throwError "{decl} uses {ax}"','']
dst=source/'MUB6Joint/Mixed/Group00Centers.lean';dst.parent.mkdir(exist_ok=True,parents=True);dst.write_text('\n'.join(l))
(t/'group00-center-original-inputs.json').write_text(json.dumps(records,indent=2)+'\n');print('Source-bound center inputs:',[(k,v['source_sha256'][:12]) for k,v in records.items()],flush=True)
while not (t/'pilot-general-frame.exit').exists():time.sleep(10)
for f in source.rglob('*.lean'):
 dst=p/f.relative_to(source);dst.parent.mkdir(exist_ok=True,parents=True)
 if dst.exists():assert dst.read_bytes()==f.read_bytes()
 else:shutil.copy2(f,dst)
env=dict(os.environ,TMPDIR=str(t),XDG_RUNTIME_DIR='/run/user/1002',DBUS_SESSION_BUS_ADDRESS='unix:path=/run/user/1002/bus',QATLIB_POOL_WAIT_TIMEOUT='172800')
with (t/'pilot-actual-centers.log').open('w') as f:
 rc=subprocess.call([e,'run','--no-prepare','--allow-local-heavy','--jobs','1','--lean-threads','1','--memory-budget','4GiB','--local-pool-cpu','4','--local-pool-mib','24576','--module-timeout','21600','--stage-timeout','604800','--','lake','build','MUB6Joint.Mixed.Group00Centers'],cwd=p,env=env,stdout=f,stderr=subprocess.STDOUT)
(t/'pilot-actual-centers.exit').write_text(str(rc)+'\n');sys.exit(rc)
