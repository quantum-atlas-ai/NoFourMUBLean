from pathlib import Path
import hashlib,json,subprocess,io,tarfile
from concurrent.futures import ThreadPoolExecutor

jpath='pursuits/mub6/notes/seed0-pair-rows-named-prefix-18891.json'
root=Path.cwd()
r=json.loads(Path(jpath).read_bytes())
head=r['verification_head']
def gitfile(p):return subprocess.check_output(['git','show',f'{head}:{p}'])
def endpoint(s):return subprocess.check_output(['gt','api','repos/{owner}/{repo}/'+s])
def h(x):return hashlib.sha256(x).hexdigest()
def canon(x):return (json.dumps(x,separators=(',',':'),sort_keys=True)+'\n').encode()
run=18891
assert json.loads(endpoint(f'actions/runs/{run}'))['head_sha']==head
jobs=json.loads(endpoint(f'actions/runs/{run}/jobs?limit=100'))['jobs']
lock=json.loads(gitfile('.gitea/scripts/refined-inputs.json'))
sched=gitfile(lock['schedule_path']);assert h(sched)==lock['schedule_sha256']
sc=json.loads(sched)['jobs']
bundle=gitfile('.gitea/scripts/'+lock['bundle']);assert h(bundle)==lock['bundle_sha256']
a=tarfile.open(fileobj=io.BytesIO(bundle),mode='r:gz')
previous=r['verified_original_batches'][-1]
targets=[]
for idx in range(len(r['verified_original_batches']),len(sc)):
 j=next((j for j in jobs if j['name']==f'batch{idx:03}'),None)
 if not j or j.get('conclusion')!='success':break
 targets.append((idx,j['id']))
def get(pair):
 i,job=pair;raw=endpoint(f'actions/jobs/{job}/logs');tag=b'SEED0_PAIR_JOB_OK '
 records=[line.split(tag,1)[1] for line in raw.splitlines() if tag in line]
 digest,js=records[-1].split(b' ',1);d=json.loads(js)
 assert h(canon(d))==digest.decode()
 return (i,{'run_id':run,'gitea_job_id':job,'log_sha256':h(raw),'digest':digest.decode(),'receipt':d})
with ThreadPoolExecutor(max_workers=4) as ex:results=list(ex.map(get,targets))
new={}
for i,v in results:
 d=v['receipt']; group=sc[i]
 assert d['job']==i and int(d['run'])==run and d['scientific_head']==r['scientific_head'] and d['verification']==h(canon(lock))
 assert d['previous_sha256']==previous['digest'] and d['start']==previous['receipt']['stop']
 assert (d['start'],d['stop'])==(group['start'],group['stop'])
 assert [o['module'] for o in d['outputs']]==group['modules']
 for o in d['outputs']:
  p=o['module'].replace('.','/')+'.lean'
  data=a.extractfile(p).read()
  assert h(data)==lock['generated'][p]==o['source_sha256']
  assert o['object_bytes']>0 and len(o['olean_sha256'])==64
  if Path(p).exists():assert Path(p).read_bytes()==data
  new[p]=data;r['project_closure_sha256'][p]=h(data)
 r['verified_original_batches'].append(v);previous=v
if results:
 for p,data in new.items():Path(p).write_bytes(data)
 Path(jpath).write_text(json.dumps(r,ensure_ascii=False,indent=2)+'\n')
last=r['verified_original_batches'][-1]
print('batches',len(r['verified_original_batches']),'rows',sc[last['receipt']['job']]['row_stop'],'pairs',last['receipt']['stop'],'last_job',last['gitea_job_id'],'source_files',len(new))
