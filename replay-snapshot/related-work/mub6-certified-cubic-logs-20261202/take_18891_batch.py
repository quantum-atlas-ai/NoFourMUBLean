import hashlib, json, re, tarfile, io, subprocess, sys
from pathlib import Path
p=Path('pursuits/mub6/notes/seed0-pair-rows-named-prefix-18891.json')
ledger=json.loads(p.read_text()); batch=len(ledger['verified_original_batches']); job_id=sys.argv[2]
raw=Path(sys.argv[1]).read_bytes()
(digest,body),=re.findall(rb' SEED0_PAIR_JOB_OK ([a-f0-9]{64}) (\{[^\r\n]+\})',raw)
e=json.loads(body); sha=lambda b:hashlib.sha256(b).hexdigest()
prev=ledger['verified_original_batches'][-1]
assert digest.decode()==sha(body+b'\n') and e['previous_sha256']==prev['digest']
assert (e['job'],e['start'],e['run'],e['scientific_head'],e['verification'])==(batch,prev['receipt']['stop'],'18891',ledger['scientific_head'],prev['receipt']['verification'])
archive=subprocess.check_output(['git','show',ledger['verification_head']+':.gitea/scripts/seed0-physical-rows.tar.gz'])
plan=[]
with tarfile.open(fileobj=io.BytesIO(archive),mode='r:gz') as tar:
 for x in e['outputs']:
  n=x['module'].replace('.','/')+'.lean'; data=tar.extractfile(n).read()
  assert sha(data)==x['source_sha256'] and x['object_bytes']>0 and len(x['olean_sha256'])==64
  assert ('SEED0_PAIR_MODULE_OK {"module":"'+x['module']+'"').encode() in raw
  plan.append((Path(n),data));ledger['project_closure_sha256'][n]=sha(data)
rows=[int(m[2]) for f,b in plan if (m:=re.match(r'Rows(\d+)To(\d+)',f.stem))]
assert e['stop']==max(rows)*(max(rows)-1)//2 and plan[-1][0].stem==f'Batch{batch:03d}'
for f,b in plan:
 assert not f.exists() or f.read_bytes()==b
 f.write_bytes(b)
for n,dig in ledger['project_closure_sha256'].items():assert sha(Path(n).read_bytes())==dig,n
ledger['verified_original_batches'].append(dict(run_id='18891',gitea_job_id=job_id,log_sha256=sha(raw),digest=digest.decode(),receipt=e))
p.write_text(json.dumps(ledger,indent=2,ensure_ascii=False)+'\n')
print(e['stop'],max(rows),len(ledger['project_closure_sha256']),len(plan),digest.decode())
