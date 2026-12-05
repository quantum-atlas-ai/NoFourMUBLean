"""Record exact local proof objects with their frozen input hashes, separately from the remote chain."""
import hashlib,json,re,sys
from pathlib import Path
lg,qa,delivery=map(Path,sys.argv[1:4]); i=int(sys.argv[4]); key=f'tao-local{i:03}'
def digest(x):return hashlib.sha256(x).hexdigest()
data=json.loads((lg/(key+'-inputs.json')).read_text());assert data['batch']==i
job=data['job'];run_name=sys.argv[5] if len(sys.argv)>5 else key
if run_name=='tao023-graph034':
 # Wait for the currently admitted Tao-only batch to release its numbered schedule.
 import fcntl
 independent=(lg/'tao-while-relinking.lock').open('a')
 fcntl.flock(independent,fcntl.LOCK_EX)
log=(lg/(run_name+'.log')).read_text()
assert (lg/(run_name+'.exit')).read_text().strip()=='0'
assert re.search(r'Build completed successfully \(\d+ jobs?\)',log)
for path,h in data['inputs'].items():assert digest((qa/path).read_bytes())==h,path
outputs=[]
for n in job['modules']:
 path=n.replace('.','/')+'.lean';src=qa/path
 obj=qa/'.lake/build/lib/lean'/(n.replace('.','/')+'.olean')
 tr=json.loads(obj.with_suffix('.trace').read_bytes())
 assert not tr.get('synthetic',False) and obj.stat().st_size>0,n
 assert re.search(r'(?:Built|Replayed) '+re.escape(n)+r'(?:\s|$)',log,re.M) or tr.get('outputs',{}).get('o'),n
 outputs.append({'module':n,'source_sha256':digest(src.read_bytes()),'olean_bytes':obj.stat().st_size,'olean_sha256':digest(obj.read_bytes())})
doc=delivery/'pursuits/mub6/notes/tao-original-refinements/named-local-continuation.json'
prior=json.loads((doc.parent/'named-prefix-m24-18893.json').read_text())
if doc.exists():v=json.loads(doc.read_text())
else:
 assert i==8
 v={'source_commit':data['source_commit'],'scientific_head':data['scientific_head'],'source_archive_sha256':data['source_archive_sha256'],
    'base_run':18893,'base_batch':7,'base_receipt_sha256':prior['verified_original_batches'][-1]['digest'],
    'toolchain':(qa/'lean-toolchain').read_text().strip(),'pins':data['pins'],'scope':'Supervised named local Lean builds on the exact frozen transitive sources.','inputs':{},'batches':[]}
assert v['source_commit']==data['source_commit'] and v['pins']==data['pins']
for path,h in data['inputs'].items():
 assert path not in v['inputs'] or v['inputs'][path]==h
 v['inputs'][path]=h
entry={'batch':i,'level':job['level'],'start':job['start'],'stop':job['stop'],'outputs':outputs}
if any(x['batch']==i for x in v['batches']):assert entry==next(x for x in v['batches'] if x['batch']==i)
else:
 assert (v['batches'][-1]['batch']+1 if v['batches'] else 8)==i
 v['batches'].append(entry)
pending=doc.with_suffix('.json.part')
pending.write_text(json.dumps(v,indent=2)+'\n')
pending.replace(doc)
print(i,job['level'],job['start'],job['stop'],len(outputs))
