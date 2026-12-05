import hashlib,json,re,sys,subprocess
from pathlib import Path
logroot=Path('/home/agony/.qatlas-lean-lib/tmp/mub6-certified-cubic-logs-20261202'); qa=Path('/home/agony/.qatlas-lean-lib/tmp/mub6-certified-cubic-20261202');delivery=Path('/home/agony/.qatlas-lean-lib/tmp/mub6-single-pursuit-20261203'); idx=int(sys.argv[1]);code=f'{idx:03}'
def sha(b):return hashlib.sha256(b).hexdigest()
data=json.loads((logroot/f'local-graph{code}-binding.json').read_text())
run_name=sys.argv[2] if len(sys.argv)>2 else f'local-graph{code}'
assert (logroot/f'{run_name}.exit').read_text().strip()=='0'
log=(logroot/f'{run_name}.log').read_text()
assert re.search(r'Build completed successfully \(\d+ jobs?\)',log)
if idx==34:
 target=data['modules'][-1]
 assert target.endswith('.AllRows')
 out=logroot/'local-graph034-allrows.log'
 with out.open('w') as file:
  result=subprocess.run(['qatlib-env','run','--jobs','1','--lean-threads','1','--memory-budget','4GiB','--module-timeout','4800','--stage-timeout','86400','--no-prepare','--allow-local-heavy','--','lake','build',target],cwd=qa,stdout=file,stderr=subprocess.STDOUT)
 (logroot/'local-graph034-allrows.exit').write_text(str(result.returncode)+'\n')
 result.check_returncode()
 further=out.read_text()
 assert re.search(r'Build completed successfully \(\d+ jobs?\)',further)
 log+='\n'+further

res=[];apply=[]
for n in data['modules']:
 assert re.search(r'(?:Built|Replayed) '+re.escape(n)+r'(?:\s|$)',log,re.M),n
 src=n.replace('.','/')+'.lean';olean=qa/'.lake/build/lib/lean'/(n.replace('.','/')+'.olean')
 raw=(qa/src).read_bytes();assert sha(raw)==data['project_sources'][src] and olean.stat().st_size>0
 apply.append((delivery/src,raw));res.append({'module':n,'source_sha256':sha(raw),'olean_sha256':sha(olean.read_bytes()),'object_bytes':olean.stat().st_size})
for src,h in data['project_sources'].items():
 assert sha((qa/src).read_bytes())==h,src
 if (delivery/src).exists():assert sha((delivery/src).read_bytes())==h,src
for target,raw in apply:
 assert not target.exists() or target.read_bytes()==raw
 target.write_bytes(raw)
p=delivery/'pursuits/mub6/notes/seed0-pair-rows-local-continuation.json'
prefix=json.loads((delivery/'pursuits/mub6/notes/seed0-pair-rows-named-prefix-18891.json').read_text())
if p.exists():doc=json.loads(p.read_text())
else:
 prev=prefix['verified_original_batches'][idx-1];assert prev['receipt']['stop']==data['start']
 doc={'scientific_head':data['scientific_head'],'verification_sources':data['source_commit'],'previous_run':18891,'previous_batch':idx-1,'previous_receipt_sha256':prev['digest'],'scope':'local supervised named Lean builds on byte-matched transitive project sources','batches':[]}
row={key:data[key] for key in ['batch','start','stop','source_archive_sha256','project_sources','toolchain','pins']}
row['outputs']=res
if not any(existing['batch']==idx for existing in doc['batches']):
 assert (doc['batches'][-1]['stop']==data['start'] if doc['batches'] else prefix['verified_original_batches'][doc['previous_batch']]['receipt']['stop']==data['start'])
 doc['batches'].append(row)
else:assert next(existing for existing in doc['batches'] if existing['batch']==idx)==row
p.write_text(json.dumps(doc,indent=2)+'\n')
print(idx,len(res),data['start'],data['stop'])
