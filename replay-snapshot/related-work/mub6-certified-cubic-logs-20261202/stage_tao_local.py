"""Verify frozen inputs and stage exactly the generated modules in one batch and its imports."""
from pathlib import Path
import hashlib,io,json,re,subprocess,sys,tarfile
sha=lambda x:hashlib.sha256(x).hexdigest()
idx=int(sys.argv[1]);out=Path(sys.argv[2])
ref='42ef564d192b4b564f0f3aa0f49a6eee445e032d'
get=lambda p:subprocess.check_output(['git','show',ref+':'+p])
lock=json.loads(get('.gitea/scripts/refined-inputs.json'))
schedule=get('pursuits/mub6/notes/tao-original-refinements/kernel-schedule.json');assert sha(schedule)==lock['schedule_sha256']
job=json.loads(schedule)['jobs'][idx];archive=get('.gitea/scripts/'+lock['bundle']);assert sha(archive)==lock['bundle_sha256']
closure={};generated={}
with tarfile.open(fileobj=io.BytesIO(archive),mode='r:gz') as tf:
 def check(module):
  name=module.replace('.','/')+'.lean';p=Path(name)
  if name in closure:return
  if name in lock['generated']:
   b=tf.extractfile(name).read();assert sha(b)==lock['generated'][name]
   if p.exists():assert p.read_bytes()==b,name
   else:generated[name]=b
  else:
   b=p.read_bytes();assert sha(b)==lock['science_files'].get(name,sha(get(name))),name
  closure[name]=sha(b)
  for dep in re.findall(r'^(?:(?:public|private|meta)\s+)*import\s+(QatlibOpenQuestions\.[\w.]+)',b.decode(),re.M):check(dep)
 for module in job['modules']:check(module)
for path,datum in generated.items():
 p=Path(path);p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(datum)
pins=lambda d:{v['name']:v['rev'] for v in d['packages'] if v.get('type')=='git'}
assert pins(json.loads(Path('lake-manifest.json').read_bytes()))==pins(json.loads(get('lake-manifest.json')))
assert Path('lean-toolchain').read_bytes()==get('lean-toolchain')
out.write_text(json.dumps({'batch':idx,'source_commit':ref,'scientific_head':lock['scientific_head'],
   'inputs':dict(sorted(closure.items())),'source_archive_sha256':sha(archive),'job':job,'pins':pins(json.loads(get('lake-manifest.json')))},indent=2)+'\n')
print('Tao batch',idx,'sources',len(closure),'staged',len(generated),'targets',len(job['modules']))
