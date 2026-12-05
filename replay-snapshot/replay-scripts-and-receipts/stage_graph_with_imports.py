import hashlib,io,json,re,subprocess,sys,tarfile
from pathlib import Path
ref='328bd286b5b5594b3485b971c4aa2bb62bb47a27'
blob=lambda p:subprocess.check_output(['git','show',ref+':'+p])
sha=lambda b:hashlib.sha256(b).hexdigest()
lock=json.loads(blob('.gitea/scripts/refined-inputs.json'))
schedule=blob(lock['schedule_path']); assert sha(schedule)==lock['schedule_sha256']
idx=int(sys.argv[1]); job=json.loads(schedule)['jobs'][idx]
archive=blob('.gitea/scripts/'+lock['bundle']);assert sha(archive)==lock['bundle_sha256']
paths={m.replace('.','/')+'.lean' for m in job['modules']}
with tarfile.open(fileobj=io.BytesIO(archive),mode='r:gz') as tar:
 bundled={member.name:tar.extractfile(member).read() for member in tar if member.isfile() and member.name in lock['generated']}
assert all(sha(raw)==lock['generated'][name] for name,raw in bundled.items())
for name in paths:
 f=Path(name);data=bundled[name]
 assert not f.exists() or f.read_bytes()==data,name
 f.parent.mkdir(parents=True,exist_ok=True);f.write_bytes(data)
closure={}
def rec(name):
 if name in closure:return
 path=Path(name)
 if not path.exists() and name in lock['generated']:
  raw=bundled[name]
  assert sha(raw)==lock['generated'][name],name
  path.parent.mkdir(parents=True,exist_ok=True); path.write_bytes(raw)
 text=path.read_bytes(); closure[name]=sha(text)
 if name in lock['generated']:assert closure[name]==lock['generated'][name],name
 elif name in lock['science_files']:assert closure[name]==lock['science_files'][name],name
 else:assert text==blob(name),name
 for mod in re.findall(r'^(?:(?:public|private|meta)\s+)*import\s+(QatlibOpenQuestions\.[\w.]+)',text.decode(),re.M):
  rec(mod.replace('.','/')+'.lean')
for name in paths:rec(name)
meta=json.loads(Path('lake-manifest.json').read_bytes());locked=json.loads(blob('lake-manifest.json'))
pins=lambda d:{p['name']:p['rev'] for p in d['packages'] if p['type']=='git'}
assert pins(meta)==pins(locked)
assert Path('lean-toolchain').read_bytes()==blob('lean-toolchain')
audit={'batch':idx,'source_commit':ref,'scientific_head':lock['scientific_head'],'source_archive_sha256':sha(archive),'start':job['start'],'stop':job['stop'],'modules':job['modules'],'project_sources':dict(sorted(closure.items())),'toolchain':Path('lean-toolchain').read_text().strip(),'pins':pins(meta)}
Path(sys.argv[2]).write_text(json.dumps(audit,indent=2)+'\n')
print('exact project closure',len(closure),'target modules',len(paths),'range',job['start'],job['stop'])
