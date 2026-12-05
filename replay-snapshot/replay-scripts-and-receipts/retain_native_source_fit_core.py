from continue_proofs_dec03 import t,w,q,done
from pathlib import Path
import json,fcntl,hashlib,subprocess,re,time
while not done('fourier-source-tube-Core'):time.sleep(8)
f=Path('QatlibOpenQuestions/OpenQuestions/MUB6/FourierTube/Core.lean');k=q/'.lake/build/lib/lean'/f.with_suffix('.olean')
src=q/f;note=Path('pursuits/mub6/notes/fourier-normal-fits.json')
tr=json.loads(k.with_suffix('.trace').read_bytes());assert not tr['synthetic'] and any(s==str(src.resolve()) for s,v in tr['inputs'])
assert (t/'fourier-tube-original-normal-data/Core.lean').read_bytes()==src.read_bytes()
h=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
msg='\n'.join(m['message'] for m in tr['log']);axs={}
for name in ['center_sq','slope_sq']:
 decl='QatlibOpenQuestions.MUB6.FourierTube.'+name
 match=re.search("'"+re.escape(decl)+r"' depends on axioms: \[([^\]]+)\]",msg,re.S)
 a=[v.strip() for v in match[1].split(',')];assert set(a)<={'propext','Classical.choice','Quot.sound'};axs[decl]=a
with (t/'local-delivery.lock').open('a') as lock:
 fcntl.flock(lock,fcntl.LOCK_EX)
 dest=w/f;dest.parent.mkdir(parents=True,exist_ok=True)
 if dest.exists():assert h(dest)==h(src)
 else:dest.write_bytes(src.read_bytes())
 d=json.loads((w/note).read_bytes());d['real_center_and_slope_bounds']={'source_sha256':h(src),'olean_sha256':h(k),'axioms':axs}
 (w/note).write_text(json.dumps(d,indent=2)+'\n')
 ps=list(map(str,[f,note]))
 for c in (['add','--',*ps],['diff','--cached','--check','--',*ps],['commit','--only','-qm','mub6: lift the rational SC175 normal fit to its real center and four tangents','--',*ps]):subprocess.run(['git',*c],cwd=w,check=True)
