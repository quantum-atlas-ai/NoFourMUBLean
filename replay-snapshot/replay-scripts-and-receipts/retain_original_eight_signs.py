from pathlib import Path
from continue_proofs_dec03 import w,t,strict,done
import hashlib,fcntl,json,re,subprocess
assert done('pilot-signs-eight') and done('native-signature-formula')
p=strict/'.lake/mub6-joint/work/package';small=t/'group00-geometry-qa'
rel=Path('MUB6Joint/SideSigns');base=Path('pursuits/mub6');note=base/'notes/fourier-group00-side-bounds.json';hand=base/'HANDOVER.md'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
targets=[(p,'Native',['original_signature','matched_from_physical','raw_side']),(small,'Pilot',['Pilot.signs'])]
rows={};files={}
for root,m,names in targets:
 f=rel/(m+'.lean');obj=root/'.lake/build/lib/lean'/f.with_suffix('.olean');tr=json.loads(obj.with_suffix('.trace').read_bytes())
 s=root/f;assert not tr['synthetic'] and any(k==str(s.resolve()) for k,_ in tr['inputs'])
 assert s.read_bytes()==(t/'pilot-signed-physical'/f).read_bytes()
 log='\n'.join(v['message'] for v in tr['log']);axs={}
 for n in names:
  k='MUB6Joint.SideSigns.'+n;rec=re.search("'"+re.escape(k)+r"' depends on axioms: \[([^\]]+)\]",log,re.S)
  ax=[a.strip() for a in rec[1].split(',')];assert set(ax)=={'propext','Classical.choice','Quot.sound'};axs[k]=ax
 setup=json.loads((root/'.lake/build/ir'/f.with_suffix('.setup.json')).read_bytes())['importArts']
 deps={}
 for d in re.findall(r'^import (MUB6Joint\.[\w.]+)',s.read_text(),re.M):
  actual=[root/z for ys in setup[d] for z in ys if z.endswith('.olean')];assert len(actual)==1
  local=root/'.lake/build/lib/lean'/Path(*d.split('.')).with_suffix('.olean')
  if local.exists():assert sha(actual[0])==sha(local)
  else:
   trace=json.loads(local.with_suffix('.trace').read_bytes())
   assert actual[0].name in trace['outputs']['o'] and actual[0].is_file()
  deps[d]=sha(actual[0])
 rows[m]={'axioms':axs,'source_sha256':sha(s),'olean_sha256':sha(obj),'imports':deps}
 files[base/'formalization/joint'/f]=s
with (t/'local-delivery.lock').open('a') as lock:
 fcntl.flock(lock,fcntl.LOCK_EX);data=json.loads((w/note).read_bytes())
 for id,ss in data['seeds'].items():
  for side in ['Right','Lower']:
   m='MUB6Joint.SideSigns.Seed'+id+side
   assert rows['Pilot']['imports'][m]==ss[side]['olean_sha256']
 data['native_signature_and_four_source_domains']=rows
 for f,s in files.items():
  if (w/f).is_file():assert s.read_bytes()==(w/f).read_bytes()
  else:(w/f).write_bytes(s.read_bytes())
 (w/note).write_text(json.dumps(data,indent=2)+'\n')
 old=(w/hand).read_text();mark='## 上一轮交接时的结果';assert old.count(mark)==1
 para='四个原种子的八项侧块符号已由同一个 Lean 定理 \x60Pilot.signs\x60 组合，作用于各自的完整切向和法向误差盒。原几何中的 \x60original_signature\x60 将计算用的四相位表达式识别为真实三阶侧块的 \x60psi\x60。在给定 Hadamard、定相、原始角块和行列相位关系时，\x60matched_from_physical\x60 从两个严格符号推出匹配代表。[原始侧块、八个输入对象与公理审计](notes/fourier-group00-side-bounds.json)\n\n'
 (w/hand).write_text(old.replace(mark,para+mark));ps=list(map(str,[*files,note,hand]))
 for c in (['add','--',*ps],['diff','--cached','--check','--',*ps],['commit','--only','-qm','mub6: bind eight original angular sign decisions to the native side matching formulas','--',*ps]):subprocess.run(['git',*c],check=True,cwd=w)
