from continue_proofs_dec03 import t,w
from pathlib import Path
import fcntl,hashlib,json,subprocess,time
p=t/'group00-geometry-qa';work=t/'physical-gram-repro';base=Path('pursuits/mub6');lib=Path('MUB6Joint/PilotGram');sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
for tag in ['real-gram-source-identity','pilot-actual-gram-whole']:
 while not (t/(tag+'.exit')).is_file():time.sleep(20)
 if (t/(tag+'.exit')).read_text().strip()!='0':raise RuntimeError(tag)
assert 'reproduce byte-for-byte' in (t/'real-gram-source-identity.log').read_text()
results={};mods=[(f'Stored{n}',f'pilot-actual-frozen-gram-{n}','physical_gram') for n in [2346,2569,2598,2634]]+[('Group00','pilot-actual-gram-whole','centers')]
for n,k,d in mods:
 assert (t/(k+'.exit')).read_text().strip()=='0'
 r=lib/(n+'.lean');obj=p/'.lake/build/lib/lean'/r.with_suffix('.olean')
 tr=json.loads(obj.with_suffix('.trace').read_bytes());decl='MUB6Joint.PilotGram.'+n+'.'+d;msg="'"+decl+"' depends on axioms: [propext, Classical.choice, Quot.sound]"
 assert not tr['synthetic'] and any(msg in v['message'] for v in tr['log']) and msg in (t/(k+'.log')).read_text()
 assert (p/r).read_bytes()==(t/'pilot-gram-kernel'/r).read_bytes()
 if n.startswith('Stored'):assert (p/r).read_bytes()==(work/'four-pilots'/(n+'.lean')).read_bytes()
 results[n]={'theorem':decl,'source_sha256':sha(p/r),'object_sha256':sha(obj),'axioms':['propext','Classical.choice','Quot.sound']}
with (t/'local-delivery.lock').open('a') as f:
 fcntl.flock(f,fcntl.LOCK_EX);paths=[]
 for n,_,_ in mods:
  file=lib/(n+'.lean');target=base/'formalization/joint'/file;(w/target).write_bytes((p/file).read_bytes());paths.append(str(target))
 for file in ['export_fourier_pilot_jacobians.py','export_wholeball_stored_jacobian.py']:
  target=base/'experiments'/file
  if (w/target).exists():assert (w/target).read_bytes()==subprocess.check_output(['git','show','HEAD:'+str(target)],cwd=w)
  (w/target).write_bytes((work/file).read_bytes());paths.append(str(target))
 rec=base/'notes/fourier-group00-physical-jacobians.json';(w/rec).write_text(json.dumps({'seeds':[2346,2569,2598,2634],'coordinate_radius':'1/131072','source_angle_traces_per_seed':76,'jacobian_rows':30,'jacobian_columns':21,'toolchain':(w/'lean-toolchain').read_text().strip(),'modules':results},indent=2)+'\n');paths.append(str(rec))
 hand=base/'HANDOVER.md';a=(w/hand).read_text();j=a.index('## 上一轮交接时的结果');a=a[:j]+'Lean 已在四个原 Fourier 中心上证明冻结法向 Jacobian 的 Gram 矩阵正定、行列式非零，且 Gram 左逆与原 Jacobian 相乘为单位阵。对中心的每个相位分量扰动至多 $2^{-17}$，同一结论依然成立。每个种子用 76 份源角三角函数证书接合 30×21 个真实相位导数。整球收缩率和残差另验。[四个物理 Jacobian 回执](notes/fourier-group00-physical-jacobians.json)\n\n'+a[j:];(w/hand).write_text(a);paths.append(str(hand))
 for cmd in [['add','--',*paths],['diff','--cached','--check','--',*paths],['commit','--only','-qm','mub6: certify the full physical normal Gram at the four original Fourier centers','--',*paths]]:subprocess.run(['git',*cmd],cwd=w,check=True)
