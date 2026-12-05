from continue_proofs_dec03 import w,t,done
from pathlib import Path
import hashlib,json,fcntl,subprocess,time
P=Path('pursuits/mub6');fits=P/'notes/fourier-normal-fits.json';radii=P/'notes/sc175-four-continuous-slabs.json';hand=P/'HANDOVER.md'
checks=['fourier-source-affine-tangent-control','fourier-fitting-at-released-bars','fourier-source-group00-actual-admissible','fourier-source-group00-actual-ray-windows']
while not all(done(k) for k in checks):time.sleep(18)
names=['MUB6Joint.Mixed.SourceTube','KernelAtlas.X.SC175.DirectTube','MUB6Joint.Mixed.FourPlaced','MUB6Joint.Mixed.FourPlacedWindows']
def load():return json.loads((w/fits).read_bytes())
while not set(names)<=set(load()['compiled_consumers']):time.sleep(8)
with (t/'local-delivery.lock').open('a') as lock:
 fcntl.flock(lock,fcntl.LOCK_EX);d=load();cs=d['compiled_consumers'];bars=json.loads((w/radii).read_bytes())['at_published_radii']
 assert set(bars['axioms'])=={'propext','Quot.sound','Classical.choice'}
 pairs=[(names[2],names[0]),(names[2],names[1]),(names[3],names[2])]
 for child,parent in pairs:assert cs[child]['actual_imports'][parent]==cs[parent]['olean_sha256']
 assert cs[names[3]]['actual_imports']['KernelAtlas.X.SC175.PilotSlabBars']==bars['olean_sha256']
 dep='QatlibOpenQuestions.OpenQuestions.MUB6.FourierTube.Group00';obj=cs[names[2]]['actual_imports'][dep]
 if obj!=d['lean_numeric']['Group00']['olean_sha256']:
  root=Path('QatlibOpenQuestions/OpenQuestions/MUB6/FourierTube/Group00.lean')
  assert hashlib.sha256((w/root).read_bytes()).hexdigest()==d['lean_numeric']['Group00']['source_sha256']
  tr=json.loads((w/'.lake/build/lib/lean'/root.with_suffix('.trace')).read_bytes());assert not tr['synthetic']
  q=w/'.lake/mub6-joint/work/package';trace=json.loads((q/'.lake/build/ir/MUB6Joint/Mixed/FourPlaced.setup.json').read_bytes())
  paths=[q/x for ys in trace['importArts'][dep] for x in ys if x.endswith('.olean')];assert len(paths)==1 and hashlib.sha256(paths[0].read_bytes()).hexdigest()==obj
  proof='\n'.join(x['message'] for x in tr['log']);assert all(('valid'+str(i)) in proof for i in [2346,2569,2598,2634])
 d['four_source_windows']={'seeds':[2346,2569,2598,2634],'phase_root_windows':[[0,0],[0,1],[0,2],[0,8]],'imported_4_seed_fit_object':obj,'native_operator_and_bars':bars['olean_sha256'],'classification':'For the given source phase representative, one equivalent admissible perturbation works simultaneously for all four windows. Every ray there is rejected or assigned an original label.','quartet_exclusion':False}
 (w/fits).write_text(json.dumps(d,indent=2)+'\n')
 old=(w/hand).read_text();mark='## 本轮已经复验的进展';assert old.count(mark)==1
 msg='四个真实种子的仿射包络已接到原 SC175 相位窗口。\x60SourceTube.original_four\x60 为每个输入相位矩阵给出同一个等价代表，其扰动满足四项发布半径。\x60original_windows\x60 对该代表同时给出四个窗口上每条归一化射线的排除或原标签归属。两项定理都只要求源包络和相位域的定义条件。整球的四基排除仍需完整覆盖和物理图边。[四个种子与完整导入链](notes/fourier-normal-fits.json)\n\n'
 (w/hand).write_text(old.replace(mark,msg+mark));ps=list(map(str,[fits,hand]))
 for c in (['add','--',*ps],['diff','--cached','--check','--',*ps],['commit','--only','-qm','mub6: read back the four real enclosures through their published continuous Stage C windows','--',*ps]):subprocess.run(['git',*c],cwd=w,check=True)
