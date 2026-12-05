from continue_proofs_dec03 import t,w,q,env,done
from fractions import Fraction
from pathlib import Path
import json,hashlib,re,fcntl,subprocess,time
rel=Path('QatlibOpenQuestions/OpenQuestions/MUB6');base=Path('pursuits/mub6');note=base/'notes/fourier-normal-fits.json';hand=base/'HANDOVER.md'
kit=t/'fourier-tube-original-normal-data';ns='QatlibOpenQuestions.MUB6.FourierTube'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def attest(group,objects):
  ms=['Core',*objects]
  inputs={};files={}
  for name in ms:
    f=rel/'FourierTube'/(name+'.lean')
    assert (q/f).read_bytes()==(kit/f.name).read_bytes()
    obj=q/'.lake/build/lib/lean'/f.with_suffix('.olean')
    d=json.loads(obj.with_suffix('.trace').read_bytes())
    assert not d['synthetic'] and any(k==str((q/f).resolve()) for k,v in d['inputs'])
    objdata={'source_sha256':sha(q/f),'olean_sha256':sha(obj)}
    source=(q/f).read_text()
    if name!='Core':
      baseline=rel/'FourierSeedEnclosures'/f.name
      if not (w/baseline).exists():
        assert (t/'generated-97-candidate'/f.name).read_bytes()==(q/baseline).read_bytes()
        files[baseline]=(q/baseline).read_bytes()
      else:assert (w/baseline).read_bytes()==(q/baseline).read_bytes()
      setup=json.loads((q/'.lake/build/ir'/f.with_suffix('.setup.json')).read_bytes())['importArts']
      seedmod='.'.join(baseline.with_suffix('').parts)
      actual=[q/p for paths in setup[seedmod] for p in paths if p.endswith('.olean')]
      assert len(actual)==1
      seed_object=q/'.lake/build/lib/lean'/baseline.with_suffix('.olean')
      if seed_object.exists():assert sha(actual[0])==sha(seed_object)
      else:
       seed_trace=json.loads(seed_object.with_suffix('.trace').read_bytes())
       assert actual[0].name in seed_trace['outputs']['o'] and actual[0].is_file()
      objdata['imported_source_seeds_olean_sha256']=sha(actual[0]);objdata['axioms']={}
      log='\n'.join(i['message'] for i in d['log']);names=re.findall(r'^theorem (valid\d+) :',source,re.M);assert names
      for decl in names:
        full=ns+'.'+name+'.'+decl
        m=re.search("'"+re.escape(full)+r"' depends on axioms: \[([^\]]*)\]",log)
        assert m, full
        axs=[v.strip() for v in m[1].split(',') if v.strip()]
        assert set(axs)<={'propext','Classical.choice','Quot.sound'}
        objdata['axioms'][full]=axs
    inputs[name]=objdata;files[f]=(q/f).read_bytes()
  with (t/'local-delivery.lock').open('a') as lock:
    fcntl.flock(lock,fcntl.LOCK_EX)
    n=json.loads((w/note).read_bytes());st=n.setdefault('lean_numeric',{})
    for name,k in inputs.items():
      if name in st:assert st[name]==k
      st[name]=k
    for f,data in files.items():
      target=w/f;target.parent.mkdir(exist_ok=True,parents=True)
      if target.is_file():assert target.read_bytes()==data
      else:target.write_bytes(data)
    (w/note).write_text(json.dumps(n,indent=2)+'\n')
    mark='## 上一轮交接时的结果';h=(w/hand).read_text();ps=[*files,note]
    if group in ['Group00','Group24']:
      n=4 if group=='Group00' else 97
      para=f'Lean 已在对应的 {n} 个原始 Fourier 种子上核验直接法向拟合：两个 π 端点、四个投影方向和包含发布法向误差的 1/50 总界。[原表对象与公理审计](notes/fourier-normal-fits.json)\n\n'
      if para not in h:(w/hand).write_text(h.replace(mark,para+mark));ps.append(hand)
    ps=list(map(str,ps))
    for c in (['add','--',*ps],['diff','--cached','--check','--',*ps],['commit','--only','-qm','mub6: check original projected tangent budgets through '+group,'--',*ps]):subprocess.run(['git',*c],check=True,cwd=w)
for b in range(25):
  g=f'Group{b:02d}';key='fourier-source-tube-'+g
  while not done(key):time.sleep(12)
  attest(g,[g])
