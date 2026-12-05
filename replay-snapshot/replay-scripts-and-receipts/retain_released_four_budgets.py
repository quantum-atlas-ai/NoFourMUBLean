from pathlib import Path
import fcntl,hashlib,json,re,shutil,subprocess,sys
t=Path.cwd();w=t.parent/'mub6-single-pursuit-20261203';qa=t/'group00-geometry-qa'
assert (t/'pilot-c1-caps-repaired.exit').read_text().strip()=='0'
log=(t/'pilot-c1-caps-repaired.log').read_text();ck=json.loads(re.search(r'^LOCAL_CHECKPOINT (.+)$',log,re.M)[1]);assert 'Build completed successfully' in log
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
prefix=Path('pursuits/mub6/formalization/joint');notes=Path('pursuits/mub6/notes');h=Path('pursuits/mub6/HANDOVER.md')
names=[2346,2569,2598,2634];rels=[Path(f'MUB6Joint/Mixed/WholeBallBudgets/Seed{n}.lean') for n in names]+[Path('MUB6Joint/Mixed/Group00Scalars.lean')]
meta={'input_atlas':'33ad9798eb7a5585c486f2427a6b223867a43b308b7f184467b4cd5956bd8baf','upstream_commit':'827b48379bf52fc0272654afe54f682f7eb77036','lean_toolchain':(qa/'lean-toolchain').read_text().strip(),'local_build_identity':ck['identity'],'scope':'Strict scalar contraction, residual and normal budgets at the genuine input radius; physical Jacobian, residual and matched-chart realizations are separate.','records':{}}
for file in rels:
 src=qa/file;obj=qa/'.lake/build/lib/lean'/file.with_suffix('.olean');info=json.loads(obj.with_suffix('.trace').read_bytes());assert not info['synthetic'] and (t/'group00-budget-split'/file).read_bytes()==src.read_bytes()
 if file.stem.startswith('Seed'):
  n=int(file.stem[4:]);s=(t/'group00-c1-scalars'/f'{n}.json');capture=json.loads(s.read_bytes())
  assert capture['seed_index']==n and capture['source_atlas_sha256']==meta['input_atlas']
  decl='MUB6Joint.MixedFourier.Group00Scalars.checked'+str(n);z=re.search("'"+re.escape(decl)+r"' depends on axioms: \[([^\]]+)\]",' '.join(m['message'] for m in info['log']))
  assert z;ax=[s.strip() for s in z[1].split(',')];assert set(ax)<={'propext','Classical.choice','Quot.sound'}
  meta['records'][str(n)]={'theorem':decl,'raw_whole_ball_capture_sha256':sha(s),'source_sha256':sha(src),'olean_sha256':sha(obj),'axioms':ax,'radius':capture['r_hex'],'normal_budget':capture['n_hex']}
 else:meta['whole_source_sha256']=sha(src);meta['whole_olean_sha256']=sha(obj)
with (t/'local-delivery.lock').open('a') as lock:
 fcntl.flock(lock,fcntl.LOCK_EX)
 for f in rels:
  dest=w/prefix/f;dest.parent.mkdir(parents=True,exist_ok=True)
  if dest.exists():assert dest.read_bytes()==(qa/f).read_bytes()
  else:shutil.copy2(qa/f,dest)
 receipt=notes/'fourier-group00-wholeball-budgets.json';(w/receipt).write_text(json.dumps(meta,indent=2,ensure_ascii=False)+'\n')
 text=(w/h).read_text();marker='## 上一轮交接时的结果';i=text.index(marker)
 if '四个原球的标量收缩条件已' not in text:(w/h).write_text(text[:i]+'四个原球的标量收缩条件已通过 Lean 4.35。对种子 2346、2569、2598、2634，`checked2346` 等定理逐一证明发布的收缩、残差和误差不等式，并把检验使用的半径与法向预算等同于其 Fourier 包络的原字段。四项公理闭包都只含标准三公理。将这些数值应用于真实的 Jacobian、残差和匹配代表，仍属于整球 C1 的证明义务。[四球标量回执](notes/fourier-group00-wholeball-budgets.json)\n\n'+text[i:])
 paths=list(map(str,[*(prefix/f for f in rels),receipt,h]));subprocess.run(['git','add','--',*paths],cwd=w,check=True);subprocess.run(['git','diff','--cached','--check','--',*paths],cwd=w,check=True);subprocess.run(['git','commit','--only','-qm','mub6: verify all four source whole-ball scalar tests and bind them to the original Fourier radii','--',*paths],cwd=w,check=True)
print('Four true closed scalar contractions recorded in local PR branch.')
