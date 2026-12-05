from continue_proofs_dec03 import t,w,done
from pathlib import Path
import hashlib,json,re,fcntl,subprocess,time
b=Path('pursuits/mub6');extra=b/'formalization/joint';m=Path('MUB6Joint/Mixed');fns=[m/'Core.lean',m/'FourierChart.lean'];sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
before={p:sha(w/extra/p) for p in fns}
while not done('direct-actual-global-consumer-97'):time.sleep(45)
assert done('direct-original-seed-exclusion-all97') and done('fourier-source-group00-direct-exclusion')
p=t/'sc175-actual-direct-atlas-97';n=m/'DirectCoverage.lean';obj=p/'.lake/build/lib/lean'/n.with_suffix('.olean');tr=json.loads(obj.with_suffix('.trace').read_bytes())
assert not tr['synthetic'] and any(s==str((p/n).resolve()) for s,h in tr['inputs'])
decl='MUB6Joint.MixedFourier.DirectAtlas.greatest';log='\n'.join(x['message'] for x in tr['log']);ma=re.search("'"+re.escape(decl)+r"' depends on axioms: \[([^\]]+)\]",log,re.S);ax=[s.strip() for s in ma[1].split(',')];assert set(ax)=={'propext','Classical.choice','Quot.sound'}
d=(p/n).read_text();assert 'Complete.original_placement' in d and 'IsGreatest {k : ℕ | ∃ b : Fin k → Basis6, BasisMUBFamily b} 3' in d
imports=json.loads((p/'.lake/build/ir'/n.with_suffix('.setup.json')).read_bytes())['importArts'];deps={}
for parent in ['MUB6Joint.Mixed.Core','MUB6Joint.Mixed.Direct97','MUB6Joint.Mixed.FourPlacedExclusion','MUB6Joint.Mixed.FourierChart','MUB6Joint.Mixed.SeedAnchor']+[f'MUB6Joint.Mixed.ChartRows.Group{i:02d}' for i in range(25)]:
 a=[p/s for group in imports[parent] for s in group if s.endswith('.olean')];assert len(a)==1
 deps[parent]=sha(a[0])
old_test=p/'.lake/build/lib/lean'/m/'Group00CapTransfers.trace';oldtr=json.loads(old_test.read_bytes());assert not oldtr['synthetic'] and any('greatest_with_cap_transfers' in x['message'] for x in oldtr['log'])
rec=b/'notes/fourier-sc175-direct-global.json';hand=b/'HANDOVER.md';regular=Path('QatlibOpenQuestions/OpenQuestions/MUB6/FourierSeedEnclosures/Whole.lean')
files={extra/k:p/k for k in [*fns,n,m/'Direct97.lean',*(m/'ChartRows'/f'Group{i:02d}.lean' for i in range(25))]}
with (t/'local-delivery.lock').open('a') as lk:
 fcntl.flock(lk,fcntl.LOCK_EX)
 for dst,src in files.items():
  z=w/dst
  if dst.relative_to(extra) in before:assert sha(z) in [before[dst.relative_to(extra)],sha(src)]
  elif z.exists():assert sha(z)==sha(src)
  z.parent.mkdir(exist_ok=True,parents=True);z.write_bytes(src.read_bytes())
 assert (w/regular).read_bytes()==(t/'generated-97-candidate/Whole.lean').read_bytes()
 data={'theorem':decl,'source_sha256':sha(p/n),'olean_sha256':sha(obj),'axioms':ax,'kernel_imports':deps,'remaining':['C1 realizations on the 97 original charts','all other seed certificates','edge ball','all seed and edge boundary covers','Tao exclusion'],'closed_global_upper_bound':False}
 (w/rec).write_text(json.dumps(data,indent=2)+'\n')
 h=(w/hand).read_text();m0='## 本轮已经复验的进展';assert h.count(m0)==1
 para='97 个真实包络的完整局部排除已经由全局完整基消费者调用。\x60DirectAtlas.greatest\x60 仍需这些参数图的 C1、其他种子、边球、边界覆盖和 Tao 排除。[全局调用、原输入以及保留的前提](notes/fourier-sc175-direct-global.json)\n\n'
 (w/hand).write_text(h.replace(m0,para+m0));ps=list(map(str,[*files,regular,rec,hand]))
 for c in (['add','--',*ps],['diff','--cached','--check','--',*ps],['commit','--only','-qm','mub6: consume the 97 original transferred SC175 certificates in the full-basis global theorem','--',*ps]):subprocess.run(['git',*c],cwd=w,check=True)
