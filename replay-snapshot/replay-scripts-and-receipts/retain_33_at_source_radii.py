from continue_proofs_dec03 import t,w,done,env
from pathlib import Path
import json,hashlib,re,fcntl,subprocess,sys,time,ast
while not done('shared-33-geometry-at-original-radii'):time.sleep(20)
p=t/'sc175-native-shared-geometry';base=Path('pursuits/mub6');lib=base/'sources/no-four-mubs';mat=lib/'materialize_sc175_windows.py';note=base/'notes/sc175-geometric-window-replay.json';hand=base/'HANDOVER.md'
target='NoFourMUBs.KernelAtlas.X.SC175.ReplayWindows.Windows33.at_bars'
h=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
names=['PublishedOperator','Windows33AtBars'];files={};records={};geometry={}
for n,decl in zip(names,['NoFourMUBs.KernelAtlas.X.SC175.ReplayWindows.SourceOperator.source_op',target],strict=True):
 m='SC175Consumer.'+n;f=Path(*m.split('.'));src=p/f.with_suffix('.lean');ob=p/'.lake/build/lib/lean'/f.with_suffix('.olean')
 meta=json.loads(ob.with_suffix('.trace').read_bytes());assert not meta['synthetic'] and any(k==str(src.resolve()) for k,z in meta['inputs']);assert src.read_bytes()==(t/'33-at-published-sc175-radii'/src.name).read_bytes()
 msgs='\n'.join(v['message'] for v in meta['log']);ma=re.search("'"+re.escape(decl)+r"' depends on axioms: \[([^\]]+)\]",msgs,re.S);axs=[y.strip() for y in ma[1].split(',')];assert set(axs)=={'propext','Classical.choice','Quot.sound'}
 imports=json.loads((p/'.lake/build/ir'/f.with_suffix('.setup.json')).read_bytes())['importArts'];deps={}
 for parent in ['SC175Consumer.Windows33','SC175Consumer.PublishedOperator','KernelAtlas.SC175Replay.Windows33','KernelAtlas.E0K']:
  if parent in imports:
   paths=[p/x for ys in imports[parent] for x in ys if x.endswith('.olean')];assert len(paths)==1
   deps[parent]=h(paths[0])
 for parent,arts in imports.items():
  if parent.startswith('KernelAtlas.') and not any(x in parent for x in ['SC175Replay.','.HintParts.','.HintData.','.PhysicalParts.','.Subslabs.']):
   rel=Path('kernel_atlas/lean')/Path(*parent.split('.')).with_suffix('.lean')
   srcpath=p/rel
   if srcpath.exists() and parent not in ['KernelAtlas.Pack','KernelAtlas.X.SC175.PackedSteps','KernelAtlas.X.SC175.ReplaySteps']:
    geometry[parent]=h(srcpath)
 files[lib/'sc175/window-geometry'/f.with_suffix('.lean')]=src
 records[m]={'theorem':decl,'source_sha256':h(src),'olean_sha256':h(ob),'axioms':axs,'actual_imports':deps}
with (t/'local-delivery.lock').open('a') as lk:
 fcntl.flock(lk,fcntl.LOCK_EX)
 record=json.loads((w/note).read_bytes())
 p33=record['windows']['SC175Consumer.Windows33'];latest=records['SC175Consumer.Windows33AtBars']
 assert latest['actual_imports']['SC175Consumer.Windows33']==p33['olean_sha256']
 assert latest['actual_imports']['KernelAtlas.SC175Replay.Windows33']==p33['actual_imported_olean_sha256']
 assert latest['actual_imports']['SC175Consumer.PublishedOperator']==records['SC175Consumer.PublishedOperator']['olean_sha256']
 for dst,src in files.items():
  assert not (w/dst).exists();(w/dst).write_bytes(src.read_bytes())
 s=(w/mat).read_text();start=s.index('GEOMETRY = [');end=s.index('\n]',start)+2;orig=ast.literal_eval(s[start:].split('=',1)[1][:end-start-len('GEOMETRY =')].strip())
 required=[k.removeprefix('KernelAtlas.') for k in sorted(geometry) if k.removeprefix('KernelAtlas.') not in orig]
 if required:s=s[:end-1]+''.join('    "'+m+'",\n' for m in required)+s[end-1:]
 (w/mat).write_text(s)
 dest=t/'portable-33-accepted-operator-and-bars'
 subprocess.run([sys.executable,'-B',w/mat,dest],env=env,cwd=w,check=True)
 for dst,src in files.items():
  rel=dst.relative_to(lib/'sc175/window-geometry')
  assert (dest/'geometry'/rel).read_bytes()==src.read_bytes()
 for m,sha in geometry.items():assert h(dest/'geometry/kernel_atlas/lean'/Path(*m.split('.')).with_suffix('.lean'))==sha
 record['at_original_bars']=records;(w/note).write_text(json.dumps(record,indent=2)+'\n')
 mark='## 上一轮交接时的结果'
 msg='33 个 SC175 连续窗口均已消去算子界和四项半径的证书前提。定理 \x60Windows33.at_bars\x60 只接收所选窗口中的归一化实相位。[连续覆盖、原表与公理审计](notes/sc175-geometric-window-replay.json)\n\n'
 old=(w/hand).read_text();assert old.count(mark)==1;(w/hand).write_text(old.replace(mark,msg+mark));files=list(map(str,[*files,mat,note,hand]))
 for c in (['add','--',*files],['diff','--cached','--check','--',*files],['commit','--only','-qm','mub6: close all operator and radius premises on 33 original continuous SC175 windows','--',*files]):subprocess.run(['git',*c],cwd=w,check=True)
