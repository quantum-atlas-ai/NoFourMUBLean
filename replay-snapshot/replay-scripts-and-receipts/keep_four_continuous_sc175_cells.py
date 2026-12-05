from pathlib import Path
import fcntl,hashlib,json,re,subprocess,sys,time
from continue_proofs_dec03 import t,w,done
assert done('four-original-sc175-continuous')
pkg=w/'.lake/mub6-upstream';ray=Path('kernel_atlas/lean/KernelAtlas/X/SC175')
root=Path('pursuits/mub6/sources/no-four-mubs');lib=root/'sc175/PilotSlabs.lean';generator=root/'materialize.py'
receipt=Path('pursuits/mub6/notes/sc175-four-continuous-slabs.json');hand=Path('pursuits/mub6/HANDOVER.md')
module='KernelAtlas.X.SC175.PilotSlabs';fqn='NoFourMUBs.KernelAtlas.X.SC175.PilotSlabs.covered'
path=Path(*module.split('.'));obj=pkg/'.lake/build/lib/lean'/path.with_suffix('.olean')
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
src=pkg/ray/'PilotSlabs.lean';assert src.read_bytes()==(t/'native-pilot-slab-geometry-sources/PilotSlabs.lean').read_bytes()
tr=json.loads(obj.with_suffix('.trace').read_bytes());assert not tr['synthetic']
text='\n'.join(s['message'] for s in tr['log']);ax=re.search("'"+re.escape(fqn)+r"' depends on axioms: \[([^\]]+)\]",text)
axs=[s.strip() for s in ax[1].split(',')];assert set(axs)=={'propext','Classical.choice','Quot.sound'}
setup=json.loads((pkg/'.lake/build/ir'/path.with_suffix('.setup.json')).read_bytes())['importArts']
cells={};rels=[ray/'PilotSlabs.lean',ray/'L2Data.lean',ray/'Data.lean',ray/'T2Data.lean',ray.parents[1]/'Tangent2L.lean']
for j in [0,1,2,8]:
 n=f'Cell00_{j:02}';rel=ray/'Subslabs'/(n+'.lean');rels.append(rel);m='KernelAtlas.X.SC175.Subslabs.'+n
 paths=[pkg/x for group in setup[m] for x in group if x.endswith('.olean')]
 ob=pkg/'.lake/build/lib/lean'/Path(*m.split('.')).with_suffix('.olean')
 assert len(paths)==1 and sha(paths[0])==sha(ob) and not json.loads(ob.with_suffix('.trace').read_bytes())['synthetic']
 cells[n]={'published_roots':[0,j],'source_sha256':sha(pkg/rel),'imported_olean_sha256':sha(paths[0]),
           'words':len(json.loads((t/'sc175-partitions'/(n+'.json')).read_bytes())['words'])}
with (t/'local-delivery.lock').open('a') as guard:
 fcntl.flock(guard,fcntl.LOCK_EX)
 if (w/lib).exists():assert (w/lib).read_bytes()==src.read_bytes()
 else:(w/lib).write_bytes(src.read_bytes())
 mat=w/generator;s=mat.read_text();old='        if split:\n            split_sc175(root)\n';new=old+'''            if not native:
                shutil.copy2(HERE / "sc175/PilotSlabs.lean", root / "kernel_atlas/lean/KernelAtlas/X/SC175")
''';assert s.count(old)==1
 if new not in s:mat.write_text(s.replace(old,new))
 fresh=t/'four-source-checkout-for-continuous-slab'
 if not fresh.exists():subprocess.run([sys.executable,'-B',mat,'--joint','--split-sc175',fresh],check=True,cwd=w)
 assert all((fresh/r).read_bytes()==(pkg/r).read_bytes() for r in rels)
 rec={'upstream':'827b48379bf52fc0272654afe54f682f7eb77036','toolchain':(pkg/'lean-toolchain').read_text().strip(),
      'module':module,'theorem':fqn,'source_sha256':sha(src),'olean_sha256':sha(obj),'axioms':axs,
      'scope':'Every real phase vector in these four first-two-root windows is covered by an original Stage C rejection or label at admissible parameters.',
      'remaining_hypotheses':['nonnegative K and its physical operator bound','K and the four geometric radii are at or below the published bounds','phase vector in the indicated window'],
      'covers_fourier_seed_enclosures':False,'inputs_reproduced_in_fresh_materialization':{str(r):sha(fresh/r) for r in rels},'cells':cells}
 (w/receipt).write_text(json.dumps(rec,indent=2)+'\n')
 para='原版 SC175 连续定理 `PilotSlabs.covered` 已在 Lean 4.35 通过三公理审计。对第一、第二根坐标为 (0,0)、(0,1)、(0,2)、(0,8) 的四个相位子区，只要算子与半径满足原定理的界，区内每个实相位向量都满足发布的 Stage C 覆盖结论。四个原始物理判定及其导入对象已核对。这些坐标编号的是相位树子区；四个种子球的局部排除仍等完整半径定理。[连续定理](sources/no-four-mubs/sc175/PilotSlabs.lean) · [原始输入与输出](notes/sc175-four-continuous-slabs.json)\n\n'
 para=para.replace('；','。')
 h=(w/hand).read_text();mark='## 上一轮交接时的结果';assert h.count(mark)==1
 if para not in h:(w/hand).write_text(h.replace(mark,para+mark))
 files=list(map(str,[lib,generator,receipt,hand]))
 for args in (['add','--',*files],['diff','--cached','--check','--',*files],
              ['commit','--only','-qm','mub6: lift four original SC175 physical decisions to continuous phase-slab coverage','--',*files]):
  subprocess.run(['git',*args],cwd=w,check=True)
print('Four native continuous SC175 windows, with all raw phase inputs reproduced and original imported objects bound.')
