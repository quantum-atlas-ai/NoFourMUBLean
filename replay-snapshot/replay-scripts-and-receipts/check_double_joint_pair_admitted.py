"""Test the two source multiplier vectors for label (0,297), directly in the geometric checker."""
from pathlib import Path
import json,os,subprocess,sys,shutil,time
w,t,e=map(Path,sys.argv[1:4]);root=t/'sc175-pair-hints'
meta=json.loads((root/'source.json').read_bytes());assert meta['tables']['HOr']['nonzero']==8672 and meta['tables']['HUr']['nonzero']==4372
raws=[dict(json.loads((root/(n+'.json')).read_bytes())[0])[297] for n in ['HOr','HUr']]
p=t/'sc175-factored-release';path=Path('kernel_atlas/lean/KernelAtlas/X/SC175/PairReplay')
def module(kind,h):
 decl='pair0297'+kind
 return '\n'.join(['import KernelAtlas.X.SC175.L2Data','import KernelAtlas.Joint2K','import Lean.Util.CollectAxioms','','set_option autoImplicit false','set_option warningAsError true','set_option maxRecDepth 100000','set_option maxHeartbeats 0','namespace NoFourMUBs.KernelAtlas.X.SC175.PairReplay','open NoFourMUBs.KernelAtlas','','/-- The released multiplier excludes this pair of real labels with the physical '+kind+' checker. -/',f'theorem {decl} : joint{kind}B tab cfg pq t2cfg tq2',f'    (labs2.getD 0 labD) (labs2.getD 297 labD) {h} = true := by decide +kernel','',f'#print axioms {decl}','run_cmd do','  for ax in ← Lean.collectAxioms '+chr(96)*2+decl+' do','    unless #['+', '.join(chr(96)*2+n for n in ['propext','Classical.choice','Quot.sound'])+'].contains ax do','      throwError "unexpected axiom {ax}"','end NoFourMUBs.KernelAtlas.X.SC175.PairReplay',''])
for kind,h in zip('OU',raws):(root/('Pair0297'+kind+'.lean')).write_text(module(kind,h))
while not (t/'factored-release-physics.exit').exists():time.sleep(10)
if (t/'factored-release-physics.exit').read_text().strip()!='0':sys.exit('complete physical prerequisites need repair')
for f in root.glob('Pair0297*.lean'):
 dest=p/path/f.name;dest.parent.mkdir(exist_ok=True,parents=True)
 if dest.exists():assert dest.read_bytes()==f.read_bytes()
 else:shutil.copy2(f,dest)
env=dict(os.environ,TMPDIR=str(t),XDG_RUNTIME_DIR='/run/user/1002',DBUS_SESSION_BUS_ADDRESS='unix:path=/run/user/1002/bus',QATLIB_POOL_WAIT_TIMEOUT='172800')
with (t/'sc175-double-joint-pair.log').open('w') as f:
 rc=subprocess.call([e,'run','--no-prepare','--allow-local-heavy','--jobs','1','--lean-threads','1','--memory-budget','10GiB','--local-pool-cpu','4','--local-pool-mib','24576','--module-timeout','21600','--stage-timeout','604800','--','lake','build',*('KernelAtlas.X.SC175.PairReplay.Pair0297'+kind for kind in 'OU')],cwd=p,env=env,stdout=f,stderr=subprocess.STDOUT)
(t/'sc175-double-joint-pair.exit').write_text(str(rc)+'\n');sys.exit(rc)
