"""Place each set of twenty-four original-angle checks and their radius comparison in its own Lake target."""
from pathlib import Path
import shutil,re,sys,os,subprocess,time
t=Path(__file__).resolve().parent;src=t/'pilot-signed-physical';rel=Path('MUB6Joint/SideSigns');base=src/rel
p=t/'group00-geometry-qa';q=t.parent/'mub6-single-pursuit-20261203';e=t.parent/'oq-frame-hybrid-qml-generalization-tools/bin/qatlib-env'
for d in sorted(base.glob('Seed*')):
 if not d.is_dir():continue
 tag=d.name;ns='MUB6Joint.SideSigns.'+tag
 imports=['MUB6Joint.SideSigns.Bounds','QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group00','Mathlib.Tactic.FinCases','Lean.Util.CollectAxioms']
 allf=[d/'Data.lean',*sorted(d.glob('Trig*.lean')),*sorted(d.glob('Bind*.lean')),d/'Result.lean']
 text=['\n'.join('import '+z for z in imports),'','set_option autoImplicit false','set_option warningAsError true','set_option maxRecDepth 32000','set_option maxHeartbeats 0','namespace '+ns,'open QatlibOpenQuestions.MUB6.FourierSeedReuse','open QatlibOpenQuestions.MUB6.SeedAtlas.Trig','']
 for f in allf:
  raw=f.read_text();a=raw.index('namespace '+ns+'\n')+len('namespace '+ns+'\n');b=raw.index('end '+ns+'\n',a)
  body='\n'.join(x for x in raw[a:b].splitlines() if not x.startswith('open ')).strip()
  # The Fourier phase witness and the trig double-angle witness have distinct names.
  body=body.replace(' : Witness where',' : QatlibOpenQuestions.MUB6.SeedAtlas.Trig.Witness where')
  text.extend([body,''])
 text.extend(['end '+ns,'']);(base/(tag+'.lean')).write_text('\n'.join(text))
def stage(path):
 dest=p/path;dest.parent.mkdir(parents=True,exist_ok=True);f=src/path
 if dest.exists():assert dest.read_bytes()==f.read_bytes()
 else:shutil.copy2(f,dest)
for f in base.glob('*.lean'):stage(f.relative_to(src))
env=dict(os.environ,TMPDIR=str(t),XDG_RUNTIME_DIR='/run/user/1002',DBUS_SESSION_BUS_ADDRESS='unix:path=/run/user/1002/bus',QATLIB_POOL_WAIT_TIMEOUT='172800',PATH=os.pathsep.join([str(e.parent),str(Path.home()/'.elan/bin'),os.environ['PATH']]))
def run(tag,targets):
 with (t/(tag+'.log')).open('w') as out:
  rc=subprocess.call([e,'run','--no-prepare','--allow-local-heavy','--jobs','1','--lean-threads','1','--memory-budget','4GiB','--local-pool-cpu','4','--local-pool-mib','24576','--module-timeout','21600','--stage-timeout','604800','--','lake','build',*targets],cwd=p,env=env,stdout=out,stderr=subprocess.STDOUT)
 (t/(tag+'.exit')).write_text(str(rc)+'\n');return rc
# The 24-mode algebra and the analytic box inequality must work before admitting the full physical data.
while not any(f.read_text().strip()=='0' for f in t.glob('pilot-signed-kernel-pass*.exit')):time.sleep(10)
if run('source-signs-2346',['MUB6Joint.SideSigns.Seed2346Right','MUB6Joint.SideSigns.Seed2346Lower']):sys.exit(1)
for n in [2569,2598,2634]:
 if run(f'source-signs-{n}',[f'MUB6Joint.SideSigns.Seed{n}Right',f'MUB6Joint.SideSigns.Seed{n}Lower']):sys.exit(1)
