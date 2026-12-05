"""Read the pinned handover table in a separate local project, then verify the four chart discriminants."""
from pathlib import Path
import hashlib,os,json,shutil,subprocess,sys,time
d,w,t,e=map(Path,sys.argv[1:5])
assert (d/'AGENTS.md').read_bytes()==(w/'AGENTS.md').read_bytes()
snap=t/'snapshot';index=json.loads((snap/'MANIFEST.json').read_bytes())
def put(src,dst,reference=None):
    if reference is not None:assert hashlib.sha256(src.read_bytes()).hexdigest()==index[reference],reference
    if dst.exists():assert dst.read_bytes()==src.read_bytes(),dst
    else:
        dst.parent.mkdir(parents=True,exist_ok=True)
        shutil.copy2(src,dst)
for src in (snap/'oq/QatlibOpenQuestions/OpenQuestions/MUB6').rglob('*.lean'):
    if not (src.name.startswith('SeedAtlasLaurent') or src.parent.name=='SeedAtlasLaurentStages' or src.name=='SeedAtlasSourceFourierBound.lean'):continue
    put(src,d/src.relative_to(snap/'oq'),str(src.relative_to(snap)))
project=d/'.lake/mub6-joint/work/package';project.mkdir(parents=True,exist_ok=True)
up=d/'.lake/mub6-upstream'
subprocess.run([sys.executable,'-B',str(d/'pursuits/mub6/sources/no-four-mubs/materialize.py'),'--joint','--split-sc175',str(up)],cwd=d,check=True)
kit=d/'pursuits/mub6/formalization/joint'
for name in ['lean-toolchain','lake-manifest.json','lakefile.toml']:put(kit/name,project/name)
for name in ['FourierPhaseGrid','FourierTableChecks','FourierMatched']:
    path=Path('MUB6Joint')/(name+'.lean')
    put(snap/'joint'/path,project/path,'joint/'+str(path))
for src in (t/'pilot-strict-charts').glob('*.lean'):
    put(src,project/'MUB6Joint/FourierPilot'/src.name)
env=dict(os.environ,TMPDIR=str(t),XDG_RUNTIME_DIR='/run/user/1002',DBUS_SESSION_BUS_ADDRESS='unix:path=/run/user/1002/bus',QATLIB_POOL_WAIT_TIMEOUT='172800')
def call(key,cmd):
    with (t/(key+'.log')).open('w') as out:rc=subprocess.call(cmd,cwd=project,env=env,stdout=out,stderr=subprocess.STDOUT)
    (t/(key+'.exit')).write_text(str(rc)+'\n');print(key,rc,flush=True)
    return rc
base=[str(e),'--project','.']
res=['--allow-local-heavy','--jobs','1','--lean-threads','1','--memory-budget','4GiB','--local-pool-cpu','4','--local-pool-mib','24576','--module-timeout','21600','--stage-timeout','604800']
def build(key,mods):return call(key,base+['run','--no-prepare',*res,'--','lake','build',*mods])
if call('strict-qa-prepare',base+['prepare',*res]):sys.exit(1)
prefix='QatlibOpenQuestions.OpenQuestions.MUB6.'
if build('strict-qa-laurent',[prefix+'SeedAtlasLaurentTable',prefix+'SeedAtlasSourceFourierBound']):sys.exit(1)
targets=[f'MUB6Joint.FourierPilot.Seed{i}Physical' for i in [2346,2569,2598,2634]]
if build('strict-qa-four-physical',targets):sys.exit(1)
if build('strict-qa-control-2728',['MUB6Joint.FourierPilot.Seed2728Physical']):sys.exit(1)
