"""Apply the upstream radius theorem from its authentic factored project to the actual four, then all 97 rows."""
import hashlib,json,os,shutil,subprocess,sys,time
from pathlib import Path
w,t,e=map(Path,sys.argv[1:4]);native=t/'sc175-factored-release'
def done(flag):return (t/(flag+'.exit')).is_file() and (t/(flag+'.exit')).read_text().strip()=='0'
while not done('factored-release-radius'):
    if done('fourier97-global'):sys.exit(0)
    time.sleep(30)
if done('fourier97-global'):sys.exit(0)
assert (native/'.lake/build/lib/lean/NoFourMUBs/X/Radius0175.olean').stat().st_size
d=t.parent/'mub6-factored-endpoint-20261203';branch=subprocess.check_output(['git','-C',str(w),'rev-parse','HEAD'],text=True).strip()
if not d.exists():
 subprocess.run(['git','-C',str(w),'worktree','add','--detach',str(d),branch],check=True)
else:
 assert (d/'.git').is_file()
 subprocess.run(['git','-C',str(d),'merge-base','--is-ancestor','b065cb13d27e217358bc14fcf86af7a993485ca5','HEAD'],check=True)
assert (d/'AGENTS.md').read_bytes()==(w/'AGENTS.md').read_bytes()
pj=d/'.lake/mub6-joint/work/package';pj.mkdir(parents=True,exist_ok=True);kit=w/'pursuits/mub6/formalization/joint'
shutil.copytree(kit/'MUB6Joint',pj/'MUB6Joint',dirs_exist_ok=True);shutil.copy2(kit/'MUB6Joint.lean',pj/'MUB6Joint.lean');shutil.copy2(kit/'lean-toolchain',pj/'lean-toolchain')
mapped=os.path.relpath(native,pj);old='../../../../.lake/mub6-upstream';config=(kit/'lakefile.toml').read_text();assert config.count(old)==1
(pj/'lakefile.toml').write_text(config.replace(old,mapped))
m=json.loads((kit/'lake-manifest.json').read_bytes());package=next(x for x in m['packages'] if x['name']=='OQMUB6Replay');assert package['dir']==old;package['dir']=mapped;(pj/'lake-manifest.json').write_text(json.dumps(m,indent=2)+'\n')
res=['--allow-local-heavy','--jobs','1','--lean-threads','1','--memory-budget','10GiB','--local-pool-cpu','4','--local-pool-mib','24576','--module-timeout','21600','--stage-timeout','604800']
env=dict(os.environ,TMPDIR=str(t),OPENBLAS_NUM_THREADS='1',XDG_RUNTIME_DIR='/run/user/1002',DBUS_SESSION_BUS_ADDRESS='unix:path=/run/user/1002/bus',QATLIB_POOL_WAIT_TIMEOUT='172800')
def call(key,args):
 if done(key):
  return
 previous=t/(key+'.log')
 if previous.is_file() and previous.stat().st_size:
  old=t/'earlier-interrupted-builds'/(key+'-'+str(time.time_ns())+'.log')
  old.parent.mkdir(exist_ok=True);shutil.copy2(previous,old)
 with previous.open('w') as log:rc=subprocess.call([str(e),'--project','.',*args],cwd=pj,env=env,stdout=log,stderr=subprocess.STDOUT)
 (t/(key+'.exit')).write_text(str(rc)+'\n');print(key,rc,flush=True)
 if rc:sys.exit(rc)
def build(key,modules):call(key,['run','--no-prepare',*res,'--','lake','build',*modules])
call('factored-joint-prepare',['prepare','--offline',*res])
build('factored-group00',['MUB6Joint.Mixed.FourierGroup00'])
assert 'group00_excludes' in (t/'factored-group00.log').read_text()
scalars=d/'QatlibOpenQuestions/OpenQuestions/MUB6/FourierSeedEnclosures';subprocess.run([sys.executable,'-B',str(d/'pursuits/mub6/experiments/export_fourier_seed_enclosures.py'),str(scalars)],env=env,cwd=d,check=True)
candidate=t/'generated-97-candidate';files=list(candidate.glob('*.lean'));assert len(files)==26 and all((scalars/f.name).read_bytes()==f.read_bytes() for f in files)
mixed=pj/'MUB6Joint/Mixed';shutil.copy2(t/'Fourier97.lean',mixed/'Fourier97.lean')
build('factored-all97',['QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Whole','MUB6Joint.Mixed.Fourier97'])
charts=mixed/'ChartRows';subprocess.run([sys.executable,'-B',str(d/'pursuits/mub6/experiments/export_fourier_chart_rows.py'),str(charts)],cwd=d,env=env,check=True)
assert (charts/'Group00.lean').read_bytes()==(w/'pursuits/mub6/formalization/joint/MUB6Joint/Mixed/ChartRows/Group00.lean').read_bytes()
shutil.copy2(t/'FourierCoverage.lean',mixed/'FourierCoverage.lean')
build('factored-global97',['MUB6Joint.Mixed.FourierCoverage'])
