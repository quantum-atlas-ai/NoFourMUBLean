"""Resume local MUB6 scientific stages using existing objects and separately recorded exit gates."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor,as_completed
import datetime,fcntl,hashlib,json,os,shutil,subprocess,sys,time,traceback
t=Path(__file__).resolve().parent
w=t.parent/'mub6-single-pursuit-20261203';q=t.parent/'mub6-certified-cubic-20261202';r=t.parent/'oq-mub6-kernel-20261201';native=t/'sc175-factored-release';strict=t.parent/'mub6-fourier-strict-20261203';e=t.parent/'oq-frame-hybrid-qml-generalization-tools/bin/qatlib-env'
env=dict(os.environ,TMPDIR=str(t),XDG_RUNTIME_DIR='/run/user/1002',DBUS_SESSION_BUS_ADDRESS='unix:path=/run/user/1002/bus',QATLIB_POOL_WAIT_TIMEOUT='172800',OPENBLAS_NUM_THREADS='1',OMP_NUM_THREADS='1',PATH=os.pathsep.join([str(e.parent),str(Path.home()/'.elan/bin'),str(Path.home()/'.local/bin'),os.environ.get('PATH','/usr/local/bin:/usr/bin:/bin')]))
archive=t/'earlier-interrupted-builds';archive.mkdir(exist_ok=True)
def done(k):
 f=t/(k+'.exit');return f.exists() and f.read_text().strip()=='0'
def call(k,command,p=t):
 if done(k):return
 log=t/(k+'.log')
 if log.is_file() and log.stat().st_size:
  tag=datetime.datetime.now().strftime('%Y%m%d-%H%M%S-%f');shutil.copy2(log,archive/(k+'-'+tag+'.log'))
 with log.open('w') as out:rc=subprocess.call(list(map(str,command)),env=env,cwd=p,stdin=subprocess.DEVNULL,stdout=out,stderr=subprocess.STDOUT)
 mark=t/(k+'.exit');tmp=mark.with_suffix('.exit.new');tmp.write_text(str(rc)+'\n');os.replace(tmp,mark)
 print(datetime.datetime.now().isoformat(timespec='seconds'),k,rc,flush=True)
 if rc:raise RuntimeError(k+' failed, see '+str(log))
def build(k,p,mods,mem=4):
 call(k,[e,'run','--no-prepare','--allow-local-heavy','--jobs','1','--lean-threads','1','--memory-budget',str(mem)+'GiB','--local-pool-cpu','4','--local-pool-mib','24576','--module-timeout','43200','--stage-timeout','604800','--','lake','build',*mods],p)
def script(k,name,*args,python=sys.executable):
 call(k,[python,'-B',t/(name+'.py'),*args])
def native_sc():
 for f,v in json.loads((t/'factored-original-row-bindings.json').read_bytes()).items():
  assert hashlib.sha256((native/f).read_bytes()).hexdigest()==v['after']
 build('factored-release-physics',native,['KernelAtlas.X.SC175.Subslabs.Cell00_01','KernelAtlas.X.SC175.L2Data','KernelAtlas.Tangent2L','KernelAtlas.X.SC175.ColorCertificate.Released'])
 build('factored-release-dense04',native,['KernelAtlas.X.SC175.Subslabs.Cell00_04'])
 build('factored-release-radius',native,['NoFourMUBs.X.Radius0175'])
 script('continue-actual-radius-consumers','consume_factored_radius',w,t,e)
def group00():
 p=t/'group00-geometry-qa'
 build('pilot-c1-caps-repaired',p,['MUB6Joint.Mixed.Group00Caps','MUB6Joint.Mixed.Group00Scalars'])
 script('continued-same-corner','stage_physical_t0',w,t,e)
def first_edges():
 mod=json.loads((t/'local-graph034-binding.json').read_bytes())['modules']
 build('first-graph034-resumed',r,mod)
 script('collect-complete-first-edges','collect_graph',t,r,t/'finite-progress',34,'first-graph034-resumed')
 with (t/'local-delivery.lock').open('a') as lock:
  fcntl.flock(lock,fcntl.LOCK_EX)
  script('integrate-complete-first-edges','integrate_finite',w,r,t/'finite-progress')
def tao():
 receipt=t/'finite-progress/pursuits/mub6/notes/tao-original-refinements/named-local-continuation.json'
 for i in range(json.loads(receipt.read_bytes())['batches'][-1]['batch']+1,56):
  f=t/f'tao-local{i:03}-inputs.json'
  if not f.exists():call(f'resume-tao-inputs-{i:03}',[sys.executable,'-B',t/'snapshot/generators/stage_tao_local.py',str(i),f],r)
  k=f'tao-independent-{i:03}';build(k,r,json.loads(f.read_bytes())['job']['modules'])
  with (t/'local-delivery.lock').open('a') as lock:
   fcntl.flock(lock,fcntl.LOCK_EX)
   script(f'receipt-tao-independent-{i:03}','collect_tao',t,r,t/'finite-progress',i,k)
   script(f'integrate-tao-independent-{i:03}','integrate_finite',w,r,t/'finite-progress')
def sc_cells():
 script('continued-dense-03','priority_fourier_physical03',t,e)
def full_first():
 p=q/'.lake/mub6-joint/work/package';src=p/'MUB6Joint/Seed0Native';obj=p/'.lake/build/lib/lean/MUB6Joint/Seed0Native'
 missing=[f.stem for f in sorted(src.glob('Slab*.lean'),key=lambda x:x.stat().st_size) if not (obj/(f.stem+'.olean')).is_file()]
 for pos in range(0,len(missing),4):
  ns=missing[pos:pos+4];build('resume-first-tree-'+ns[0],p,['MUB6Joint.Seed0Native.'+n for n in ns],8)
 build('first-seed-complete-tree',p,['MUB6Joint.Seed0Native.Whole'],8)
def strict_charts():
 p=strict/'.lake/mub6-joint/work/package'
 for n in (2346,2569,2598,2634,2728):
  build(f'strict-qa-physical-{n}',p,[f'MUB6Joint.FourierPilot.Seed{n}Physical'])
 script('four-physical-charts','strict_on_actual_charts',w,t,e)
def numeric():
 script('continued-all-local-cells','verify_light_sc_cells',t,e)
def light_first():
 build('first-light-physical-1102',t/'seed0-light-qa',['MUB6Joint.Seed0Native.Slab11_02'])
def main():
 jobs=[native_sc,group00,first_edges,tao,sc_cells,full_first,strict_charts,numeric,light_first]
 guard=(t/'mub6-local-resume.lock').open('a');fcntl.flock(guard,fcntl.LOCK_EX|fcntl.LOCK_NB)
 with ThreadPoolExecutor(max_workers=len(jobs)) as pool:
  futures={}
  for action in jobs:
   futures[pool.submit(action)]=action.__name__;time.sleep(2)
  for f in as_completed(futures):
   try:f.result()
   except Exception: print(futures[f],traceback.format_exc(),flush=True)
if __name__=='__main__':main()
