import psutil,signal,os,json,re,subprocess
from pathlib import Path
owned={1725333,1771726,1813023,1923052,2057809,2065818,2067818,2263601,2286155,2359484,2417073,2420489,2610204,2646374,2690197,2713255,2731432,2791921,2811809}
dirs={str(Path.cwd()),'/home/agony/.qatlas-lean-lib/tmp/mub6-certified-cubic-20261202','/home/agony/.qatlas-lean-lib/tmp/mub6-certified-cubic-20261202/.lake/mub6-joint/work/package','/home/agony/.qatlas-lean-lib/tmp/mub6-single-pursuit-20261203'}
roots=[];workers={};scopes=set();record=[]
for pid in sorted(owned):
 if not psutil.pid_exists(pid):continue
 p=psutil.Process(pid)
 assert p.ppid()==1636671 and p.cwd() in dirs and p.username()=='agony' and p.name()=='bash'
 roots.append(p)
 aux=list(dict.fromkeys(re.findall(r'([\w-]+)\.(?:log|exit|py)',p.cmdline()[-1])))
 record.append({'pid':pid,'task':aux[-8:]})
 p.suspend()
for p in roots:
 for c in p.children(recursive=True):
  try:
   assert c.username()=='agony'; workers[c.pid]=c
   g=Path(f'/proc/{c.pid}/cgroup').read_text()
   found=re.findall(r'/(qatlib-lean-build-[a-zA-Z0-9-]+\.scope)',g)
   if found:scopes.update(found)
  except (psutil.NoSuchProcess,FileNotFoundError):pass
Path('closeout-stopped.json').write_text(json.dumps({'roots':record,'active_scopes':sorted(scopes)},indent=2)+'\n')
for c in workers.values():
 try:
  if c.name()=='python3' and ('follow_polar_rerun.py' in ' '.join(c.cmdline()) or 'stage_recursive_verified.py' in ' '.join(c.cmdline())):c.terminate()
 except psutil.NoSuchProcess:pass
for s in sorted(scopes):subprocess.run(['systemctl','--user','stop',s],check=False,timeout=35)
for c in workers.values():
 try:c.terminate()
 except psutil.NoSuchProcess:pass
for p in roots:
 try:p.terminate();p.resume()
 except psutil.NoSuchProcess:pass
gone,live=psutil.wait_procs(list(workers.values())+roots,timeout=5)
for p in live:
 if p.is_running() and p.status()!=psutil.STATUS_ZOMBIE:p.kill()
print('Stopped task drivers',len(roots),'owned scopes',sorted(scopes))
