"""Audit the indexed theorem at the true four radii separately from the four scalar arithmetic checks."""
from pathlib import Path
import fcntl,json,hashlib,subprocess,os,sys,time,re,shutil
w,t,e=map(Path,sys.argv[1:4]);p=t/'group00-geometry-qa';rel=Path('MUB6Joint/Mixed/Group00Caps.lean');src=p/rel
obj=p/'.lake/build/lib/lean'/rel.with_suffix('.olean');decl='MUB6Joint.MixedFourier.PilotCaps.covers'
def accepted():
 tr=obj.with_suffix('.trace')
 if not obj.exists() or not tr.exists():return None
 d=json.loads(tr.read_bytes());msg=' '.join(x['message'] for x in d['log']);v=re.search("'"+re.escape(decl)+r"' depends on axioms: \[([^\]]*)\]",msg)
 if d['synthetic'] or v is None:return None
 a=[s.strip() for s in v[1].split(',')];assert set(a)<={'propext','Classical.choice','Quot.sound'}
 return a
while not accepted() and not (t/'pilot-c1-caps-repaired.exit').exists():time.sleep(10)
if not accepted():
 assert (t/'pilot-c1-caps-repaired.exit').read_text().strip()!='0'
 backup=t/'group00-caps-at-four-repaired-initial.lean';shutil.copy2(src,backup);shutil.copy2(t/'Group00Caps.linear.lean',src)
 env=dict(os.environ,TMPDIR=str(t),XDG_RUNTIME_DIR='/run/user/1002',DBUS_SESSION_BUS_ADDRESS='unix:path=/run/user/1002/bus',QATLIB_POOL_WAIT_TIMEOUT='172800');key='pilot-caps-at-source-radii'
 with (t/(key+'.log')).open('w') as f:
  rc=subprocess.call([e,'run','--no-prepare','--allow-local-heavy','--jobs','1','--lean-threads','1','--memory-budget','4GiB','--local-pool-cpu','4','--local-pool-mib','24576','--module-timeout','21600','--stage-timeout','604800','--','lake','build','MUB6Joint.Mixed.Group00Caps'],cwd=p,env=env,stdout=f,stderr=subprocess.STDOUT)
 (t/(key+'.exit')).write_text(str(rc)+'\n')
 if rc:sys.exit(rc)
axs=accepted();assert axs
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest();info={'module':'MUB6Joint.Mixed.Group00Caps','theorem':decl,'source_sha256':sha(src),'object_sha256':sha(obj),'axioms':axs}
dst=Path('pursuits/mub6/formalization/joint')/rel;receipt=Path('pursuits/mub6/notes/fourier-group00-boundary-spheres.json');hand=Path('pursuits/mub6/HANDOVER.md')
with (t/'local-delivery.lock').open('a') as lock:
 fcntl.flock(lock,fcntl.LOCK_EX);d=json.loads((w/receipt).read_bytes());assert d['distinct_checked_spheres']==858;d['indexed_at_source_radii']=info;(w/receipt).write_text(json.dumps(d,indent=2,ensure_ascii=False)+'\n')
 if (w/dst).exists():assert src.read_bytes()==(w/dst).read_bytes()
 else:shutil.copy2(src,w/dst)
 h=w/hand;s=h.read_text();needle='四个定理都只用标准三公理，全部源码符合冻结清单。';assert s.count(needle)==1;h.write_text(s.replace(needle,needle+'联合定理 `PilotCaps.covers` 已在四个包络各自原有的半径上给出相应球冠。'))
 paths=list(map(str,[dst,receipt,hand]));subprocess.run(['git','add','--',*paths],cwd=w,check=True);subprocess.run(['git','diff','--cached','--check','--',*paths],cwd=w,check=True);subprocess.run(['git','commit','--only','-qm','mub6: attach the four verified sphere covers to the radii of their actual Fourier enclosures','--',*paths],cwd=w,check=True)
print('Certified indexed coverage at the source radii',axs,flush=True)
