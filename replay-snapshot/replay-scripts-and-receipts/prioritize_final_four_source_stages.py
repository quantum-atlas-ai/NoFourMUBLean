from continue_proofs_dec03 import t,done,env
from pathlib import Path
import subprocess,sys,time
keys=['fourier-source-affine-tangent-control','fourier-source-group00-actual-admissible','fourier-source-group00-actual-ray-windows']
for k in keys:
 while not (t/(k+'.log')).exists():time.sleep(15)
 if done(k):continue
 subprocess.run([sys.executable,'-B',t/'prioritize_fourier_source_and_bars.py',k],cwd=t,env=env,check=True)
 while not done(k):
  l=t/(k+'.log');f=l.with_suffix('.exit')
  if f.exists() and f.stat().st_mtime_ns>=l.stat().st_mtime_ns and f.read_text().strip()!='0':sys.exit(0)
  time.sleep(15)
