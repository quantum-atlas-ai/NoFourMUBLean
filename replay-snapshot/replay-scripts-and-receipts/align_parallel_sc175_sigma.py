"""Use the same 36 source-coordinate reductions with the existing library roots of the shared and factored releases."""
from pathlib import Path
from continue_proofs_dec03 import t,w,native,build,done
from split_sc175_sigma import proofs,OPTIONS,NAMESPACE
import concurrent.futures,hashlib,json,time
import complete_shared_radius
source=t/'four-source-checkout-for-continuous-slab/kernel_atlas/lean/KernelAtlas/X/SC175'
orig=(source/'Sigma.lean').read_text();mods=proofs(source)
opening=f'namespace {NAMESPACE}\n';closing='\nend '+NAMESPACE
def body(n):
    return mods[n].split(opening,1)[1].split('open Hadamard6 NoFourMUBs.KernelAtlas\n\n',1)[1].rsplit(closing,1)[0]
prefix=mods['SigmaData'].rsplit(closing,1)[0]
text=prefix+'\n\n'+OPTIONS+'open Hadamard6\n\n'+'\n\n'.join(body(k) for k in ['SigmaOperator','SigmaCell',*(f'SigmaRows.Row{i}{j}' for i in range(6) for j in range(6)),'Sigma'])+closing+'\n'
def install(p):
 f=p/'kernel_atlas/lean/KernelAtlas/X/SC175/Sigma.lean';old=f.read_text()
 if old==text:return
 assert old==orig and all(s in text for s in ['theorem sigmaOK_ :','theorem e0OK_ :','theorem j1OK_ :'])
 tmp=f.with_suffix('.lean.new');tmp.write_text(text);tmp.replace(f)
 print('Installed exact coordinate-wise reductions',p.name,hashlib.sha256(text.encode()).hexdigest(),flush=True)
def stage(k,p,ms,mem=4):
 try:build(k,p,ms,max(mem,10))
 except RuntimeError:
  log=(t/(k+'.log')).read_text().lower()
  if not any(s in log for s in ('memory consumption','memory_exception','out of memory','oom-kill')):raise
  build(k,p,ms,14)
def shared():
 flag=t/'shared-release-geometry.exit';log=t/'shared-release-geometry.log'
 # The first 6-GiB attempt ended before Sigma. Allow the new native run to finish before touching its source.
 while True:
    if done('shared-release-geometry'):return
    if flag.is_file() and log.is_file() and flag.stat().st_mtime_ns>=log.stat().st_mtime_ns and 'Sigma.lean:34' in log.read_text():break
    time.sleep(20)
 install(complete_shared_radius.geometry)
 complete_shared_radius.build=stage
 complete_shared_radius.main()
# The factored release is still checking Tangent2L, the label graph and Cell00_04; these do not import Sigma.
if not done('factored-release-dense04'):
 install(native)
shared()
