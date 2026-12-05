"""Check the native dense (0,3) decision through the source-identical numerical theory first."""
import hashlib,json,os,subprocess,sys
from pathlib import Path
t,e=map(Path,sys.argv[1:3]);project=t/'sc175-light-qa';release=t/'sc175-factored-release/kernel_atlas/lean';root=Path('KernelAtlas/X/SC175')
files=[root/'Subslabs/Cell00_03.lean',root/'HintData/Cell00_03.lean',root/'ReplaySteps.lean',root/'PackedSteps.lean',*[f.relative_to(project) for category in ['HintParts','PhysicalParts'] for f in sorted((project/root/category/'Cell00_03').glob('*.lean'))]]
assert len(files)==40
for f in files:assert (release/f).read_bytes()==(project/f).read_bytes(),f
assert (t/'sc175-light-physical-cell04.exit').read_text().strip()=='0'
env=dict(os.environ,TMPDIR=str(t),XDG_RUNTIME_DIR='/run/user/1002',DBUS_SESSION_BUS_ADDRESS='unix:path=/run/user/1002/bus',QATLIB_POOL_WAIT_TIMEOUT='172800')
key='sc175-thin-cell03'
with (t/(key+'.log')).open('w') as f:
 rc=subprocess.call([e,'run','--no-prepare','--allow-local-heavy','--jobs','1','--lean-threads','1','--memory-budget','4GiB','--local-pool-cpu','4','--local-pool-mib','24576','--module-timeout','21600','--stage-timeout','604800','--','lake','build','KernelAtlas.X.SC175.Subslabs.Cell00_03'],cwd=project,env=env,stdout=f,stderr=subprocess.STDOUT)
(t/(key+'.exit')).write_text(str(rc)+'\n')
if rc==0:
 p=project/'.lake/build/lib/lean'/root/'Subslabs/Cell00_03.olean';log=json.loads(p.with_suffix('.trace').read_bytes())
 assert not log['synthetic'] and any("sub2_0_3' depends on axioms: [propext]" in v['message'] for v in log['log'])
(t/(key+'-input-hashes.json')).write_text(json.dumps({str(f):hashlib.sha256((project/f).read_bytes()).hexdigest() for f in files},indent=2)+'\n');sys.exit(rc)
