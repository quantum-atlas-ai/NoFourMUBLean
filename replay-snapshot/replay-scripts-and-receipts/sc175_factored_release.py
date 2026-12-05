"""Test the lightweight checker inside the full pinned upstream, with its original geometric soundness proofs."""
from pathlib import Path
import hashlib,json,os,subprocess,sys,shutil,time
w,t,e=map(Path,sys.argv[1:4]);q=t/'sc175-factored-release';small=t/'sc175-light-qa';patch=t/'sc175-light-full-overlay';up=t.parent/'mub6-intake-20261201/no-four';release='827b48379bf52fc0272654afe54f682f7eb77036'
subprocess.run([sys.executable,'-B',str(w/'pursuits/mub6/sources/no-four-mubs/materialize.py'),'--joint','--split-sc175',str(q)],check=True,cwd=w)
lean=q/'kernel_atlas/lean';root=lean/'KernelAtlas/X/SC175';meta=json.loads((t/'sc175-concat-fingerprints.json').read_bytes());light=small/'KernelAtlas/X/SC175'
for f in sorted((patch/'KernelAtlas').rglob('*.lean')):
 rel=f.relative_to(patch);dst=lean/rel
 if 'SC175Replay' not in rel.parts:
    assert dst.read_bytes()==subprocess.check_output(['git','-C',str(up),'show',release+':kernel_atlas/lean/'+str(rel)])
 dst.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(f,dst)
shutil.copy2(light/'PackedSteps.lean',root/'PackedSteps.lean');shutil.copy2(light/'ReplaySteps.lean',root/'ReplaySteps.lean')
assert 'import Lean.Elab.Command' in (root/'ReplaySteps.lean').read_text()
data=t/'sc175-segmented/KernelAtlas/X/SC175';phys=t/'sc175-physical-segments'
shutil.copytree(data/'HintData',root/'HintData',dirs_exist_ok=True);shutil.copytree(data/'HintParts',root/'HintParts',dirs_exist_ok=True)
def bounded(p,dst):
 text=p.read_text().replace('import KernelAtlas.X.SC175.L2Data','import KernelAtlas.SC175Replay.Data').replace('import KernelAtlas.Tangent2L\n','')
 i=text.index('set_option autoImplicit');dst.parent.mkdir(exist_ok=True,parents=True);dst.write_text('import Lean.Elab.Command\n'+text[:i]+'local notation "ℕ" => Nat\n'+text[i:])
for f in sorted((root/'Subslabs').glob('Cell*.lean')):
 if f.stem in meta:
    for b in (phys/'PhysicalParts'/f.stem).glob('*.lean'):bounded(b,root/'PhysicalParts'/f.stem/b.name)
    bounded(phys/'Subslabs'/f.name,f)
 else:
    text=f.read_text();i=text.index('namespace NoFourMUBs.KernelAtlas.X.SC175')
    f.write_text('import KernelAtlas.SC175Replay.Data\nimport KernelAtlas.Pack\nimport Lean.Util.CollectAxioms\n\nlocal notation "ℕ" => Nat\n'+text[i:])
assert (t/'color-six-accepted.json').exists()
shutil.copytree(t/'sc175-color-proof/KernelAtlas/X/SC175/ColorCertificate',root/'ColorCertificate')
shutil.copy2(t/'ColorReleased.lean',root/'ColorCertificate/Released.lean')
color=json.loads((t/'sc175-color-graph-consumer-hashes.json').read_bytes());sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(root/'Graph2.lean')==color['before']
wg=w/'.lake/mub6-upstream/kernel_atlas/lean/KernelAtlas/X/SC175/Graph2.lean';assert sha(wg)==color['after'];shutil.copy2(wg,root/'Graph2.lean')
print('The real geometry imports all 975 source-bound numerical definitions; then checks the original subL soundness.',flush=True)
env=dict(os.environ,TMPDIR=str(t),XDG_RUNTIME_DIR='/run/user/1002',DBUS_SESSION_BUS_ADDRESS='unix:path=/run/user/1002/bus',QATLIB_POOL_WAIT_TIMEOUT='172800')
res=['--allow-local-heavy','--jobs','1','--lean-threads','1','--memory-budget','4GiB','--local-pool-cpu','4','--local-pool-mib','24576','--module-timeout','21600','--stage-timeout','604800']
def call(key,args):
 with (t/(key+'.log')).open('w') as f:rc=subprocess.call([str(e),'--project','.',*args],cwd=q,env=env,stdout=f,stderr=subprocess.STDOUT)
 (t/(key+'.exit')).write_text(str(rc)+'\n');print(key,rc,flush=True);return rc
if call('factored-release-prepare',['prepare',*res]):sys.exit(1)
while not any(p.read_text().strip()=='0' for p in t.glob('sc175-light-pilot*.exit')):time.sleep(5)
targets=['KernelAtlas.X.SC175.Subslabs.Cell00_01','KernelAtlas.X.SC175.L2Data','KernelAtlas.Tangent2L','KernelAtlas.X.SC175.ColorCertificate.Released']
if call('factored-release-physics',['run','--no-prepare',*res,'--','lake','build',*targets]):sys.exit(1)
# Test an independently partitioned dense released cell before scheduling its siblings.
if call('factored-release-dense04',['run','--no-prepare',*res,'--','lake','build','KernelAtlas.X.SC175.Subslabs.Cell00_04']):sys.exit(1)
sys.exit(call('factored-release-radius',['run','--no-prepare',*res,'--','lake','build','NoFourMUBs.X.Radius0175']))
