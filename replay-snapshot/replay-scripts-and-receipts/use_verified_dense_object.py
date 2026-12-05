"""Check that the full 'subL' statement transfers through Lake's ordinary path dependency on the certified arithmetic package."""
from pathlib import Path
import hashlib,json,os,shutil,sys,subprocess
from continue_proofs_dec03 import t,e,env,build,call
p=t/'sc175-physical-consumer';p.mkdir(exist_ok=True);qa=t/'sc175-light-qa';module='KernelAtlas.X.SC175.Subslabs.Cell00_04'
orig=qa/'.lake/build/lib/lean/KernelAtlas/X/SC175/Subslabs/Cell00_04.olean'
expected=json.loads((t/'sc175-light-cell-receipt.json').read_bytes())['Cell00_04']['object_sha256']
assert hashlib.sha256(orig.read_bytes()).hexdigest()==expected
path=os.path.relpath(qa,p)
(p/'lakefile.toml').write_text('name = "Mub6NumericalImport"\nplatformIndependent = true\nallowNonModules = true\n[leanOptions]\nautoImplicit = false\n[[require]]\nname = "Mub6LightReplay"\npath = "'+path+'"\n[[lean_lib]]\nname = "MUB6PhysicalImport"\n')
manifest={'version':'1.3.0','packagesDir':'.lake/packages','packages':[{'type':'path','name':'Mub6LightReplay','scope':'','inherited':False,'dir':path,'manifestFile':'lake-manifest.json','configFile':'lakefile.toml'}],'name':'Mub6NumericalImport','lakeDir':'.lake','fixedToolchain':False}
(p/'lake-manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')
shutil.copy2(qa/'lean-toolchain',p/'lean-toolchain')
(p/'MUB6PhysicalImport.lean').write_text("""import KernelAtlas.X.SC175.Subslabs.Cell00_04
import Lean.Elab.Command
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
namespace MUB6PhysicalImport
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

/-- The imported dense checked source slab provides the exact original geometric assembly input. -/
theorem sub04 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_0 T2_4 L3 L4 L5 hs_0_4 = true :=
  sub2_0_4

#print axioms sub04
run_cmd do
  for ax in ← Lean.collectAxioms ``sub04 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end MUB6PhysicalImport
""")
call('shared-physics-prepare',[e,'prepare','--jobs','1','--lean-threads','1','--memory-budget','2GiB','--local-pool-cpu','4','--local-pool-mib','24576'],p)
build('shared-physics-sub04',p,['MUB6PhysicalImport'],2)
setup=json.loads((p/'.lake/build/ir/MUB6PhysicalImport.setup.json').read_bytes())
paths=setup['importArts'][module]
def lookup(tree):
 if isinstance(tree,list):
  for item in tree:yield from lookup(item)
 elif isinstance(tree,str):yield Path(tree)
candidates=[v for v in lookup(paths) if v.suffix=='.olean']
assert len(candidates)==1 and hashlib.sha256(candidates[0].read_bytes()).hexdigest()==expected
(t/'shared-physics-sub04-object.json').write_text(json.dumps({'module':module,'actual_imported_olean_sha256':expected,'consumer_olean_sha256':hashlib.sha256((p/'.lake/build/lib/lean/MUB6PhysicalImport.olean').read_bytes()).hexdigest()},indent=2)+'\n')
