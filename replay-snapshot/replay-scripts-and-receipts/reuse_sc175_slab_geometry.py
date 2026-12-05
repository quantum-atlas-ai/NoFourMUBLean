"""Feed verified numeric sub-slab objects to the actual continuous subL_sound theorem."""
from pathlib import Path
import os,shutil,json,hashlib,re,time
from continue_proofs_dec03 import t,e,env,build,call
p=t/'sc175-native-shared-geometry';q=t/'sc175-light-qa';n=t/'sc175-factored-release';p.mkdir(exist_ok=True)
def put(path,data):
 path.parent.mkdir(exist_ok=True,parents=True)
 if path.exists():assert path.read_bytes()==data,path
 else:path.write_bytes(data)
def fq(file):return '.'.join(file.with_suffix('').parts)
physical_prefix=('KernelAtlas.SC175Replay.','KernelAtlas.X.SC175.HintParts.','KernelAtlas.X.SC175.HintData.',
                 'KernelAtlas.X.SC175.PhysicalParts.','KernelAtlas.X.SC175.Subslabs.')
physical_named={'KernelAtlas.Pack','KernelAtlas.X.SC175.PackedSteps','KernelAtlas.X.SC175.ReplaySteps'}
def physical(name):return name.startswith(physical_prefix) or name in physical_named
light=set(fq(x.relative_to(q)) for x in (q/'KernelAtlas').rglob('*.lean'))
assert light and all(physical(mod) for mod in light)
# Explicit globs also make a named Lake build addressable. The same library and source names preserve the numerical build identity.
fields='\nroots = '+json.dumps([*[prefix[:-1] for prefix in physical_prefix],*sorted(physical_named)])+'\nglobs = '+json.dumps([*[prefix+'*' for prefix in physical_prefix],*sorted(physical_named)])+'\n'
put(q/'sc175-owned.toml',(q/'lakefile.toml').read_bytes()+fields.encode())
geo=set()
for f in (n/'kernel_atlas/lean/KernelAtlas').rglob('*.lean'):
 mod=fq(f.relative_to(n/'kernel_atlas/lean'))
 if physical(mod):continue
 geo.add(mod);put(p/f.relative_to(n),f.read_bytes())
assert not geo&light and 'KernelAtlas.Tangent2L' in geo
for f in (n/'lean').rglob('*.lean'):put(p/f.relative_to(n),f.read_bytes())
put(p/'lean-toolchain',(n/'lean-toolchain').read_bytes())
path=os.path.relpath(q,p)
data=(n/'lakefile.toml').read_text().replace('name = "KernelAtlas"\nsrcDir = "kernel_atlas/lean"', 'name = "KernelAtlasGeometry"\nsrcDir = "kernel_atlas/lean"\nroots = '+json.dumps(sorted(geo))+'\nglobs = '+json.dumps(sorted(geo)))
data+='\n[[require]]\nname = "Mub6LightReplay"\npath = "'+path+'"\n\n[[lean_lib]]\nname = "SC175Consumer"\n'
put(p/'lakefile.toml',data.encode())
manifest=json.loads((n/'lake-manifest.json').read_bytes())
manifest['packages'].append({'type':'path','name':'Mub6LightReplay','scope':'','dir':path,'inherited':False,'configFile':'sc175-owned.toml','manifestFile':'lake-manifest.json'})
put(p/'lake-manifest.json',(json.dumps(manifest,indent=2)+'\n').encode())
proof="""import KernelAtlas.X.SC175.L2Data
import KernelAtlas.Tangent2L
import KernelAtlas.X.SC175.Subslabs.Cell00_04
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Continuous
open Hadamard6 NoFourMUBs NoFourMUBs.StageC NoFourMUBs.KernelAtlas

private theorem params : T2ParOK cfg pq t2cfg tq2 := by decide +kernel
private theorem labels : labTreeOK labs2 labT2 408 = true := by decide +kernel

/-- Continuous Stage C coverage on the actual phase slab with first two root coordinates (0,4). -/
theorem covered04 {rH n r rF K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ z, cnorm (Qop ((1 / (2 * Real.pi)) • Pmat tab.pq) z) ≤ K * cnorm z)
    (hKb : K ≤ pq.Kbar) (hr : r ≤ pq.rbar) (hrF : rF ≤ pq.rFbar)
    (hrH : rH ≤ tq2.rHbar) (hn : n ≤ tq2.nbar)
    (β : I6 → ℝ) (h0 : β j0 = 0)
    (h1 : |β m1 - T1_0.k / 192| ≤ 2 ^ 3 / 192)
    (h2 : |β m2 - T2_4.k / 192| ≤ 2 ^ 3 / 192)
    (hβ : ∀ j, 0 ≤ β j ∧ β j ≤ 1) :
    Covered (Pmat tab.pq) (Tmat tcfg2 tq2) rH n r rF cfg.W0 (leafL labs2) β := by
  obtain ⟨hW, a, b, c, d, e⟩ := tabB_spec tabOK
  obtain ⟨_, _, r3, r4, r5⟩ := rootsOK
  have a0 : T1_0 ∈ L1 := List.mem_cons_self ..
  have b4 : T2_4 ∈ L2 := by
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
  exact subL_sound parOK params hW hK0 hK hKb hr hrF hrH hn
    (leafLH labs2 labT2 408) (leafL labs2) (leafLH_imp labs2 labT2 408 (labTree_mem labels))
    (a _ a0) (b _ b4) c d e r3 r4 r5 sub2_0_4 β h0 h1 h2 hβ

#print axioms covered04
run_cmd do
  for ax in ← Lean.collectAxioms ``covered04 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175.Continuous
"""
put(p/'SC175Consumer.lean',proof.encode())
print(len(light),'numerical source modules and',len(geo),'geometric source modules; disjoint ownership',flush=True)
call('shared-slab-geometry-prepare',[e,'prepare','--offline','--allow-local-heavy','--jobs','1','--lean-threads','1','--memory-budget','4GiB','--local-pool-cpu','4','--local-pool-mib','24576'],p)
build('shared-slab-geometry',p,['SC175Consumer'])
setup=json.loads((p/'.lake/build/ir/SC175Consumer.setup.json').read_bytes())['importArts']
slab='KernelAtlas.X.SC175.Subslabs.Cell00_04'
imports=setup[slab]
paths=[Path(x) for group in imports for x in group if isinstance(x,str) and x.endswith('.olean')]
assert len(paths)==1
if not paths[0].is_absolute():paths[0]=p/paths[0]
actual=hashlib.sha256(paths[0].read_bytes()).hexdigest()
expected=json.loads((t/'sc175-light-cell-receipt.json').read_bytes())['Cell00_04']['object_sha256']
assert actual==expected
(t/'shared-geometry-source-binding.json').write_text(json.dumps({'module':slab,'imported_object_sha256':actual,'consumer_sha256':hashlib.sha256((p/'.lake/build/lib/lean/SC175Consumer.olean').read_bytes()).hexdigest()},indent=2)+'\n')
