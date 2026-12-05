import hashlib,json
from continue_proofs_dec03 import t,w,e,call,build
p=t/'sc175-continuous-source-reconstruction/geometry'
call('portable-window-geometry-prepare',[e,'prepare','--offline','--allow-local-heavy','--jobs','1','--lean-threads','1','--memory-budget','4GiB','--local-pool-cpu','4','--local-pool-mib','24576'],p)
build('portable-continuous-dense04',p,['SC175Consumer'],10)
obj=p/'.lake/build/lib/lean/SC175Consumer.olean';tr=json.loads(obj.with_suffix('.trace').read_bytes())
assert not tr['synthetic'] and any("Continuous.covered04' depends on axioms: [propext, Classical.choice, Quot.sound]" in v['message'] for v in tr['log'])
setup=json.loads((p/'.lake/build/ir/SC175Consumer.setup.json').read_bytes())['importArts'];mod='KernelAtlas.X.SC175.Subslabs.Cell00_04';files=[p/x for a in setup[mod] for x in a if x.endswith('.olean')]
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
assert len(files)==1 and sha(files[0])==json.loads((t/'shared-geometry-source-binding.json').read_bytes())['imported_object_sha256']
print('The fresh archive-based geometry build imports the verified numeric object:',sha(files[0]),'and proves the continuous dense window:',sha(obj),flush=True)
