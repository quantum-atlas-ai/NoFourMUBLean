"""Resume the 783 actual rows after exposing decidability of the traversals."""
from hashlib import sha256
import json
from continue_proofs_dec03 import build,t

arithmetic=t/'sc175-pure-edge-arithmetic'
geometry=t/'sc175-upper-shared-geometry'
base='KernelAtlas.Seed1Check.PhysicalPairs'
report=t/'seed1-graph-disjoint-physical-source-bindings.json'
data=json.loads(report.read_bytes())
source=arithmetic/'KernelAtlas/Seed1Check/PhysicalPairs/OrderedRows.lean'
key=str(source.relative_to(t))
assert data['source_sha256'][key]==sha256((t/'sc175-factored-release/kernel_atlas/lean/KernelAtlas/Seed1Check/PhysicalPairs/OrderedRows.lean').read_bytes()).hexdigest()
data['compatibility']={'module':base+'.OrderedRows','sha256':sha256(source.read_bytes()).hexdigest(),
                       'scope':'Expose computable decidability of segment, using the identical allNat predicate.'}
report.write_text(json.dumps(data,indent=2)+'\n')
build('seed1-physical-pairs-light-row782',arithmetic,[base+'.Rows.Row782'],4)
build('seed1-physical-pairs-light-row000',arithmetic,[base+'.Rows.Row000'],4)
build('seed1-ranked-physical-graph-light-six',arithmetic,['KernelAtlas.Seed1Check.PhysicalColor.Six'],4)
for lo in reversed(range(0,783,24)):
    build(f'seed1-physical-pairs-light-block{lo:03}',arithmetic,[base+f'.Rows.Block{lo:03}'],4)
build('seed1-stagec-consumes-the-split-physical-graph',geometry,[base+'.Stage'],8)
