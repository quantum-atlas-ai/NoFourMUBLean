"""Record checked physical Gram derivative declarations and their direct proof imports."""
import json
import re
import shutil
from hashlib import sha256
from pathlib import Path

from continue_proofs_dec03 import t

root=t.parent/'mub6-fourier-sc175-20261204'
scratch=t/'group00-geometry-qa'
archive=root/'pursuits/mub6/formalization/joint'
notes=root/'pursuits/mub6/notes'
manifest=json.loads((scratch/'lake-manifest.json').read_bytes())
mathlib,=[dep['rev'] for dep in manifest['packages'] if dep['name']=='mathlib']

def hash_file(path):
    return sha256(path.read_bytes()).hexdigest()

proofs={}
for module, theorem in {'FirstOrderGram':'action', 'PhysicalResidual':'from_jets', 'NormalTaylor':'increment', 'RayCoefficients':'first_at_zero', 'PhysicalTaylorOrigin':('weights','unit_le','residual_zero'), 'ProjectedTensorBox':'entry_mem', 'TensorEnclosures':'checked_entry', 'DirectRateBudget':('seed2346','seed2569','seed2598','seed2634'), 'CenterJets2346':('jac_origin','residual_origin'), 'TubeOperator':'defect', 'MixedCoefficient':'column', 'TensorColumns':('cube_reindex','fourth_reindex')}.items():
    name=f'MUB6Joint.PilotBox.{module}'
    source_path=Path(*name.split('.')).with_suffix('.lean')
    source=scratch/source_path
    artifact=scratch/'.lake/build/lib/lean'/source_path.with_suffix('.olean')
    trace=json.loads(artifact.with_suffix('.trace').read_bytes())
    assert not trace['synthetic'] and any(Path(f)==source for f,_ in trace['inputs'])
    short_names = (theorem,) if isinstance(theorem, str) else theorem
    declarations = [f'{name}.{short}' for short in short_names]
    for decl in declarations:
        assert any(f"'{decl}' depends on axioms: [propext, Classical.choice, Quot.sound]" in i['message'] for i in trace['log'])
    imports={}
    setup=json.loads((scratch/'.lake/build/ir'/source_path.with_suffix('.setup.json')).read_bytes())['importArts']
    for imp in re.findall(r'^import ((?:MUB6Joint|QatlibOpenQuestions)\.[\w.]+)',source.read_text(),re.M):
        ipath=Path(*imp.split('.')).with_suffix('.lean')
        archived=(archive if imp.startswith('MUB6Joint.') else root)/ipath
        origin=scratch/ipath
        assert hash_file(origin)==hash_file(archived),(origin,archived)
        obj,=[scratch/a for group in setup[imp] for a in group if a.endswith('.olean')]
        imports[imp]={'source_sha256':hash_file(origin),'olean_sha256':hash_file(obj)}
    decls = ({'theorem': declarations[0]} if len(declarations) == 1 else {'theorems': declarations})
    proofs[name]={**decls,'source_sha256':hash_file(source),'olean_sha256':hash_file(artifact),
        'axioms':['propext','Classical.choice','Quot.sound'],'proof_imports':imports}
    shutil.copy2(source,archive/source_path)
receipt={'lean_toolchain':(scratch/'lean-toolchain').read_text().strip(),'mathlib_revision':mathlib,
    'scope':'Exact first projected Gram derivative in the integer chart columns, and the transfer of verified ray derivative bounds to the original closed parameter ball. Second-order remainder control for changes of the normal derivative along a normal coordinate. Exact reindexing of cubic and fourth-order matrices on repeated input. The mixed Gram tensor for the first derivative of the normal action along the physical predictor. Exact unit-modulus weights and the zero constant term at a genuine Hadamard center. Rational enclosure of sums of signed and reindexed physical tensors. Four checked scalar budgets with the revised normal-variation term and the original radii and phase allowances. Checked zeroth normal defect and first predictor residual of the actual center in seed 2346. Operator norm assembly of predictor-ray and normal-displacement bounds. Exact mixed Gram derivative columns in the physical projected tensor.',
    'proofs':proofs}
(notes/'fourier-physical-residual-graph.json').write_text(json.dumps(receipt,indent=2)+'\n')
