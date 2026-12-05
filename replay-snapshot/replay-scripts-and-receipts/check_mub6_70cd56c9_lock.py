"""Read back the unrestricted MUB6 endpoint and the concrete four-tube proof on the new lock."""
from pathlib import Path
import json
import subprocess

from continue_proofs_dec03 import t, call, build, e

p = t / 'oq-mub6-70cd56c9'
assert subprocess.check_output(['git','-C',p,'rev-parse','HEAD'],text=True).strip() ==     '45e88c9d61e294c459754afa4b498b04467f5cc3'
call('mub6-70cd56c9-prepare', [e,'prepare','--project',p,'--jobs','1','--lean-threads','1',
     '--memory-budget','4GiB','--local-pool-cpu','4','--local-pool-mib','24576','--allow-local-heavy'], p)
manifest = json.loads((p/'lake-manifest.json').read_bytes())
assert next(d['rev'] for d in manifest['packages'] if d['name']=='Qatlib') ==     '70cd56c9acc34b252bae8bc44fa8ed7329d655c2'
for entry in manifest['packages']:
    pkg = p/'.lake/packages'/entry['name']
    head = subprocess.check_output(['git', '-C', pkg, 'rev-parse', 'HEAD'], text=True).strip()
    if head != entry['rev']:
        raise ValueError(f'lock mismatch in {entry["name"]}')
probe = p/'.lake/Mub6LockReadback.lean'
probe.write_text('''import QatlibOpenQuestions.OpenQuestions.MUB6.CompleteAtlasMaximum
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierTube.Affine
import QatlibOpenQuestionsTests.MUB6PublishedFourierEdgeRegression
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

#check QatlibDev.OpenQuestions.MUB6.greatest_complete_iff_no_atlas_quartet
#print axioms QatlibDev.OpenQuestions.MUB6.greatest_complete_iff_no_atlas_quartet
#print axioms QatlibOpenQuestions.MUB6.FourierTube.Group00.original_tubes

run_cmd do
  for thm in [``QatlibDev.OpenQuestions.MUB6.greatest_complete_iff_no_atlas_quartet,
      ``QatlibOpenQuestions.MUB6.FourierTube.Group00.original_tubes] do
    for ax in ← Lean.collectAxioms thm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{thm} depends on {ax}"
''')
build('mub6-70cd56c9-formal-targets', p, ['QatlibOpenQuestions.OpenQuestions.MUB6.CompleteAtlasMaximum',
      'QatlibOpenQuestions.OpenQuestions.MUB6.FourierTube.Affine',
      'QatlibOpenQuestionsTests.MUB6PublishedFourierEdgeRegression'], 4)
call('mub6-70cd56c9-transitive-axioms', [e,'run','--no-prepare','--allow-local-heavy','--jobs','1',
     '--lean-threads','1','--memory-budget','4GiB','--local-pool-cpu','4','--local-pool-mib','24576',
     '--stage-timeout','604800','--','lake','--no-build','lean',probe], p)
replay = t / 'mub6-70cd56c9-source-replay'
replay.mkdir(exist_ok=True)
affine = 'QatlibOpenQuestions/OpenQuestions/MUB6/FourierTube/Affine.lean'
call('mub6-70cd56c9-affine-fresh-source', [e,'run','--no-prepare','--allow-local-heavy','--jobs','1',
     '--lean-threads','1','--memory-budget','4GiB','--local-pool-cpu','4','--local-pool-mib','24576',
     '--stage-timeout','604800','--','lake','--no-build','lean',affine,'--','-o',replay / 'Affine.olean'], p)
