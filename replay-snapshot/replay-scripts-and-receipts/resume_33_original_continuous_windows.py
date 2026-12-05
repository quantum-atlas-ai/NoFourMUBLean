from continue_proofs_dec03 import t,build
import json,hashlib
n='sc175-continuous-cohort-Windows33';g=t/'sc175-native-shared-geometry'
assert 'lean::memory_exception' in (t/(n+'.log')).read_text() and (t/'shared-geometry-source-binding.json').is_file()
try:build(n,g,['SC175Consumer.Windows33'],10)
except RuntimeError:
    if 'memory consumption' not in (t/(n+'.log')).read_text():raise
    build(n,g,['SC175Consumer.Windows33'],14)
setup=json.loads((g/'.lake/build/ir/SC175Consumer/Windows33.setup.json').read_bytes())['importArts']
mod='KernelAtlas.SC175Replay.Windows33';objects=[g/x for grp in setup[mod] for x in grp if x.endswith('.olean')]
cert=json.loads((t/'../mub6-single-pursuit-20261203/pursuits/mub6/notes/sc175-windows33.json').read_bytes())
assert len(objects)==1 and hashlib.sha256(objects[0].read_bytes()).hexdigest()==cert['module_olean_sha256']
