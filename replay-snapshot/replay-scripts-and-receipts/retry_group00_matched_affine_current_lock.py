"""Check affine representative transport at the same Qatlib revision as the Group00 consumer."""
import json
from continue_proofs_dec03 import build, t

root = t/'sc175-upper-four-source-joint'
manifest = json.loads((root/'lake-manifest.json').read_bytes())
assert next(x['rev'] for x in manifest['packages'] if x['name']=='Qatlib') == '93adf0b6c772cbd59b1197a7b3b9135548edb82f'
build('group00-matched-representative-transport-current-lock', root, [
    'MUB6Joint.Mixed.MatchedRepresentative',
], 4)
build('group00-released-affine-to-matched-chart-kernel', root, ['MUB6Joint.Mixed.AffineMatched'], 6)
