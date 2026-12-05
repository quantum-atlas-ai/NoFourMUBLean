"""Add the newly verified (9,8) continuous window to the four real Fourier tubes."""
from hashlib import sha256
import json
from pathlib import Path

from continue_proofs_dec03 import build, t

geometry = t/'sc175-upper-shared-geometry'
consumer = t/'sc175-upper-four-source-joint-70cd56c9'
audit = 'SC175Consumer/AuditedBars0908'
receipt = json.loads((t/'sc175-cell09-08-continuous-receipt.json').read_bytes())

def hash_file(path):
    return sha256(path.read_bytes()).hexdigest()

assert hash_file(geometry/(audit+'.lean')) == receipt['source_sha256']
assert hash_file(geometry/'.lake/build/lib/lean'/(audit+'.olean')) == receipt['olean_sha256']
sources = [
    (geometry/'SC175Consumer/RecoveredBars107.lean', geometry/'SC175Consumer/RecoveredBars108.lean',
     [('import SC175Consumer.RecoveredBars106', 'import SC175Consumer.RecoveredBars107'),
      ('AuditedBars0803', 'AuditedBars0908'), ('Extended107', 'Extended108'),
      ('AuditCover.recovered ++ At0803.recovered', 'Extended107.recovered ++ At0908.recovered'),
      ('107', '108', 'recovered.length = '), ('⟨106,', '⟨107,'),
      ('(8,3)', '(9,8)'), ('has 107', 'has 108'), ('all 107', 'all 108')]),
    (consumer/'MUB6Joint/Mixed/FourPlaced107.lean', consumer/'MUB6Joint/Mixed/FourPlaced108.lean',
     [('RecoveredBars107', 'RecoveredBars108'), ('107 checked', '108 checked'),
      ('four_on_107', 'four_on_108'), ('Extended107', 'Extended108')])
]
for old, new, edits in sources:
    text = old.read_text()
    for edit in edits:
        source, target = edit[:2]
        prefix = edit[2] if len(edit) == 3 else ''
        assert prefix + source in text, (old.name, prefix+source)
        text = text.replace(prefix+source, prefix+target)
    if not new.exists() or new.read_text() != text:
        new.write_text(text)

build('group00-four-enclosures-classified-on-108-original-windows',
      consumer, ['MUB6Joint.Mixed.FourPlaced108'], 8)

