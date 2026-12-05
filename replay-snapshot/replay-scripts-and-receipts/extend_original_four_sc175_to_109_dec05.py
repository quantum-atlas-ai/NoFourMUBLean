"""Connect the checked original window (4,11) to all four Group00 continuous consumers."""
from hashlib import sha256
import json
from time import sleep

from continue_proofs_dec03 import build, t

geometry = t/'sc175-upper-shared-geometry'
consumer = t/'sc175-upper-four-source-joint-70cd56c9'
marker = t/'sc175-window-04-11-at-published-radii.exit'
log = marker.with_suffix('.log')
receipt = t/'sc175-cell04-11-continuous-receipt.json'
while True:
    if marker.is_file() and log.is_file() and marker.stat().st_mtime_ns>=log.stat().st_mtime_ns:
        if marker.read_text().strip() != '0':
            raise RuntimeError(f'original (4,11) continuous verification failed in {log}')
        if receipt.is_file():
            break
    sleep(20)
witness = json.loads(receipt.read_bytes())
assert set(witness['original_roots']) == {'Cell04_11'}
assert witness['statement'].endswith('.At0411.recovered_at_bars')
module='SC175Consumer/AuditedBars0411'
assert sha256((geometry/(module+'.lean')).read_bytes()).hexdigest()==witness['source_sha256']
assert sha256((geometry/'.lake/build/lib/lean'/(module+'.olean')).read_bytes()).hexdigest()==witness['olean_sha256']

sources=[
    (geometry/'SC175Consumer/RecoveredBars108.lean', geometry/'SC175Consumer/RecoveredBars109.lean',
     [('import SC175Consumer.RecoveredBars107', 'import SC175Consumer.RecoveredBars108'),
      ('AuditedBars0908','AuditedBars0411'),('Extended108','Extended109'),
      ('Extended107.recovered ++ At0908.recovered','Extended108.recovered ++ At0411.recovered'),
      ('108','109','recovered.length = '),('⟨107,','⟨108,'),
      ('(9,8)','(4,11)'),('has 108','has 109'),('all 108','all 109')]),
    (consumer/'MUB6Joint/Mixed/FourPlaced108.lean', consumer/'MUB6Joint/Mixed/FourPlaced109.lean',
     [('RecoveredBars108','RecoveredBars109'),('108 checked','109 checked'),
      ('four_on_108','four_on_109'),('Extended108','Extended109')]),
]
for old,new,edits in sources:
    text=old.read_text()
    for edit in edits:
        former,later = edit[:2]
        prefix = edit[2] if len(edit)==3 else ''
        assert prefix+former in text,(old,former)
        text=text.replace(prefix+former,prefix+later)
    if new.name == "RecoveredBars109.lean":
        text = text.replace("theorem count : recovered.length = 109 := rfl", """
theorem count : recovered.length = 109 := by
  have extra : At0411.recovered.length = 1 := rfl
  simp only [recovered, List.length_append, Extended108.count, extra]""".lstrip())
        text = text.replace("(x.first.val, x.second.val) = (4,11) := rfl", """(x.first.val, x.second.val) = (4,11) := by
  have previous : Extended108.recovered.length ≤ 108 := Extended108.count.le
  simp only [recovered, List.get_eq_getElem, List.getElem_append_right previous,
    Extended108.count] <;> rfl""")
    if not new.exists() or new.read_text()!=text:
        new.write_text(text)
build('group00-four-enclosures-classified-on-109-original-windows',consumer,
      ['MUB6Joint.Mixed.FourPlaced109'],8)
