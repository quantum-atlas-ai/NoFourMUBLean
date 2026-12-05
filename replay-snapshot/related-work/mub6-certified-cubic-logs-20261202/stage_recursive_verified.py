"""Stage the repaired replay after the failed old process releases the tree."""
import json,hashlib,time
from pathlib import Path
import sys
lg,joint=map(Path,sys.argv[1:])
while not (lg/'joined-recursive.exit').exists(): time.sleep(5)
assert (lg/'joined-recursive.exit').read_text().strip()=='0'
# The predecessor Lake process must be terminal before any of its sources are changed.
while not (lg/'first-seed-whole-fixed.exit').exists():time.sleep(5)
assert (lg/'first-seed-whole-fixed.exit').read_text().strip()!='0'
old=lg/'joined-fixed';new=lg/'joined-recursive';out=joint/'MUB6Joint/Seed0Native'
changes=json.loads((lg/'recursive-affected.json').read_bytes())
assert changes['words']==326422 and changes['digest']=='4ead2e5143f0aa529e4a7c1927bd67fae6954a20a548319bef264e52a4130203'
h=hashlib.sha256()
for p in sorted(old.glob('native-*.json')):
 raw=p.read_bytes();assert raw==(new/p.name).read_bytes();h.update(len(raw).to_bytes(8,'big')+raw)
assert h.hexdigest()==changes['digest']
for p in sorted(new.glob('*.lean')):
 target=out/p.name
 assert target.read_bytes() in [(old/p.name).read_bytes(),p.read_bytes()]
assert (new/'Slab00_08.lean').read_bytes()==(lg/'RecursiveSlab00_08.lean').read_bytes()
for stem in changes['changed']:
 dest=out/(stem+'.lean')
 fresh=(new/dest.name).read_bytes()
 if fresh!=dest.read_bytes():dest.write_bytes(fresh)
# Build the canonical target once. The queued pilot's second target audits that exact dependency.
small=out/'Recursive008.lean'
assert small.read_text().replace('Seed0Native.Recursive008','Seed0Native.Slab00_08')==(new/'Slab00_08.lean').read_text()
small.write_text('''import MUB6Joint.Seed0Native.Slab00_08
import Lean.Util.CollectAxioms
namespace MUB6Joint.Seed0Native.Recursive008
#print axioms Slab00_08.checked
run_cmd do
  for ax in ← Lean.collectAxioms ``Slab00_08.checked do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end MUB6Joint.Seed0Native.Recursive008
''')
print('Canonical repaired modules staged:',len(changes['changed']),flush=True)
