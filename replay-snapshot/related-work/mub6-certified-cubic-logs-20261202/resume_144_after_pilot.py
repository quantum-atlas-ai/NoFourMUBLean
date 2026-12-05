from pathlib import Path
import hashlib,json,sys
log=Path(sys.argv[1]); joint=Path(sys.argv[2]);new=log/'joined-pieces';old=log/'joined-hints-lean';out=joint/'MUB6Joint/Seed0Native';data=json.loads((log/'joined-pieces.json').read_text())
assert (log/'split-leaf-native1.exit').read_text().strip()=='0' and (log/'joined-pieces.exit').read_text().strip()=='0'
assert 'Built MUB6Joint.Seed0Native.SplitPilot' in (log/'split-leaf-native1.log').read_text()
pilot=(out/'SplitPilot.lean').read_text().replace('Seed0Native.SplitPilot','Seed0Native.Slab00_06')
assert pilot==(new/'Slab00_06.lean').read_text()
h=hashlib.sha256()
for a in range(12):
 for b in range(12):
  source=f'native-{a:02}-{b:02}.json';r=(new/source).read_bytes()
  assert (old/source).read_bytes()==r
  h.update(len(r).to_bytes(8,'big'));h.update(r)
assert h.hexdigest()==data['native_stream_sha256']=='4ead2e5143f0aa529e4a7c1927bd67fae6954a20a548319bef264e52a4130203'
sources=sorted(new.glob('*.lean'));assert len(sources)==145
for p in sources:
 dst=out/p.name
 assert dst.read_bytes() in [(old/p.name).read_bytes(),p.read_bytes()]
for p in sources:
 dst=out/p.name
 if dst.read_bytes()!=p.read_bytes():dst.write_bytes(p.read_bytes())
print('Staged checked chunk generator and original 326422-word traversal.')
