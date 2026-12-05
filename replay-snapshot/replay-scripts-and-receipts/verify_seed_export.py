import hashlib,json
from pathlib import Path
import sys
t,old=map(Path,sys.argv[1:])
new=t/'seed0-reviewed'
ref=t/'snapshot/joint/MUB6Joint/Seed0Native'
changed=json.loads((t/'composed-slab-inputs.json').read_bytes())
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
aggregate=hashlib.sha256()
words=0
slabs=sorted(new.glob('Slab*.lean'))
assert len(slabs)==144 and len(changed)==33
for p in slabs:
    previous=ref/p.name
    if p.stem in changed:
        assert [sha(previous),sha(p)]==changed[p.stem],p.name
    else:
        assert p.read_bytes()==previous.read_bytes(),p.name
    native='native-'+p.stem[4:].replace('_','-')+'.json'
    raw=(new/native).read_bytes()
    assert raw==(old/'joined-recursive'/native).read_bytes(),native
    aggregate.update(len(raw).to_bytes(8,'big'))
    aggregate.update(raw)
    words+=len(json.loads(raw))
assert aggregate.hexdigest()=='4ead2e5143f0aa529e4a7c1927bd67fae6954a20a548319bef264e52a4130203' and words==326422
assert (new/'Whole.lean').read_bytes()==(ref/'Whole.lean').read_bytes()
print(words,'words,',len(slabs),'slabs,',len(changed),'child compositions,',aggregate.hexdigest())
