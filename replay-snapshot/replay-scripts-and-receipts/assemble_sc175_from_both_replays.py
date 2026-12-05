"""Assemble released SC175 root proofs from both exact-source Lake projects."""
from hashlib import sha256
import json
from pathlib import Path
import time

from assemble_sc175_continuous_from_numeric import COORDINATES, LIB, MARK, NUMBERS, PREFIX, generate, write
from continue_proofs_dec03 import build, done, t

TAIL = t / 'sc175-light-tail-replay'
REPLAY = 'sc175-all-original-root-pairs-light'
ROOTS = 'KernelAtlas.SC175Replay.AllRootChecks'
CACHE = Path.home() / '.elan/toolchains/leanprover--lean4---v4.35.0/lake/cache/artifacts'
ROOT_DIR = LIB / 'Subslabs'
LEDGER = t / 'sc175-union-exact-accepted-roots.json'
TAIL_RECEIPT = TAIL / 'verified-tail-receipts.json'


def read(path):
    return json.loads(path.read_bytes())


def sha(path):
    return sha256(path.read_bytes()).hexdigest()


def fresh_artifact(project, cell, theorem):
    obj = project / '.lake/build/lib/lean' / ROOT_DIR / (cell + '.olean')
    trace = obj.with_suffix('.trace')
    if not trace.is_file():
        return None
    data = read(trace)
    if data['synthetic'] or not any(f"'{theorem}' depends on axioms: [propext]" in x['message'] for x in data['log']):
        return None
    source = project / ROOT_DIR / (cell + '.lean')
    assert any(p == str(source) for p,_ in data['inputs']), cell
    name, = [name for name in data['outputs']['o'] if name.endswith('.olean')]
    hit = CACHE / name
    if not hit.is_file():
        return None
    hit_hash = sha(hit)
    if obj.exists():
        assert sha(obj) == hit_hash
    return hit_hash


def select(previous):
    tail = read(TAIL_RECEIPT) if TAIL_RECEIPT.is_file() else {}
    chosen={}
    for i,j in COORDINATES:
        cell=f'Cell{i:02d}_{j:02d}'
        theorem=f'{PREFIX}.sub2_{i}_{j}'
        primary_source=NUMBERS / ROOT_DIR / (cell + '.lean')
        source_hash=sha(primary_source)
        if cell in previous:
            assert previous[cell]['source_sha256'] == source_hash
            chosen[cell] = previous[cell]
            continue
        if primary_artifact:=fresh_artifact(NUMBERS,cell,theorem):
            chosen[cell]={'owner':'primary','source_sha256':source_hash,'olean_sha256':primary_artifact}
            continue
        if cell in tail:
            proof=tail[cell]
            assert proof['theorem'] == theorem and proof['source_sha256'] == source_hash
            assert proof['axioms'] == ['propext']
            for rel,digest in proof['source_files'].items():
                assert sha(NUMBERS / rel) == digest == sha(TAIL / rel)
            expected=fresh_artifact(TAIL,cell,theorem)
            assert expected is not None and expected == proof['olean_sha256']
            chosen[cell]={'owner':'tail','source_sha256':source_hash,'olean_sha256':expected}
    return chosen


def save(data):
    scratch=LEDGER.with_suffix('.next')
    scratch.write_text(json.dumps(data,indent=2)+'\n')
    scratch.replace(LEDGER)


def verified_imports(proofs):
    ir=NUMBERS / '.lake/build/ir'
    setup=read(ir/'KernelAtlas/SC175Replay/AllRootChecks.setup.json')['importArts']
    for cell,proof in proofs.items():
        module='KernelAtlas.X.SC175.Subslabs.'+cell
        target,=[NUMBERS/f for group in setup[module] for f in group if f.endswith('.olean')]
        assert sha(target)==proof['olean_sha256'],cell
    return {cell:proof['olean_sha256'] for cell,proof in proofs.items()}


def assemble():
    numbers,_=generate()
    previous=read(LEDGER) if LEDGER.is_file() else {}
    while True:
        if done(MARK):
            return
        proofs=select(previous)
        if proofs!=previous:
            save(proofs)
            print(len(proofs),'exact sources bound to audited original root objects',flush=True)
        previous=proofs
        if len(proofs)==144:
            break
        time.sleep(45)
    write(NUMBERS/'KernelAtlas/SC175Replay/AllRootChecks.lean',numbers)
    build(REPLAY,NUMBERS,[ROOTS],4)
    imported=verified_imports(proofs)
    write(t/'sc175-all-root-imports-from-both-replays.json',json.dumps(imported,indent=2)+'\n')
    print('Verified that the continuous Stage C input imports all 144 exact checked objects.',flush=True)


if __name__=='__main__':
    assemble()
