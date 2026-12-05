"""Resume numerical SC175 slabs from actual objects and keep the existing receipt current."""

import json
from hashlib import sha256
from pathlib import Path
import re

from continue_proofs_dec03 import build, t


project = t/'sc175-light-qa'
relative = Path('KernelAtlas/X/SC175/Subslabs')
object_dir = project/'.lake/build/lib/lean'/relative
ledger = t/'sc175-light-cell-receipt.json'
prefix = 'KernelAtlas.X.SC175.Subslabs.'
allowed = {'propext','Classical.choice','Quot.sound'}


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def audit(cell):
    obj=object_dir/(cell+'.olean')
    trace=obj.with_suffix('.trace')
    if not obj.is_file() or not trace.is_file():
        return None
    content=json.loads(trace.read_bytes())
    source=project/relative/(cell+'.lean')
    if content['synthetic'] or not any(Path(k)==source for k,_ in content['inputs']):
        return None
    a,b=map(int,cell[4:].split('_'))
    declaration=f'NoFourMUBs.KernelAtlas.X.SC175.sub2_{a}_{b}'
    log='\n'.join(item['message'] for item in content['log'])
    result=re.search(re.escape(f"'{declaration}' depends on axioms: [")+r'([^\]]*)\]',log)
    if not result:
        return None
    axs=re.findall(r'[\w.]+',result[1])
    assert set(axs)<=allowed,(declaration,axs)
    return {'theorem':declaration,'source_sha256':digest(source),'object_sha256':digest(obj),'axioms':axs}


def publish(order):
    records={}
    for words,cell in order:
        evidence=audit(cell)
        if evidence is not None:
            records[cell]={'words':words,**evidence}
    saved=ledger.with_suffix('.next')
    saved.write_text(json.dumps(records,indent=2,sort_keys=True)+'\n')
    saved.replace(ledger)
    return records


def main():
    groups=sorted((len(json.loads(path.read_bytes())['words']),path.stem)
                  for path in (t/'sc175-partitions').glob('Cell*.json'))
    assert len(groups)==144
    good=publish(groups)
    pending=[cell for _,cell in groups if cell not in good]
    failures=[]
    for start in range(0,len(pending),6):
        batch=[cell for cell in pending[start:start+6] if cell not in good]
        if not batch:
            continue
        key='sc175-light-resumed-after-stage-'+batch[0]
        try:
            build(key,project,[prefix+cell for cell in batch],4)
        except RuntimeError:
            failures.extend(cell for cell in batch if audit(cell) is None)
        good=publish(groups)
        print('SC175 numerical roots audited after batch',batch[0],len(good),flush=True)
    for cell in failures:
        if cell in good:
            continue
        try:
            build('sc175-light-resumed-individual-'+cell,project,[prefix+cell],8)
        except RuntimeError:
            print('An individual root still requires a proof repair:',cell,flush=True)
        good=publish(groups)
    assert len(good)==144, sorted(set(pending)-set(good))
    (t/'sc175-light-all-done').write_text('144\n')


if __name__ == '__main__':
    main()
