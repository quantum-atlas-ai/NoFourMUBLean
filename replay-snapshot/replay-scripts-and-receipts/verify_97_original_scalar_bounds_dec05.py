"""Audit each scalar certificate on the corresponding published Fourier enclosure."""
import json
import time

from assemble_actual_sc175_upper_join import JOINT, NEW, put
from continue_97_after_exact_roots_dec05 import finished
from continue_proofs_dec03 import build, t
from retain_ordered_fourier_stage import checked_inputs, read_audit

folder = t/'fourier-97-original-scalar-replay'
prefix = 'MUB6Joint.Mixed.ScalarRows'
scope = 'MUB6Joint.MixedFourier.Scalars'


def check():
    while not (finished('replay-97-original-wholeball-scalar-budgets')
              and finished('published-fourier-fit-originals-21-24')):
        time.sleep(30)
    raw = json.loads((folder/'input-sha256.json').read_bytes())
    ids = list(map(int,raw))
    assert len(set(ids))==97
    records = {}
    for left in range(0,25,5):
        names = [f'Group{j:02}' for j in range(left,left+5)]
        modules = [prefix+'.'+name for name in names]
        build(f'published-fourier-wholeball-scalar-checks-{left:02}-{left+4:02}',JOINT,modules,4)
        for group,name,module in zip(range(left,left+5),names,modules,strict=True):
            source_group = 'QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.'+name
            inputs = checked_inputs(JOINT,module,[(source_group,NEW)])
            records[name] = {
                'actual_enclosures':inputs,
                'checks': {i:read_audit(JOINT,module,f'{scope}.{name}.checked{i}')
                           for i in ids[group*4:group*4+4]},
            }
    report = {'source_input_sha256':raw,'verified_groups':records}
    put(folder/'lean-verified-97-scalar-rows.json',(json.dumps(report,indent=2)+'\n').encode())


if __name__ == '__main__':
    check()
