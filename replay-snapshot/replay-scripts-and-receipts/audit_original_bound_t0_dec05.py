"""Record which actual Lean artifacts the two reciprocal global cap transfers use."""

from pathlib import Path
from hashlib import sha256
import json
import re
import sys
import time

from assemble_actual_sc175_upper_join import JOINT, NEW
from continue_proofs_dec03 import t
from continue_97_after_exact_roots_dec05 import finished
from retain_ordered_fourier_stage import checked_inputs, module_path, read_audit

PREFIX = 'MUB6Joint.Mixed.'
PILOT = 'MUB6Joint.MixedFourier.Pilot.'
EXPECTED = [
    ('pilot-two-original-bound-t0-targets-current-lock', PREFIX+'Group00BoundT0',
     ['cap2346to2598', 'cap2598to2346']),
    ('global-maximum-with-178-original-pilot-transfers-current-lock', PREFIX+'Group00BoundT0Global',
     ['greatest_from_other_caps']),
]


def checked_attempt(key):
    mark = t/(key+'.exit')
    log = t/(key+'.log')
    if mark.is_file() and log.is_file() and mark.stat().st_mtime_ns >= log.stat().st_mtime_ns:
        if not finished(key):
            raise SystemExit(f'Lean did not accept {key}; see {log}')
        return True
    return False


def main():
    manifest = json.loads((JOINT/'lake-manifest.json').read_bytes())
    qatlib = next(p['rev'] for p in manifest['packages'] if p['name']=='Qatlib')
    assert qatlib == '93adf0b6c772cbd59b1197a7b3b9135548edb82f'
    data = json.loads((t/'group00-two-bound-t0-original-data.json').read_bytes())
    data['qatlib_revision'] = qatlib
    data['proofs'] = {}
    for key, mod, names in EXPECTED:
        while not checked_attempt(key):
            time.sleep(30)
        relative = module_path(mod).with_suffix('.lean')
        body = (JOINT/relative).read_bytes()
        assert body == (t/relative.name).read_bytes()
        deps = []
        for dep in re.findall(r'^import ((?:MUB6Joint|QatlibOpenQuestions)\.[\w.]+)$', body.decode(), re.M):
            owner = JOINT if dep.startswith('MUB6Joint.') else NEW
            deps.append((dep,owner))
        record = {n: read_audit(JOINT,mod,PILOT+n) for n in names}
        data['proofs'][mod] = {
            'declarations': record,
            'actual_imports': checked_inputs(JOINT,mod,deps),
        }
        outfile = t/'group00-two-bound-t0-current-lock-kernel.json'
        tmp = outfile.with_suffix('.pending')
        tmp.write_text(json.dumps(data,indent=2)+'\n')
        tmp.replace(outfile)
        print(mod, ', '.join(names), flush=True)


if __name__ == '__main__':
    main()
