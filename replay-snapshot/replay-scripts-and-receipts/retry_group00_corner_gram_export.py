"""Expose the verified rational data in the public perturbation theorem statements."""
import re
import time

from continue_proofs_dec03 import t
from stage_group00_corner_gram_checks import family, main, prepare, project, basis, group, seeds

key = 'original-group00-2346-corner-grams-in-lean'
log, result = (t/(key+suffix) for suffix in ('.log','.exit'))
while not (result.is_file() and result.stat().st_mtime_ns>=log.stat().st_mtime_ns):
    time.sleep(10)
if result.read_text().strip()!='0':
    assert 'Unknown identifier `predictor`' in log.read_text()
    import json
    from stage_group00_corner_gram_checks import data, shard
    for seed in seeds:
        records = json.loads((data/f'Seed{seed}.json').read_bytes())['records']
        chosen = [row for row in records if row['kind']!='T0']
        for offset in range(0,len(chosen),4):
            path = project/basis/group/f'Seed{seed}'/f'Part{offset//4:02}.lean'
            updated = shard(seed,chosen[offset:offset+4])
            current = path.read_text()
            reverse = re.sub(r'^/-- .*? -/\ndef ',r'private def ',updated,flags=re.M)
            assert current==reverse, path
            pending = path.with_suffix('.lean.pending')
            pending.write_text(updated)
            pending.replace(path)
main()
