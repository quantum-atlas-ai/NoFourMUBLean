"""Audit the factored operators and put their original closed balls at the four atlas indices."""
from hashlib import sha256
import json
from pathlib import Path
import time

from continue_proofs_dec03 import build, t
from replay_remaining_group00_continuations import FROM, TO, local_closure
from stage_factored_group00_ball_sources import prepare, SEEDS

NS = 'MUB6Joint.PilotBox.'
MIXED_CHANNEL = 'group00-original-2346-factored-mixed-channel-check-kernel'


def wait(key):
    result, log = (t/(key+suffix) for suffix in ('.exit','.log'))
    while not (result.is_file() and log.is_file() and result.stat().st_mtime_ns >= log.stat().st_mtime_ns):
        time.sleep(25)
    if result.read_text().strip() != '0':
        raise RuntimeError(f'Check the Lean diagnostics for {key} in {log}')


def check(name, key, root, memory):
    module = NS+name
    build(key, root, [module], memory)
    relative = Path(*module.split('.'))
    obj = root/'.lake/build/lib/lean'/relative.with_suffix('.olean')
    source = root/relative.with_suffix('.lean')
    trace = json.loads(obj.with_suffix('.trace').read_bytes())
    assert not trace.get('synthetic'), module
    assert any(Path(p) == source for p,_ in trace['inputs']), module
    return {'module':module, 'source_sha256': sha256(source.read_bytes()).hexdigest(),
            'olean_sha256':sha256(obj.read_bytes()).hexdigest()}


def main():
    prepare()
    wait(MIXED_CHANNEL)
    records = {}
    for seed in SEEDS:
        mixed = f'RowwiseMixedBinding{seed}'
        records[str(seed)] = [
            check(mixed,f'group00-original-{seed}-rowwise-mixed-binding-kernel', FROM, 4),
            check(f'PackedQuadratic{seed}',f'group00-original-{seed}-packed-quadratic-predictor-kernel', FROM, 4),
        ]
        for family in ('CubicBinding','QuarticBinding','JacobianBinding','CertifiedBallJets'):
            target = f'Rowwise{family}{seed}'
            records[str(seed)].append(
                check(target, f'group00-original-{seed}-rowwise-{family.lower()}-kernel', FROM, 6))
        analytic = NS + f'RowwiseCertifiedBallJets{seed}'
        local_closure([analytic])
        entry = 'RowwiseCertifiedMatched2346' if seed == 2346 else f'RowwiseCertifiedActual{seed}'
        assert analytic in local_closure([NS+entry],match_existing=False), seed
        records[str(seed)].append(
            check(entry,f'group00-original-{seed}-rowwise-ball-and-atlas-kernel', TO, 6))
    group = 'RowwiseCertifiedGroup00'
    local_closure([NS+group], match_existing=False)
    records['all_four'] = check(group, 'group00-rowwise-all-original-balls-and-atlas-indices', TO, 8)
    (t/'checked-rowwise-group00-balls.json').write_text(json.dumps(records, indent=2)+'\n')


if __name__ == '__main__':
    main()
