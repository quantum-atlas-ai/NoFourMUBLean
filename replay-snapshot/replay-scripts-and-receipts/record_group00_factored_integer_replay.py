"""Record independently repeated exact interval comparisons for the four Group00 seeds."""
from hashlib import sha256
import json

from continue_proofs_dec03 import t
import stage_factored_mixed_2346 as mixed
import stage_factored_quartic_2346 as quartic
from stage_factored_group00_remaining_jets import check_projection, physical_channels, SEEDS


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def main():
    results = {}
    for seed in SEEDS:
        _, mixed_midpoint, mixed_radius = mixed.compute(seed)
        _, _, quartic_midpoint, quartic_radius = quartic.compute(seed)
        _, other = physical_channels(seed)
        for kind, intervals in other.items():
            check_projection(seed, kind, intervals)
        columns = {'Mixed': len(mixed_midpoint[0]), 'Cubic': len(other['Cubic'][0]),
                   'Quartic': len(quartic_midpoint[0]), 'QJac': len(other['QJac'][0])}
        assert len(mixed_midpoint) == len(mixed_radius) == len(quartic_midpoint) == len(quartic_radius) == 30
        assert all(len(p)==columns['Mixed'] for p in mixed_midpoint+mixed_radius)
        assert all(len(p)==columns['Quartic'] for p in quartic_midpoint+quartic_radius)
        results[str(seed)] = {
            key: {'physical_midpoints': 30*n, 'physical_radii':30*n, 'projected_midpoints':21*n,
                  'projected_radii':21*n, 'prior_interval_sha256':digest(mixed.PILOT/f'Frobenius{key}{seed}.lean')}
            for key, n in columns.items()
        }
        print(seed, sum(columns.values())*21*2, flush=True)
    certificate = {
        'scope': 'Exact integer comparison with the projected interval inputs for the released Group00 seeds.',
        'state': 'Independent arithmetic comparison. The associated Lean interval and closed-ball proofs are being built.',
        'tangent_receipt_sha256':digest(mixed.tangent.RECEIPT),
        'quadratic_receipt_sha256':digest(mixed.quad.RECEIPT),
        'quadratic_frame_sha256':digest(mixed.tangent.JOINT/'PilotBox/QuadraticFrameData.lean'),
        'generator_sha256': {
            name: digest(t/name) for name in (
                'stage_factored_mixed_2346.py','stage_factored_quartic_2346.py',
                'stage_factored_group00_remaining_jets.py')
        },
        'seeds':results,
    }
    receipt = t/'group00-four-seeds-exact-factored-interval-replay.json'
    pending = receipt.with_suffix('.next')
    pending.write_text(json.dumps(certificate, indent=2)+'\n')
    pending.replace(receipt)


if __name__ == '__main__':
    main()
