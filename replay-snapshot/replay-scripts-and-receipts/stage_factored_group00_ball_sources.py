"""Assemble finite factored operator bounds for the four original Group00 balls."""

from fractions import Fraction
from hashlib import sha256
import json

from continue_proofs_dec03 import t
from replay_remaining_group00_continuations import FROM, TO, PILOT
from stage_group00_core_frobenius_mass import emit_operator
from stage_group00_row_mass import stage as row_mass
from stage_remaining_group00_ball_jets import install
from stage_remaining_group00_spectral_boxes import NAMES

SEEDS = (2346, 2569, 2598, 2634)
BINDINGS = {
    'MixedBinding':'Mixed',
    'CubicBinding':'Cubic',
    'QuarticBinding':'Quartic',
    'JacobianBinding':'QJac',
}


def transformed(root, oldname, newname, changes=()):
    src = root / PILOT / (oldname+'.lean')
    content = src.read_text().replace(oldname,newname)
    for before, after in changes:
        assert before in content, (src,before)
        content = content.replace(before,after)
    dest = src.with_name(newname+'.lean')
    install(dest,content)
    return dest


def prepare():
    caps = json.loads((t/'group00-combined-frobenius-box-probe.json').read_bytes())
    stages = {}
    for seed in SEEDS:
        names = []
        for label, value in caps[str(seed)]['frobenius_bounds'].items():
            if NAMES[label] not in BINDINGS.values():
                continue
            cap = Fraction(value)
            row_data = row_mass(seed,label,cap)
            emit_operator(seed,label,cap,row_data,prefix='FrobeniusRowOperator',
                          unfold=('rowMass','rowWeights','entry'))
        for label, matrix in BINDINGS.items():
            changes = [(f'Frobenius{matrix}{seed}', f'FrobeniusRowOperator{matrix}{seed}')]
            if label == 'QuarticBinding':
                changes += [
                    (f'import MUB6Joint.PilotBox.MixedChannelCheck{seed}',
                     f'import MUB6Joint.PilotBox.MixedChannelCheck{seed}\nimport MUB6Joint.PilotBox.PackedQuadratic{seed}'),
                    (f'QuarticPredictor.terms MixedChannelCheck{seed}.packed q du dq',
                     f'QuarticPredictor.terms MixedChannelCheck{seed}.packed PackedQuadratic{seed}.packed du dq'),
                    (f'  rw [MixedChannelCheck{seed}.grid_eq]',
                     f'  rw [MixedChannelCheck{seed}.grid_eq, PackedQuadratic{seed}.grid_eq]'),
                ]
            dest = transformed(FROM, f'Factored{label}{seed}', f'Rowwise{label}{seed}', changes)
            names.append(dest)
        dest = transformed(FROM, f'FrobeniusCertifiedBallJets{seed}', f'RowwiseCertifiedBallJets{seed}',
                           [(f'Frobenius{name}{seed}',f'Rowwise{name}{seed}') for name in BINDINGS])
        names.append(dest)
        dest = transformed(TO,f'FrobeniusCertifiedActual{seed}',f'RowwiseCertifiedActual{seed}',
                           [(f'FrobeniusCertifiedBallJets{seed}',f'RowwiseCertifiedBallJets{seed}')])
        names.append(dest)
        stages[str(seed)] = names
    matched = transformed(TO,'FrobeniusCertifiedMatched2346','RowwiseCertifiedMatched2346',
                          [('FrobeniusCertifiedActual2346','RowwiseCertifiedActual2346')])
    group = transformed(TO,'FrobeniusCertifiedGroup00','RowwiseCertifiedGroup00',
                        [('FrobeniusCertifiedMatched2346','RowwiseCertifiedMatched2346')] +
                        [(f'FrobeniusCertifiedActual{seed}',f'RowwiseCertifiedActual{seed}') for seed in SEEDS[1:]])
    stages['2346'].append(matched)
    stages['group00'] = [group]
    source_hashes = {seed: {p.name:sha256(p.read_bytes()).hexdigest() for p in paths}
                     for seed, paths in stages.items()}
    (t/'original-group00-factored-rowwise-consumers.json').write_text(
        json.dumps(source_hashes, indent=2)+'\n')
    print('All four factored original balls, the 2346 slot and the four-index consumer are staged.',flush=True)


if __name__ == '__main__':
    prepare()
