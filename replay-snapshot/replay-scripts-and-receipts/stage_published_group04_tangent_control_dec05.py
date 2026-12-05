from fractions import Fraction
import json
import re
import sys

from continue_proofs_dec03 import build, t

repo = t.parent / 'mub6-fourier-sc175-20261204'
sys.path.insert(0, str(repo / 'pursuits/mub6/experiments'))
from check_fourier_group00_tangent import dyadic_rows, read_atlas, squared_norm

project = t / 'group00-geometry-qa'
pilot = project / 'MUB6Joint/PilotBox'
prefix = 'MUB6Joint.PilotBox.'
seeds = (2681, 2683, 2685, 2687)
atlas = read_atlas()
bounds = json.loads((t / 'all-original-fourier-physical-tangent-inputs-dec05.json').read_bytes())['seeds']
arithmetic = (pilot / 'TangentArithmetic2346.lean').read_text()
control = (pilot / 'TangentControl2346.lean').read_text()

def lean_matrix(rows):
    items = []
    for row in rows:
        entries = ', '.join(f'({q.numerator}/{q.denominator})' for q in row)
        items.append('![' + entries + ']')
    return 'Matrix.of ![\n    ' + ',\n    '.join(items) + ']'

def replace_once(source, pattern, replacement, **kwargs):
    result, count = re.subn(pattern, lambda _match: replacement, source, **kwargs)
    assert count == 1, (pattern, count)
    return result

def render_for(index, input_source):
    return input_source.replace('2346', str(index)).replace('Group00.seed', 'Group04.seed').replace(
        'FourierSeedEnclosures.Group00', 'FourierSeedEnclosures.Group04'
    ).replace(f'MUB6Joint.PilotBox.Seed{index}', f'MUB6Joint.PilotBox.PublishedCenters.Seed{index}')

for index in seeds:
    witness = bounds[str(index)]
    assert all(witness['standard_bounds'].values())
    assert Fraction(witness['inverse_squared']) <= 16**2
    caps = witness['identity_defect_row_caps']
    assert len(caps) == 21 and sum(caps) * 2048**2 <= 2**40
    corner = lean_matrix(dyadic_rows(atlas[index]['Mth'], 4, 4))
    a = render_for(index, arithmetic).replace('import MUB6Joint.PilotBox.Group00FrameData\n', '')
    a = replace_once(a, rf'^private def m := MUB6Joint\.PilotBox\.Group00FrameData\.frame{index}$',
        '/-- The four original chart-coordinate readings for the tangent frame. -/\n'
        f'def frameCorners : Matrix (Fin 4) (Fin 4) ℚ := {corner}\n\nprivate abbrev m := frameCorners', flags=re.M)
    m = lean_matrix(witness['left_inverse_numerators'])
    a = replace_once(a, r'def inverse : Inverse := Matrix.of !\[\n.*?(?=\n\n/-- Squared Frobenius)',
                     'def inverse : Inverse := ' + m, flags=re.S)
    a = replace_once(a, r'def caps : Fin 21 → ℤ := !\[.*?\]',
                     'def caps : Fin 21 → ℤ := ![' + ', '.join(map(str,caps)) + ']')
    c = replace_once(render_for(index, control), rf'private abbrev m := Group00FrameData\.frame{index}',
                     f'private abbrev m := TangentArithmetic.Seed{index}.frameCorners')
    for name, source in ((f'TangentArithmetic{index}', a), (f'TangentControl{index}', c)):
        path = pilot / f'{name}.lean'
        if path.exists():
            assert path.read_text() == source, path
        else:
            path.write_text(source)
    print(index, 'source staged for the physical center rectangle', sum(caps), flush=True)

build('published-fourier-group04-checked-physical-tangent-controls', project,
      [prefix + f'TangentControl{index}' for index in seeds], 4)

