"""Stage released Fourier Jacobian and frozen Gram checks using the same exact centers."""
from fractions import Fraction
import json
import sys
from time import sleep

from stage_published_fourier_actual_centers_dec05 import accepted
from stage_published_fourier_center_rectangles_dec05 import (
    base, branch, build, checked, gauges, install, matrix, outer, project, put, t,
)

experiments = branch/'pursuits/mub6/experiments'
sys.path.insert(0, str(experiments))
from atlas_affine_transfers import read_atlas
from export_wholeball_stored_jacobian import data


def stage(seed, group, raw):
    _, _, angles, unique, traces, bare, left = data(raw, jacobian_scale=16, left_denominator=16384)
    owner = f'{base}.FourierSeedEnclosures.{group}'
    install(owner)
    records = []
    positions = {q: i for i, q in enumerate(unique)}
    for i, angle in enumerate(unique):
        values = ', '.join('⟨'+', '.join(map(str,a))+'⟩' for a in traces[angle])
        records.append(f'private def t{i} : Short := ⟨({angle.numerator}/{angle.denominator}), {values}⟩')
    decimals = matrix([[f't{positions[q]}' for q in row] for row in angles])
    num = 6*65536*16384
    products = [[sum(a*b*16 for a,b in zip(row,col,strict=True)) for col in zip(*bare,strict=True)] for row in left]
    max_defect = max(sum(abs(int(i==j)*num-x) for j,x in enumerate(row)) for i,row in enumerate(products))
    max_left = max(sum(map(abs,row)) for row in left)
    physical = f'{group}.seed{seed}.phases'
    put('Frozen'+str(seed), ['MUB6Joint.PilotGram.Physical', owner], f'{outer}.Seed{seed}', '''open Matrix
open QatlibOpenQuestions.MUB6.SeedAtlas QatlibOpenQuestions.MUB6.FourierSeedReuse
open StoredJacobian NormalGram

''' + '\n'.join(records) + f'''

private def samples : Matrix P (Fin 6) Short := {decimals}

private def bare : Matrix K N ℤ := {matrix(bare)}

private def leftInt : Matrix N K ℤ := {matrix(left)}

private def reference (i : K) (j : N) : ℚ := (bare i j : ℚ)/(6*65536)
private def left (i : N) (j : K) : ℚ := (leftInt i j : ℚ)/16384

private theorem trace_ok : ∀ p k, (samples p k).check = true := by decide +kernel
private theorem angles_ok : ∀ p k, (samples p k).angle = angle {physical} p k := by decide +kernel
private theorem entries_ok : ∀ i j,
    reference i j = linearGram (fun i k => (samples (rowIndex i) k).coeff (isImag i)) i j := by
  decide +kernel
private theorem rank_ok : good left (fun i j => 16*reference i j) := by decide +kernel

/-- The frozen normal Gram at the original phase chart is nonsingular throughout the certified center box. -/
theorem frozen_gram (q : Matrix (Fin 6) (Fin 6) ℝ)
    (close : ∀ a b, |q a b - ({physical} a b : ℝ)| ≤ 1/131072) :
    let A := frozenJac q
    (Aᵀ*A).PosDef ∧ (Aᵀ*A).det ≠ 0 ∧ ((Aᵀ*A)⁻¹*Aᵀ)*A = 1 :=
  MUB6Joint.PilotGram.Physical.frozen_gram _ samples reference left trace_ok angles_ok entries_ok rank_ok q close

''' + checked(['frozen_gram']))
    return {'preconditioner_defect': str(Fraction(max_defect, num)),
            'left_row_sum': str(Fraction(max_left, 16384)), 'angle_count': len(unique)}


if __name__ == '__main__':
    atlas = read_atlas(branch/'pursuits/mub6/sources/no-four-mubs/seed_atlas_certificate.json.gz')['seeds']
    items = list(json.loads(gauges.read_bytes())['records'])
    results = {}
    for pos,key in enumerate(items):
        results[key] = stage(int(key), f'Group{pos//4:02}', atlas[int(key)])
        if pos%4 == 3:
            print(f'Checked exact frozen Gram arithmetic for {pos+1} seeds.', flush=True)
    path = t/'published-fourier-frozen-gram-preflight-dec05.json'
    path.write_text(json.dumps({'kernel_verified': False, 'records': results},indent=2)+'\n')
    build('published-fourier-group04-frozen-center-grams', project,
          [f'{outer}.Frozen{i}' for i in items[16:20]], 6)
