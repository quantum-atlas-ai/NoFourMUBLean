"""Generate and bind the exact output projection for seed 2346's first nonlinear T1 cap."""
from fractions import Fraction as Q
import json
from math import lcm
from pathlib import Path
import sys

run = Path(__file__).resolve().parent
worktree = run.parent / 'mub6-fourier-sc175-20261204'
experiments = worktree / 'pursuits/mub6/experiments'
sys.path.insert(0, str(experiments))
from atlas_affine_transfers import read_atlas, read_seed, inverse, matmul
from check_fourier_group00_tangent import read_normal_columns, MUB6, RECEIPT, PROPOSAL_SCALE
from check_fourier_group00_quadratic import spectral_upper


def scaled(rows):
    den = lcm(*(x.denominator for row in rows for x in row))
    return [[int(x * den) for x in row] for row in rows], den


def raw_corner(rows, cols):
    output = []
    for i in rows[1:]:
        for j in cols[1:]:
            coeff = [0] * 36
            for a, b, c in [(i, j, 1), (i, cols[0], -1), (rows[0], j, -1), (rows[0], cols[0], 1)]:
                coeff[6*a+b] += c
            output.append(coeff)
    return output


def matrix_literal(data):
    return '![' + ',\n    '.join('![' + ', '.join(map(str, row)) + ']' for row in data) + ']'


def emit(name, columns, data, description):
    return [f'/-- {description} -/', f'def {name} : Matrix (Fin 4) {columns} ℤ :=',
            '  Matrix.of ' + matrix_literal(data), '']


certificate = run.parent / 'mub6-intake-20261201/no-four/proof/seed_atlas/results/seed_atlas_certificate.json.gz'
atlas = read_atlas(certificate)
seed = 2346
cap_id = 1
record = atlas['seeds'][seed]
cap = record['caps']['caps'][cap_id]
tr = record['transfers'][cap['group_index']]
assert tr['kind'] == 'T1' and tr['g'] == 'id'
_, target_frame, target_radius, _ = read_seed(atlas['seeds'][tr['target']])
back = [[target_radius * a for a in row] for row in target_frame]
corner = raw_corner(tr['rows'], tr['cols'])
phase = matmul(inverse(back), corner)
normal_columns = read_normal_columns(MUB6/'SeedAtlasFrozenFrameData.lean', MUB6/'SeedAtlasFrozenBasisData.lean')
frame = [[column[i][j] for column in normal_columns] for i in range(6) for j in range(6)]
phase_data, phase_den = scaled(phase)
back_data, back_den = scaled(back)
assert matmul(back, phase) == corner
xden = 36 * int((MUB6/'SeedAtlasFrozenBasisData.lean').read_text().split('def denominator : ℤ := ')[1].splitlines()[0])
frame_int = [[int(x*xden) for x in row] for row in frame]
assert [[Q(n, xden) for n in row] for row in frame_int] == frame
b = json.loads(RECEIPT.read_bytes())['seeds'][str(seed)]['left_inverse_numerators']
normal_data = matmul(phase_data, frame_int)
weighted_data = matmul(normal_data, b)
norms = {
    'phase_map': str(spectral_upper(phase_data, phase_den, 2**20)),
    'normal_map': str(spectral_upper(normal_data, phase_den*xden, 2**20)),
    'weighted_gram': str(spectral_upper(weighted_data, phase_den*xden*PROPOSAL_SCALE, 2**20)),
}
notes = run/'group00-cap001-2346-exact-output-matrices.json'
notes.write_text(json.dumps({'source':seed, 'cap':cap_id, 'target':tr['target'],
    'rows':tr['rows'], 'cols':tr['cols'], 'winding':tr['wind'], 'exact_upper_bounds':norms,
    'phase':phase_data, 'phase_den':phase_den, 'normal':normal_data, 'normal_den':phase_den*xden,
    'gram':weighted_data, 'gram_den':phase_den*xden*PROPOSAL_SCALE}, indent=2)+'\n')
print(norms, flush=True)

flat = 'NormalBasis.Cell'
head = '''import MUB6Joint.PilotBox.CornerOutputMatrix
import MUB6Joint.PilotBox.TangentDefect
import MUB6Joint.PilotBox.TangentArithmetic2346
import Mathlib.Tactic.NormNum
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346Output
open Matrix CornerOutputMatrix
open QatlibOpenQuestions.MUB6.SeedAtlas
open NormalBasis (expanded xscale)
open TangentArithmetic (inverseScale)
'''
tail = '''
private def decode {m : ℕ} (a : Matrix (Fin m) (Fin 36) ℤ) :
    Matrix (Fin m) NormalBasis.Cell ℤ :=
  Matrix.of fun i p => a i ⟨6*p.1.val + p.2.val, by omega⟩

/-- The target output applied to the frozen normal coordinates. -/
noncomputable def normal_output := real_matrix normalData (phaseScale * xscale)

/-- The target output applied after the validated direct Gram projection. -/
noncomputable def gram_output := real_matrix gramData (phaseScale * xscale * inverseScale)

private def frameData : Matrix NormalBasis.Cell (Fin 21) ℤ :=
  Matrix.of fun p j => expanded p.1 p.2 j

private theorem frame_exact : decode phaseData * frameData = normalData := by
  ext i j
  revert i j
  decide +kernel

private theorem gram_exact : normalData * TangentArithmetic.Seed2346.inverse = gramData := by
  ext i j
  revert i j
  decide +kernel

private theorem inverse_exact : ∀ i p,
    (backData * phaseData) i p = (backScale * phaseScale) * rawCorner i p := by
  decide +kernel

/-- The output map followed by the recorded target frame recovers the original
cross-ratio readout, at the scale of the original target ball. -/
theorem target_read : real_matrix backData backScale * real_matrix (decode phaseData) phaseScale =
    (decode rawCorner).map (Int.cast : ℤ → ℝ) := by
  rw [real_mul]
  ext i p
  let k : Fin 36 := ⟨6*p.1.val + p.2.val, by omega⟩
  have eq : (backData * decode phaseData) i p = (backScale * phaseScale) * decode rawCorner i p :=
    inverse_exact i k
  have den : ((backScale : ℤ) : ℝ) * (phaseScale : ℝ) ≠ 0 := by
    exact_mod_cast (show backScale * phaseScale ≠ 0 by decide +kernel)
  change ((backData * decode phaseData) i p : ℝ) / ((backScale * phaseScale : ℤ) : ℝ) =
    (decode rawCorner i p : ℝ)
  rw [eq]
  simp only [Int.cast_mul]
  exact mul_div_cancel_left₀ _ den

/-- The exact phase output contracted with the released frozen frame is the
output used to control the normal correction. -/
theorem frozen_normal :
    real_matrix (decode phaseData) phaseScale * real_matrix frameData xscale = normal_output := by
  simp only [real_mul, frame_exact, normal_output]

/-- The weighted Gram matrix acts on the very same real Gram coordinates
as output weighting the original projection. -/
theorem projected_action (x : EuclideanSpace ℝ (Fin 30)) :
    action normal_output (action (TangentDefect.leftMatrix TangentArithmetic.Seed2346.inverse) x) =
      action gram_output x := by
  change action (real_matrix normalData (phaseScale * xscale))
    (action (real_matrix TangentArithmetic.Seed2346.inverse inverseScale) x) = _
  simp only [action_mul, real_mul, gram_exact, gram_output]

#print axioms target_read
#print axioms projected_action
run_cmd do
  for decl in [``target_read, ``frozen_normal, ``projected_action] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end MUB6Joint.PilotBox.Cap2346Output
'''
code = [
    head,
    *emit('rawCorner', '(Fin 36)', corner, 'The actual ordered corner of seed 2346, cap 1.'),
    *emit('phaseData', '(Fin 36)', phase_data, 'The normalized phase output of the published target chart.'),
    *emit('backData', '(Fin 4)', back_data, 'The original target frame including its radius.'),
    *emit('normalData', '(Fin 21)', normal_data, 'The phase output contracted with the frozen normal frame.'),
    *emit('gramData', '(Fin 30)', weighted_data, 'The normal output contracted with the fixed Gram projection.'),
    '/-- Denominator of the original normalized phase output. -/',
    f'def phaseScale : ℤ := {phase_den}',
    '/-- Denominator of the target chart frame and radius product. -/',
    f'def backScale : ℤ := {back_den}',
    tail,
]
path = run/'group00-geometry-qa/MUB6Joint/PilotBox/Cap2346Output.lean'
path.write_text('\n'.join(code))

