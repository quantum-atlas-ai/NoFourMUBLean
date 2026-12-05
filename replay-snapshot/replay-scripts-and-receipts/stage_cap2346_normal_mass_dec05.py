"""Replay the original Cap001 weighted normal Hessian at seed 2346."""
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
import json
import re

from continue_proofs_dec03 import build, t

work = t / 'group00-geometry-qa'
pilot = work / 'MUB6Joint/PilotBox'
module = 'MUB6Joint.PilotBox.Cap2346NormalMass'
output = pilot / 'Cap2346NormalMass'
output.mkdir(exist_ok=True)

options = f'''set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace {module}
open scoped BigOperators

'''
end = f'\nend {module}\n'


def emit(name, imports, body):
    path = output / (name + '.lean')
    content = ''.join(f'import {item}\n' for item in imports) + '\n' + options + body + end
    if not path.exists() or path.read_text() != content:
        path.write_text(content)


def table(rows, constructor):
    return constructor + '[\n  ' + ',\n  '.join(
        constructor + '[' + ', '.join(map(str, row)) + ']' for row in rows
    ) + '\n]'


def generate():
    tensor = json.loads((t/'group00-projected-tensors-2346.json').read_bytes())['tensors']['normal_derivative']
    normal = json.loads((t/'group00-cap001-2346-exact-output-matrices.json').read_bytes())
    mid, widths = (list(zip(*tensor[key], strict=True))
                   for key in ('midpoint_numerators', 'box_width_numerators'))
    weights = normal['normal']
    scale = tensor['midpoint_scale']
    assert len(mid) == len(widths) == 21
    assert all(len(row) == 441 for row in mid + widths)
    assert len(weights) == 4 and all(len(row) == 21 for row in weights)
    assert all(value >= 0 for row in widths for value in row)
    projected = (pilot/'ProjectedNormal2346.lean').read_text()
    for field, values in [('midpoint', mid), ('width', widths)]:
        recorded = projected.split(f'private def {field}Data', 1)[1].split('/--', 1)[0]
        assert values == [tuple(map(int, row.split(', ')))
                          for row in re.findall(r'#\[(-?\d[^\n\]]+)\]', recorded)]
    output_source = (pilot/'Cap2346Output.lean').read_text()
    raw = output_source.split('def normalData : Matrix (Fin 4) (Fin 21) ℤ :=',1)[1].split('/--',1)[0]
    assert weights == [[int(value) for value in row.split(', ')]
                       for row in re.findall(r'!\[(-?\d[^\n\]]+)\]', raw)]

    masses = []
    for w in weights:
        terms = []
        for j in range(441):
            center = sum(a*row[j] for a, row in zip(w, mid, strict=True))
            radius = sum(abs(a)*row[j] for a, row in zip(w, widths, strict=True))
            terms.append((abs(center)+radius)**2)
        masses.append([sum(terms[j:j+21]) for j in range(0,441,21)])
    assert Fraction(sum(map(sum,masses)), (scale*normal['normal_den'])**2) <= 2200**2

    emit('Data', ['MUB6Joint.PilotBox.Cap2346Output', 'MUB6Joint.PilotBox.WeightedBox',
                  'MUB6Joint.PilotBox.MixedTensor', 'Mathlib.Tactic.FinCases'], f'''open Matrix
open Cap2346Output (normalData phaseScale)
open QatlibOpenQuestions.MUB6.SeedAtlas.NormalBasis (xscale)

/-- The original denominator of the projected normal Hessian box. -/
def scale : ℤ := {scale}

/-- The original denominator of the normalized target normal output. -/
def outputScale : ℤ := phaseScale * xscale

private def midData : Array (Array Int) := {table(mid, '#')}

private def widthData : Array (Array Int) := {table(widths, '#')}

/-- Exact midway numerators in the original product order of the frozen frame. -/
def midpoint : Matrix (Fin 21) (Fin (21*21)) ℤ :=
  Matrix.of fun i j => (midData[i.val]?.getD #[])[j.val]?.getD 0

/-- Exact outward widths of the same projected box. -/
def width : Matrix (Fin 21) (Fin (21*21)) ℤ :=
  Matrix.of fun i j => (widthData[i.val]?.getD #[])[j.val]?.getD 0

/-- An upper bound for the absolute numerator after weighting a tensor entry. -/
def weightedEntry (i : Fin 4) (j : Fin (21*21)) : ℤ :=
  TangentArithmetic.absInt ((normalData * midpoint) i j) +
    WeightedBox.widths normalData width i j

/-- Squared mass in one output row and one block of 21 consecutive columns. -/
def blockMass (i : Fin 4) (b : Fin 21) : ℤ :=
  ∑ j : Fin 21, (weightedEntry i (MixedTensor.order 21 21 (b,j)))^2

/-- Exact reference integers checked against the actual tensor in Lean. -/
def masses : Fin 4 → Fin 21 → ℤ := {table(masses, '!')}
''')

    checks = []
    for i in range(4):
        for start in range(0, 21, 3):
            name = f'Row{i}Block{start//3}'
            decls = []
            for b in range(start, start+3):
                lemma = f'mass{i}_{b}'
                decls.append(f'''/-- Exact mass of output row {i}, product column block {b}. -/
theorem {lemma} : blockMass {i} {b} = masses {i} {b} := by
  decide +kernel
''')
            emit(name, [module + '.Data'], '\n'.join(decls))
            checks.append(module + '.' + name)

    cases = '\n'.join('  · fin_cases b\n' + '\n'.join(f'    · exact mass{i}_{b}' for b in range(21))
                      for i in range(4))
    emit('Bound', checks + ['Lean.Util.CollectAxioms'], '''open Cap2346Output (normalData normal_output)
open CornerOutputMatrix (action)

private theorem block_exact (i : Fin 4) (b : Fin 21) : blockMass i b = masses i b := by
  fin_cases i
''' + cases + '''

/-- Weighted Frobenius bound for the exact outward normal Hessian coefficients. -/
theorem mass_bound :
    ((∑ i, ∑ j, (weightedEntry i j)^2 : ℤ) : ℚ) /
      ((outputScale * scale : ℤ) : ℚ)^2 ≤ (2200 : ℚ)^2 := by
  have split (i : Fin 4) : (∑ j, (weightedEntry i j)^2) = ∑ b, masses i b := by
    rw [← (MixedTensor.order 21 21).sum_comp (fun j => (weightedEntry i j)^2),
      Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun b _ => block_exact i b
  simp_rw [split]
  decide +kernel

/-- The normalized target readout sends any tensor in the original box into its checked budget. -/
theorem operator_bound (a : Matrix (Fin 21) (Fin (21*21)) ℝ)
    (inside : ∀ i j, |a i j - (midpoint i j : ℝ) / (scale : ℝ)| ≤
      (width i j : ℝ) / (scale : ℝ)) (v : EuclideanSpace ℝ (Fin (21*21))) :
    ‖action normal_output (action a v)‖ ≤ 2200 * ‖v‖ := by
  rw [CornerOutputMatrix.action_mul]
  exact WeightedBox.norm_le normalData a midpoint width outputScale scale
    (by decide +kernel) (by decide +kernel) inside 2200 (by decide +kernel) mass_bound v

#print axioms operator_bound
run_cmd do
  for decl in #[``mass_bound, ``operator_bound] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
''')
    return checks


if __name__ == '__main__':
    checks = generate()
    print(f'Exact weighted Hessian validated externally in {len(checks)} Lean blocks.', flush=True)
    build('group00-2346-normal-hessian-weighted-first-block', work, checks[:1], 4)
    with ThreadPoolExecutor(max_workers=2) as pool:
        jobs = [pool.submit(build, f'group00-2346-normal-hessian-weighted-half-{i}',
                            work, checks[1+i::2], 4) for i in range(2)]
        for job in jobs:
            job.result()
    build('group00-2346-normal-hessian-weighted-operator', work, [module + '.Bound'], 4)
