"""Check the four other weighted tensor budgets using the existing Lean integer arrays."""
from fractions import Fraction
from time import sleep
import json
import re

from continue_proofs_dec03 import build, t
from stage_cap2346_normal_mass_dec05 import table

work = t / 'group00-geometry-qa'
pilot = work / 'MUB6Joint/PilotBox'
base = 'MUB6Joint.PilotBox'
readout = json.loads((t/'group00-cap001-2346-exact-output-matrices.json').read_bytes())
tensors = json.loads((t/'group00-projected-tensors-2346.json').read_bytes())['tensors']
records = [
    ('Cubic', 'cubic_residual', 8, 8, 17172),
    ('Quartic', 'quartic_residual', 16, 16, 16434),
    ('Mixed', 'mixed_derivative', 4, 21, 1180),
    ('QJac', 'quadratic_derivative', 16, 21, 9890),
]


def emit(path, imports, namespace, contents):
    header = ''.join(f'import {item}\n' for item in imports)
    expected = header + f'''
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 40000
set_option maxHeartbeats 0

namespace {namespace}
open scoped BigOperators

{contents}
end {namespace}
'''
    if not path.exists() or path.read_text() != expected:
        path.write_text(expected)


def generate(record):
    name, label, blocks, block_width, cap = record
    raw_name = f'FrobeniusRowData{name}2346'
    raw = (pilot/(raw_name+'.lean')).read_text()
    axes = blocks*block_width
    assert int(re.search(r'^def columns : Nat := (\d+)', raw, re.M)[1]) == axes
    den = int(re.search(r'^def scale : Int := (\d+)', raw, re.M)[1])
    axes_data = {}
    for field, source in [('midpoint', 'midpoint_numerators'), ('width', 'box_width_numerators')]:
        pattern = rf'^def {field}\d\d : Array Int := #\[([^\n\]]+)\]'
        rows = [tuple(map(int, row.split(', '))) for row in re.findall(pattern, raw, re.M)]
        assert len(rows) == 21 and all(len(row) == axes for row in rows)
        matching = list(zip(*tensors[label][source], strict=True))
        source_den = tensors[label]['midpoint_scale']
        assert all(a*source_den == b*den for row, ref in zip(rows, matching, strict=True)
                   for a, b in zip(row, ref, strict=True))
        axes_data[field] = rows
    mid, widths = axes_data['midpoint'], axes_data['width']
    masses = []
    for normal in readout['normal']:
        terms = []
        for j in range(axes):
            center = sum(x*row[j] for x,row in zip(normal, mid, strict=True))
            radius = sum(abs(x)*row[j] for x,row in zip(normal, widths, strict=True))
            terms.append((abs(center)+radius)**2)
        masses.append([sum(terms[j:j+block_width]) for j in range(0, axes, block_width)])
    assert Fraction(sum(map(sum,masses)), (den*readout['normal_den'])**2) <= cap**2

    dirname = f'Cap2346Weighted{name}'
    namespace = f'{base}.{dirname}'
    target = pilot/dirname
    target.mkdir(exist_ok=True)
    emit(target/'Data.lean', [f'{base}.{raw_name}', f'{base}.WeightedBox',
                            f'{base}.Cap2346Output', f'{base}.MixedTensor', 'Mathlib.Tactic.FinCases'],
         namespace, f'''open Matrix
open Cap2346Output (normalData phaseScale)
open QatlibOpenQuestions.MUB6.SeedAtlas.NormalBasis (xscale)
open {raw_name} (columns entry midpointData widthData)

/-- Common scale of the exact input interval. -/
abbrev scale : ℤ := {raw_name}.scale

/-- Original column order of the exact projected tensor midpoint. -/
def midpoint : Matrix (Fin 21) (Fin columns) ℤ := Matrix.of fun i j => entry midpointData i j

/-- Original outward radii of those tensor entries. -/
def width : Matrix (Fin 21) (Fin columns) ℤ := Matrix.of fun i j => entry widthData i j

/-- Common scale of the original target normal readout. -/
def outputScale : ℤ := phaseScale * xscale

/-- An absolute numerator bound for each weighted tensor entry. -/
def weightedEntry (i : Fin 4) (j : Fin columns) : ℤ :=
  TangentArithmetic.absInt ((normalData * midpoint) i j) + WeightedBox.widths normalData width i j

/-- Partial squared mass using the original order of the product columns. -/
def blockMass (i : Fin 4) (b : Fin {blocks}) : ℤ :=
  ∑ j : Fin {block_width}, (weightedEntry i (MixedTensor.order {blocks} {block_width} (b,j)))^2

/-- Exact reference masses recomputed in the row checks. -/
def masses : Fin 4 → Fin {blocks} → ℤ := {table(masses, '!')}
''')
    checks = []
    for row in range(4):
        for start in range(0, blocks, 4):
            file = f'Row{row}Block{start//4}'
            checks.append(f'{namespace}.{file}')
            body = []
            for b in range(start, min(start+4, blocks)):
                body.append(f'''/-- The exact mass of output row {row} and product column block {b}. -/
theorem mass{row}_{b} : blockMass {row} {b} = masses {row} {b} := by
  decide +kernel
''')
            emit(target/(file+'.lean'), [f'{namespace}.Data'], namespace, '\n'.join(body))

    cases = '\n'.join('  · fin_cases b\n' + '\n'.join(f'    · exact mass{i}_{b}' for b in range(blocks))
                      for i in range(4))
    emit(pilot/(dirname+'.lean'), checks + ['Lean.Util.CollectAxioms'], namespace, f'''open Cap2346Output (normalData normal_output)
open CornerOutputMatrix (action)
open {raw_name} (columns)

private theorem block_exact (i : Fin 4) (b : Fin {blocks}) : blockMass i b = masses i b := by
  fin_cases i
{cases}

/-- The exact rational Frobenius budget of the weighted original interval. -/
theorem mass_bound : ((∑ i, ∑ j, (weightedEntry i j)^2 : ℤ) : ℚ) /
    ((outputScale * scale : ℤ) : ℚ)^2 ≤ ({cap} : ℚ)^2 := by
  have split (i : Fin 4) : (∑ j, (weightedEntry i j)^2) = ∑ b, masses i b := by
    rw [← (MixedTensor.order {blocks} {block_width}).sum_comp (fun j => (weightedEntry i j)^2),
      Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun b _ => block_exact i b
  simp_rw [split]
  decide +kernel

/-- The real weighted derivative bound for any tensor in the original interval. -/
theorem operator_bound (a : Matrix (Fin 21) (Fin columns) ℝ)
    (inside : ∀ i j, |a i j - (midpoint i j : ℝ)/(scale : ℝ)| ≤ (width i j : ℝ)/(scale : ℝ))
    (v : EuclideanSpace ℝ (Fin columns)) : ‖action normal_output (action a v)‖ ≤ {cap} * ‖v‖ := by
  rw [CornerOutputMatrix.action_mul]
  exact WeightedBox.norm_le normalData a midpoint width outputScale scale
    (by decide +kernel) (by decide +kernel) inside {cap} (by decide +kernel) mass_bound v

#print axioms operator_bound
run_cmd do
  for decl in #[``mass_bound, ``operator_bound] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {{ax}}"
''')
    return namespace


if __name__ == '__main__':
    targets = [(record[0], generate(record)) for record in records]
    print('Checked all four existing Lean grids against the exact projected tensors.', flush=True)
    job = 'group00-2346-normal-hessian-weighted-first-block'
    log = t/(job+'.log')
    marker = log.with_suffix('.exit')
    while not (log.is_file() and marker.is_file() and marker.stat().st_mtime_ns >= log.stat().st_mtime_ns
               and marker.read_text().strip() == '0'):
        sleep(25)
    for name, module in targets:
        build(f'group00-2346-weighted-exact-mass-{name.lower()}', work, [module], 4)
