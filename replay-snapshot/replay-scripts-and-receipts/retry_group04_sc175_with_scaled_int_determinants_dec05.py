"""Check the Group04 source maps using an integer determinant at each exact dyadic scale."""
from fractions import Fraction
from itertools import permutations
from math import lcm
import re

from continue_proofs_dec03 import build, t

project = t/'sc175-upper-four-source-joint-70cd56c9'
group = 'MUB6Joint/Mixed/ChartRows/Group04.lean'
path = project/group
source = path.read_text()
before = t/'group04-chart-rows-before-determinant-scaling.lean'
if not before.exists():
    before.write_text(source)
source = before.read_text()
source = source.replace('import Lean.Util.CollectAxioms', 'import Lean.Util.CollectAxioms\nimport Mathlib.Tactic.FinCases\nimport Mathlib.Tactic.NormNum')

for index in (2681, 2683, 2685, 2687):
    row = re.search(rf'^private def frame{index} .*$', source, re.M)
    assert row is not None
    entries = [Fraction(int(a), int(b)) for a,b in re.findall(r'\((-?\d+)/(\d+)\)', row[0])]
    assert len(entries) == 16
    den = lcm(*(q.denominator for q in entries))
    assert den > 0
    int_entries = [int(x*den) for x in entries]
    matrix = [int_entries[i:i+4] for i in range(0, 16, 4)]
    from math import prod
    determinant = sum((-1)**sum(p[i]>p[j] for i in range(4) for j in range(i+1,4))
                      *prod(matrix[i][p[i]] for i in range(4)) for p in permutations(range(4)))
    assert determinant != 0
    linear = ', '.join('![' + ', '.join(map(str, r)) + ']' for r in matrix)
    literal = f'private def frameInt{index} : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of ![{linear}]'
    source = source.replace(row[0], row[0] + '\n\n' + literal)
    proof = f"""    rw [Matrix.det_succ_row_zero (n := 3) frame{index}]
    simp only [Fin.sum_univ_four, Matrix.det_fin_three]
    decide +kernel"""
    scaled = f"""    have scaled : frame{index} = (1 / {den} : ℚ) •
        (frameInt{index}.map (Int.castRingHom ℚ)) := by
      ext i j
      fin_cases i <;> fin_cases j <;> decide +kernel
    have nonsingular : (frameInt{index}.det : ℤ) ≠ 0 := by
      rw [Matrix.det_succ_row_zero (n := 3) frameInt{index}]
      simp only [Fin.sum_univ_four, Matrix.det_fin_three]
      decide +kernel
    have cast_nonsingular : (frameInt{index}.map (Int.castRingHom ℚ)).det ≠ 0 := by
      rw [← RingHom.map_det]
      exact_mod_cast nonsingular
    rw [scaled, Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) cast_nonsingular"""
    assert source.count(proof) == 1
    source = source.replace(proof, scaled)
path.write_text(source)
build('published-fourier-original-group04-uses-the-sc175-root-cover', project,
      ['MUB6Joint.Mixed.Group04FromCheckedRoots'], 8)

