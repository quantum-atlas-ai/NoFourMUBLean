"""Recompute the released cubic and normal-action Jacobian channels before projection."""

from hashlib import sha256
import json
from math import lcm
import re

from continue_proofs_dec03 import t
from stage_factored_mixed_2346 import arrays, frozen_columns, tangent_columns
from stage_factored_quartic_2346 import channels, quadratic_columns
from stage_group00_core_frobenius_mass import array
from stage_remaining_group00_ball_jets import install
from split_group00_integer_literals import split_literals
from stage_remaining_group00_spectral_boxes import PILOT, quad, tangent

SEEDS = (2346, 2569, 2598, 2634)


def physical_channels(seed):
    du, ug = tangent_columns(seed)
    dx, xg = frozen_columns()
    dq, qg = quadratic_columns(seed, dx, xg)
    u, x, q = map(quad.delta_columns, (ug, xg, qg))
    w, e = quad.integer_weight(seed)
    common = quad.WEIGHT_SCALE * quad.PROJECTION_SCALE
    mid_uq, rad_uq = channels(w, e, [u, q])
    mid_u3, rad_u3 = channels(w, e, [u, u, u])
    cubic_den = (common * du * dq, common * du**3)
    (cubic_mid, cubic_scale), cubic_rad = quad.add_cubic(
        mid_uq, rad_uq, cubic_den[0], mid_u3, rad_u3, cubic_den[1])
    mid_qx, rad_qx = channels(w, e, [q, x])
    mid_uux, rad_uux = channels(w, e, [u, u, x])
    jac_den = (common * dq * dx, common * du**2 * dx)
    jac_mid, jac_scale = quad.plus(mid_qx, jac_den[0], mid_uux, jac_den[1])
    jac_rad, _ = quad.plus(rad_qx, jac_den[0], rad_uux, jac_den[1])
    return qg, {
        'Cubic': (cubic_mid, cubic_rad, cubic_scale, cubic_den),
        'QJac': (jac_mid, jac_rad, jac_scale, jac_den),
    }


def check_projection(seed, stem, values):
    midpoint, radius, scale, denominators = values
    assert scale == lcm(*denominators)
    inverse = json.loads(tangent.RECEIPT.read_bytes())['seeds'][str(seed)]['left_inverse_numerators']
    reference = (PILOT / f'Frobenius{stem}{seed}.lean').read_text()
    s = int(re.search(r'^def scale : ℤ := (\d+)$', reference, re.M)[1])
    for label, physical in (('midpoint', midpoint), ('width', radius)):
        _, projected = array(reference, label)
        for i, inverse_row in enumerate(inverse):
            weights = list(map(abs, inverse_row)) if label == 'width' else inverse_row
            for j, col in enumerate(physical):
                exact = sum(a*b for a,b in zip(weights, col, strict=True))
                assert exact*s == projected[i][j]*scale, (seed, stem, label, i, j)


def packed_quadratic(seed, grid):
    packed = [[grid[j][i][k] for j in range(16)] for i in range(6) for k in range(6)]
    module = 'PackedQuadratic' + str(seed)
    src = '''import MUB6Joint.PilotBox.QuadraticPhysicalSEED
import Mathlib.Tactic.FinCases
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace MUB6Joint.PilotBox.PackedQuadraticSEED
open TangentArithmetic

/-- The columns of the original scaled integer quadratic predictor. -/
''' + arrays('data', packed) + '''
/-- The same grid with the normal-basis matrix product already evaluated. -/
def packed : Grid 16 := fun i k j => ((data[i.val*6+k.val]?).getD #[])[j.val]?.getD 0

/-- The packed entries are exactly the original quadratic predictor. -/
theorem grid_eq : QuadraticPhysicalSEED.grid = packed := by
  funext i k j
  revert j
  fin_cases i <;> fin_cases k <;> decide +kernel

#print axioms grid_eq
run_cmd do
  for ax in ← Lean.collectAxioms ``grid_eq do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.PackedQuadraticSEED
'''
    install(PILOT / (module+'.lean'), src.replace('SEED', str(seed)))
    return module


def literal_data(seed, stem, midpoint, radius):
    module = stem + 'ChannelData' + str(seed)
    mids, widths = (list(map(list, zip(*family, strict=True))) for family in (midpoint,radius))
    text = f'''import Init.Data.Array.Lemmas

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.{module}

/-- Exact midpoint numerators in the physical Gram channels. -/
{arrays('midpointData', mids)}

/-- Outward radius numerators in the physical Gram channels. -/
{arrays('widthData', widths)}

/-- Look up an integer table entry, using zero for coordinates outside the table. -/
def entry (table : Array (Array Int)) (i j : Nat) : Int :=
  ((table[i]?).getD #[])[j]?.getD 0

end MUB6Joint.PilotBox.{module}
'''
    install(PILOT / (module+'.lean'), split_literals(text))
    return module


def checks(seed, stem, data, size, m, n, inverse, packed_terms):
    content = '''open ProjectionChannels (rowMid rowWidth)
open DATAMODULE (entry midpointData widthData)

PACKEDTERMS

private def channelMatch (p : Fin 30) (j : Fin SIZE) : Prop :=
  (∑ t, rowMid src (terms t).products (terms t).sample p j * factors t) = entry midpointData p.val j.val ∧
  (∑ t, rowWidth src (terms t).products (terms t).sample p j * factors t) = entry widthData p.val j.val

private theorem channels (p : Fin 30) (j : Fin SIZE) : channelMatch p j := by
  unfold channelMatch
  rw [packed_terms]
  obtain ⟨⟨a,b⟩,rfl⟩ := (MixedTensor.order CHUNK WIDTH).surjective j
  revert b
  fin_cases p <;> fin_cases a <;> decide +kernel

private def projectedMatch (i : Fin 21) (j : Fin SIZE) : Prop :=
  (∑ p, INVERSE i p * entry midpointData p.val j.val)*REFERENCE.scale =
    REFERENCE.midpoint i j * common ∧
  (∑ p, absInt (INVERSE i p) * entry widthData p.val j.val)*REFERENCE.scale =
    REFERENCE.width i j * common

private theorem projected_check (i : Fin 21) (j : Fin SIZE) : projectedMatch i j := by
  unfold projectedMatch
  obtain ⟨⟨a,b⟩,rfl⟩ := (MixedTensor.order CHUNK WIDTH).surjective j
  revert b
  fin_cases i <;> fin_cases a <;> decide +kernel

private theorem matches (i : Fin 21) (j : Fin SIZE) :
    (∑ t, ProjectedTensorBox.midpoint src INVERSE (terms t).products (terms t).sample i j * factors t) *
      REFERENCE.scale = REFERENCE.midpoint i j * common ∧
    (∑ t, ProjectedTensorBox.width src INVERSE (terms t).products (terms t).sample i j * factors t) *
      REFERENCE.scale = REFERENCE.width i j * common := by
  rw [FactoredTensorEnclosures.sum_midpoint, FactoredTensorEnclosures.sum_width]
  have center_eq (p : Fin 30) := (channels p j).1
  have radius_eq (p : Fin 30) := (channels p j).2
  simp only [center_eq, radius_eq]
  exact projected_check i j

'''
    for before, after in (
        ('DATAMODULE', data), ('PACKEDTERMS', packed_terms), ('SIZE', str(size)), ('CHUNK', str(m)),
        ('WIDTH', str(n)), ('INVERSE', inverse), ('REFERENCE', f'Frobenius{stem}{seed}'),
    ):
        content = content.replace(before, after)
    return content


def make_binding(seed, stem, values, qpacked):
    midpoint, radius, common, source_den = values
    check_projection(seed, stem, values)
    data_module = literal_data(seed, stem, midpoint, radius)
    cubic = stem == 'Cubic'
    label = 'CubicBinding' if cubic else 'JacobianBinding'
    old = f'Frobenius{label}{seed}'
    module = f'Factored{label}{seed}'
    source = (PILOT/(old+'.lean')).read_text().replace(old, module)
    upacked = f'MixedChannelCheck{seed}'
    import_names = ('FactoredTensorEnclosures', data_module, upacked, qpacked)
    source = ''.join(f'import MUB6Joint.PilotBox.{name}\n' for name in import_names) + source
    a, b = (common // d for d in source_den)
    if cubic:
        start = source.index('private def mixedTerm')
        end = source.index('private theorem domain', start)
        defs = f'''private def mixedTerm (a : Grid 4) (b : Grid 16) : Term 64 :=
  ⟨signed 2 (mixedProducts a b),sample 2,du*dq⟩
private def pureTerm (a : Grid 4) : Term 64 := ⟨signed 3 (pureProducts a),sample 3,du*(du*du)⟩
private def tensors (a : Grid 4) (b : Grid 16) : Fin 4 → Term 64 :=
  ![mixedTerm a b,(mixedTerm a b).reindex (cubePerm 4 swap),
    (mixedTerm a b).reindex (cubePerm 4 cycle),pureTerm a]
private abbrev terms := tensors u q
private abbrev common : ℤ := {common}
private def factors : Fin 4 → ℤ := ![{a},{a},{a},{b}]

'''
        source = source[:start]+defs+source[end:]
        source = source.replace('dm*dp', 'common').replace('(common)', 'common')
        source = source.replace('Fin.sum_univ_succ,terms,', 'Fin.sum_univ_succ,terms,tensors,')
        start = source.index('private theorem matches')
        end = source.index('/-- The exact physical cubic matrix', start)
        expression, size, m, n, inverse = 'tensors', 64, 4, 16, 'B'
    else:
        start = source.index('private abbrev dQ')
        end = source.index('private theorem domain', start)
        defs = f'''private abbrev common : ℤ := {common}
private def factors : Fin 2 → ℤ := ![{a},{b}]

'''
        source = source[:start]+defs+source[end:]
        start = source.index('private def entryMatch')
        end = source.index('/-- The interval entries', start)
        expression, size, m, n, inverse = 'QuadraticJacobian.secondTerms', 336, 16, 21, 'inv'
    rest = '' if cubic else ' du dq'
    packed_terms = f'''private theorem packed_terms :
    terms = {expression} {upacked}.packed {qpacked}.packed{rest} := by
  change {expression} {upacked}.tangentGrid QuadraticPhysical{seed}.grid{rest} = _
  rw [{upacked}.grid_eq, {qpacked}.grid_eq]'''
    source = source[:start]+checks(seed,stem,data_module,size,m,n,inverse,packed_terms)+source[end:]
    install(PILOT / (module+'.lean'), source)
    return len(midpoint), module, data_module


def stage():
    result = {}
    for seed in SEEDS:
        grid, intervals = physical_channels(seed)
        qpacked = packed_quadratic(seed, grid)
        verified = {}
        for stem, values in intervals.items():
            columns, bound, data = make_binding(seed, stem, values, qpacked)
            modules = (bound, data, qpacked)
            verified[stem] = {
                'column_count':columns, 'physical_midpoints':30*columns, 'physical_radii':30*columns,
                'projected_midpoints':21*columns, 'projected_radii':21*columns,
                'sha256': {m:sha256((PILOT/(m+'.lean')).read_bytes()).hexdigest() for m in modules},
            }
        result[str(seed)] = verified
        print(seed, 'cubic and Jacobian channels exactly match their projected intervals', flush=True)
    receipt = t/'original-group00-factored-cubic-and-jacobian-integer-replay.json'
    receipt.write_text(json.dumps({'scope':'Exact integer replay', 'seeds':result}, indent=2)+'\n')


if __name__ == '__main__':
    stage()
