"""Verify the physical mixed projection from literal integer data before importing geometry."""
import json

from continue_proofs_dec03 import t
from stage_factored_mixed_2346 import frozen_columns, tangent_columns, arrays
from stage_remaining_group00_ball_jets import install
from stage_remaining_group00_spectral_boxes import PILOT, quad, tangent

SEEDS = (2346, 2569, 2598, 2634)


def stage(seed):
    inv = json.loads(tangent.RECEIPT.read_bytes())['seeds'][str(seed)]['left_inverse_numerators']
    du, _ = tangent_columns(seed)
    dx, _ = frozen_columns()
    scale = quad.PROJECTION_SCALE*quad.WEIGHT_SCALE*du*dx
    name = f'MixedProjectionLiteral{seed}'
    header = '''import MUB6Joint.PilotBox.MixedChannelDataSEED
import MUB6Joint.PilotBox.FrobeniusRowsMixedSEED
import Init.Data.Fin.Lemmas
import Init.Data.List.OfFn
import Lean.Elab.Tactic.Decide
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace MUB6Joint.PilotBox.MixedProjectionLiteralSEED
open MixedChannelDataSEED (entry midpointData widthData)

/-- Numerators of the released approximate left inverse in Gram channel order. -/
'''
    body = arrays('inverseData', inv) + '''
/-- The released projection coefficient at this output and Gram channel. -/
def weight (i : Fin 21) (p : Fin 30) : Int := entry inverseData i.val p.val

/-- Common scale of the projected mixed-derivative center and radius. -/
def denominator : Int := SCALE

/-- The two cross-multiplied entries for the exact projected interval. -/
def Matches (i : Fin 21) (j : Fin 84) : Prop :=
  (List.ofFn fun p : Fin 30 => weight i p * entry midpointData p.val j.val).sum *
      FrobeniusRowsMixedSEED.scale =
    FrobeniusRowsMixedSEED.entry FrobeniusRowsMixedSEED.midpointData i.val j.val * denominator ∧
  (List.ofFn fun p : Fin 30 =>
      Int.ofNat (weight i p).natAbs * entry widthData p.val j.val).sum *
      FrobeniusRowsMixedSEED.scale =
    FrobeniusRowsMixedSEED.entry FrobeniusRowsMixedSEED.widthData i.val j.val * denominator

private instance (i : Fin 21) (j : Fin 84) : Decidable (Matches i j) := by
  unfold Matches
  infer_instance

private def rowOK (i : Fin 21) : Bool :=
  (List.ofFn (fun j : Fin 84 => j)).all (fun j => decide (Matches i j))
'''
    digits = [f'row{i:02}' for i in range(21)]
    rows = '\n'.join(f'''
private theorem {name} : rowOK {i} = true := by
  decide +kernel
''' for i,name in enumerate(digits))
    assembled = ', '.join([*digits, 'True.intro'])
    tail = f'''
private theorem checked_rows : ∀ i : Fin 21, rowOK i = true := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  exact ⟨{assembled}⟩

/-- In every original column the released center and outward radius are preserved exactly. -/
theorem checked (i : Fin 21) (j : Fin 84) : Matches i j := by
  have h := checked_rows i
  unfold rowOK at h
  exact of_decide_eq_true ((List.all_eq_true.mp h) j (List.mem_ofFn.mpr ⟨j, rfl⟩))

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {{ax}}"

end MUB6Joint.PilotBox.MixedProjectionLiteralSEED
'''
    size = len(inv)
    assert size == 21 and all(len(row)==30 for row in inv)
    src = (header+body+rows+tail).replace('SEED',str(seed)).replace('SCALE',str(scale))
    install(PILOT / (name+'.lean'),src)

    old = f'RowwiseMixedBinding{seed}'
    new = f'CoreMixedBinding{seed}'
    text = (PILOT/(old+'.lean')).read_text().replace(old,new)
    text = f'import MUB6Joint.PilotBox.{name}\n'+text
    start = text.index('private theorem projected_check')
    end = text.index('private theorem matches',start)
    spec = text[start:end]
    head = spec[:spec.index(' := by')]
    projection = f'''private theorem weights (i : Fin 21) (p : Fin 30) :
    inverse i p = {name}.weight i p := by
  revert p
  fin_cases i <;> decide +kernel

private theorem verified_scale : ProjectedTensorBox.scale den = {name}.denominator := by
  decide +kernel

''' + head + f''' := by
  simp only [weights, verified_scale]
  simpa only [{name}.Matches, List.sum_ofFn, absInt,
    FrobeniusRowOperatorMixed{seed}.midpoint, FrobeniusRowOperatorMixed{seed}.width,
    FrobeniusRowOperatorMixed{seed}.widthScale, FrobeniusRowOperatorMixed{seed}.scale,
    Matrix.of_apply] using {name}.checked i j

'''
    install(PILOT/(new+'.lean'),text[:start]+projection+text[end:])


if __name__ == '__main__':
    for seed in SEEDS:
        stage(seed)
