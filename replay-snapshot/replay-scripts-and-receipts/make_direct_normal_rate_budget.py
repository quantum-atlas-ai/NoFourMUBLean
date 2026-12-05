"""Compute and emit the contraction rate using the direct normal variation bound."""
from fractions import Fraction as Q
from hashlib import sha256
import json
from pathlib import Path

from continue_proofs_dec03 import t

root = t.parent / 'mub6-fourier-sc175-20261204'
receipt = root / 'pursuits/mub6/notes/fourier-group00-quadratic-replay.json'
data = json.loads(receipt.read_text())['seeds']
target = t / 'group00-geometry-qa/MUB6Joint/PilotBox/DirectRateBudget.lean'

header = '''import MUB6Joint.PilotBox.QuadraticScalars

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 16000

namespace MUB6Joint.PilotBox.DirectRateBudget
open QatlibOpenQuestions.MUB6.SeedAtlas.WholeBall
open QatlibOpenQuestions.MUB6.FourierSeedReuse

/-- The normal Jacobian rate from the projected predictor and the direct phase divided difference. -/
def rate (b : QuadraticNumeric.Entry) (mixed second : ℚ) : ℚ :=
  let x := (1 + 1/10^10 : ℚ)
  let q := x*b.z
  let s := (1 + 1/10^8 : ℚ) + b.r*q
  let third := 16*x*(7*s^3 + 15*s*q)
  1/2048 + mixed*b.r + second*b.r^2/2 + third*b.r^3/6 + 56*x^2*b.tau

/-- Use the directly estimated rate in the same published parameter ball and phase-error budget. -/
def update (b : QuadraticNumeric.Entry) (mixed second : ℚ) : QuadraticNumeric.Entry :=
  {b with rate := rate b mixed second}
'''

examples = []
result = {}
for seed,data_seed in data.items():
    cap = 1 + Q(1,10**10)
    tangent = 1 + Q(1,10**8)
    r = Q(5764607523034235,288230376151711744)
    tau = Q(data_seed['tau'])
    beta = cap*Q(data_seed['normal_quadratic_norm_upper'])
    speed = tangent+r*beta
    third = 16*cap*(7*speed**3+15*speed*beta)
    mixed, _, second = map(Q,data_seed['mixed_and_normal_hessian_upper'])
    ray = Q(1,2048)+mixed*r+second*r*r/2+third*r**3/6
    variation = 56*cap**2*tau
    new_rate = ray + variation
    margin = tau*(1-new_rate)-Q(data_seed['ray_residual_upper'])
    assert 0 <= new_rate < 1 and margin > 0
    result[seed] = {'rate':str(new_rate),'ray_rate':str(ray),'normal_variation':str(variation),
                    'self_mapping_margin':str(margin)}
    examples.append(f'''
/-- The revised scalar budget for the original seed {seed}. -/
def check{seed} : QuadraticNumeric.Entry :=
  update QuadraticNumeric.seed{seed} ({mixed}) ({second})

private theorem valid{seed} : check{seed}.Valid := by
  unfold QuadraticNumeric.Entry.Valid
  decide +kernel

/-- The original seed {seed} satisfies the scalar condition with the direct normal rate. -/
theorem seed{seed} : (QuadraticScalars.ofDirect check{seed}).passes = true ∧
    (QuadraticScalars.ofDirect check{seed}).r = Group00.seed{seed}.radius ∧
    (QuadraticScalars.ofDirect check{seed}).budget = Group00.seed{seed}.normal :=
  ⟨QuadraticScalars.passes _ valid{seed},rfl,rfl⟩

#print axioms seed{seed}
''')

end = '''
run_cmd do
  for decl in [``seed2346, ``seed2569, ``seed2598, ``seed2634] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.DirectRateBudget
'''
target.write_text(header+''.join(examples)+end)
h=lambda p:sha256(p.read_bytes()).hexdigest()
record={'source_quadratic_receipt_sha256':h(receipt),'lean_source_sha256':h(target),
        'method':'Exact rational replay of the predictor-ray rate plus 56 times the squared normal frame bound times the original normal radius.',
        'seeds':result}
(t/'group00-direct-normal-variation-budget.json').write_text(json.dumps(record,indent=2)+'\n')
for seed, fields in result.items():
    print(seed,float(Q(fields['rate'])),float(Q(fields['self_mapping_margin'])))
