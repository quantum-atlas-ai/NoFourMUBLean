"""Fit the original seed 2669 scalar budget using its checked integer inverse cap."""
from fractions import Fraction as Q
import gzip
import json
from math import ceil
import sys

from continue_proofs_dec03 import build, t

pursuit=t.parent/'mub6-fourier-sc175-20261204/pursuits/mub6'
sys.path.insert(0,str(pursuit/'experiments'))
from check_fourier_group00_quadratic import up_sqrt
from export_fourier_wholeball_scalar_rows import bounds

index=2669
project=t/'group00-geometry-qa'
group='MUB6Joint.PilotBox.Seed2669DirectRate'
dest=project/'MUB6Joint/PilotBox/Seed2669DirectRate.lean'
scalar=next(bounds(d) for d in json.loads(gzip.decompress(
    (pursuit/'notes/fourier-97-wholeball-scalar-witnesses.json.gz').read_bytes())) if d['seed_index']==index)
tangents=json.loads(gzip.decompress((pursuit/'notes/fourier-97-physical-tangent-inputs.json.gz').read_bytes()))
linear=tangents['seeds'][str(index)]
quadratic=json.loads((t/'published-fourier-original-wholeball-quadratic-preflight-dec05.json').read_bytes())
row=quadratic['seeds'][str(index)]
jet=row['bounds']

cap=ceil(up_sqrt(Q(linear['inverse_squared']),1,2**16))
assert cap==20 and Q(linear['inverse_spectral_upper'])>16
r,budget=scalar['r'],scalar['budget']
tau,z=Q(jet['tau']),Q(jet['normal_quadratic_norm_upper'])
first,second,third,fourth=map(Q,jet['projected_jet_norm_upper'])
mixed,_,jac2=map(Q,jet['mixed_and_normal_hessian_upper'])
x=1+Q(1,10**10)
q=x*z
speed=1+Q(1,10**8)+r*q
fifth=cap*(70*speed**3*q+10*speed**5+75*q**2*speed)
rate=Q(1,2048)+mixed*r+jac2*r**2/2+cap*x*(7*speed**3+15*speed*q)*r**3/6+Q(7,2)*cap*x*x*tau
res=first*r+second*r**2/2+third*r**3/6+fourth*r**4/24+fifth*r**5/120
margin=tau*(1-rate)-res
phase=budget-(q*r**2/2+x*tau+Q(1,2**18)+r*Q(1,2**30))
assert Q(jet['phase_margin'])==phase and phase>0 and margin>0 and 0<=rate<1
print(index,'projected norm',cap,'direct margin',float(margin),flush=True)

def frac(q):
    return f'({q.numerator}/{q.denominator})'

source=f"""import MUB6Joint.PilotBox.QuadraticScalars
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group02
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0

namespace {group}
open QatlibOpenQuestions.MUB6.FourierSeedReuse

private def r : ℚ := {frac(r)}
private def z : ℚ := {frac(z)}
private def tau : ℚ := {frac(tau)}
private def x : ℚ := 1 + 1/10^10
private def q : ℚ := x*z
private def speed : ℚ := 1 + 1/10^8 + r*q

/-- Use the independently checked projection cap 20 in both physical remainder estimates. -/
def entry : QuadraticNumeric.Entry :=
  let j3 := 20*x*(7*speed^3+15*speed*q)
  let j5 := 20*(70*speed^3*q+10*speed^5+75*q^2*speed)
  ⟨r, {frac(budget)}, tau, z,
    1/2048 + {frac(mixed)}*r + {frac(jac2)}*r^2/2 + j3*r^3/6 + (7/2)*20*x^2*tau,
    {frac(first)}*r + {frac(second)}*r^2/2 + {frac(third)}*r^3/6 + {frac(fourth)}*r^4/24 + j5*r^5/120⟩

/-- The enlarged projection cap preserves the published radius and phase error budget. -/
theorem at_published : (QuadraticScalars.ofDirect entry).passes = true ∧
    (QuadraticScalars.ofDirect entry).r = Group02.seed2669.radius ∧
    (QuadraticScalars.ofDirect entry).budget = Group02.seed2669.normal :=
  ⟨QuadraticScalars.passes _ (by unfold QuadraticNumeric.Entry.Valid; decide +kernel), rfl, rfl⟩

#print axioms at_published
run_cmd do
  for ax in ← Lean.collectAxioms ``at_published do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {{ax}}"

end {group}
"""
if not dest.is_file() or dest.read_text()!=source:
    dest.write_text(source)
build('fourier-original-seed2669-scalars-with-integer-cap20',project,[group],4)
