"""Separate the rational scalar decisions from the full physical chart imports."""

from fractions import Fraction as Q
import json
from pathlib import Path
import re
import sys

repo=Path(sys.argv[1])
project=Path(sys.argv[2])
root=repo/'pursuits/mub6'
source=root/'formalization/joint/MUB6Joint'
records=json.loads((root/'notes/fourier-group00-quadratic-replay.json').read_bytes())['seeds']
seeds=(2346,2569,2598,2634)
assert tuple(map(int,records))==seeds


def lit(x):
    q=Q(x)
    return f"({q.numerator}/{q.denominator})"


head="""import Mathlib.Data.Rat.Defs
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 16000

namespace MUB6Joint.PilotBox.QuadraticNumeric

/-- Exact closed-ball contraction parameters for the quadratic predictor. -/
structure Entry where
  r : ℚ
  budget : ℚ
  tau : ℚ
  z : ℚ
  rate : ℚ
  residual : ℚ

/-- Scalar inequalities using the directly estimated derivative and residual. -/
def Entry.Valid (b : Entry) : Prop :=
  0 < b.r ∧ 0 < b.tau ∧ 0 ≤ b.rate ∧ b.rate < 1 ∧
    b.residual + b.rate*b.tau < b.tau ∧
    (1+1/10^10)*b.z*b.r^2/2 + (1+1/10^10)*b.tau + 1/2^18 + b.r*(1/2^30) < b.budget

"""
scalars="""import MUB6Joint.PilotBox.QuadraticNumeric
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasWholeBall
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group00
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.QuadraticScalars
open QatlibOpenQuestions.MUB6.SeedAtlas.WholeBall
open QatlibOpenQuestions.MUB6.FourierSeedReuse

/-- View the direct estimates through the common whole-ball continuation interface. -/
def ofDirect (b : QuadraticNumeric.Entry) : Bounds where
  r := b.r
  budget := b.budget
  tau := b.tau
  u := 1 + 1/10^8
  x := 1 + 1/10^10
  beta := (1 + 1/10^10) * b.z
  c := b.rate / b.r
  d := 0
  l3 := 0
  a2 := 0
  l3a := 0
  t3 := 6 * b.residual / b.r^3
  t4 := 0
  l5 := 0
  gapP := 1/2^18
  gapU := 1/2^30

/-- The directly checked estimates are exactly the rate and residual of the encoded bounds. -/
theorem direct (b : QuadraticNumeric.Entry) (hr : b.r ≠ 0) :
    (ofDirect b).rate = b.rate ∧ (ofDirect b).residual = b.residual := by
  constructor
  · simp [Bounds.rate, ofDirect, hr]
  · simp only [Bounds.residual, ofDirect, zero_mul, zero_div, add_zero]
    field_simp
    <;> ring

/-- Solve the scalar contract from the opaque rational check. -/
theorem passes (b : QuadraticNumeric.Entry) (ok : b.Valid) : (ofDirect b).passes = true := by
  obtain ⟨rp,tp,rt0,rt1,self,error⟩ := ok
  obtain ⟨rate,residual⟩ := direct b rp.ne'
  rw [Bounds.passes, decide_eq_true_eq, rate, residual]
  exact ⟨rp,tp,rt0,rt1,self,error⟩

"""
for seed in seeds:
    data=records[str(seed)]
    src=(source/'Mixed/WholeBallBudgets'/f'Seed{seed}.lean').read_text()
    def read(name):
        p=re.search(rf"^  {name} := \((\d+)/(\d+)\)",src,re.M)
        return Q(*map(int,p.groups()))
    r,budget=read('r'),read('budget')
    q=Q(data['normal_quadratic_norm_upper'])*(1+Q(1,10**10))
    speed=1+Q(1,10**8)+q*r
    fifth=16*(70*speed**3*q+10*speed**5+75*q**2*speed)
    jets=list(map(Q,data['projected_jet_norm_upper']))
    residual=sum(jet*r**j/d for j,(jet,d) in enumerate(zip(jets,(1,2,6,24)),1))
    residual+=fifth*r**5/120
    assert residual == Q(data['ray_residual_upper'])
    rate = Q(data['ray_rate_upper'])
    margin=Q(data['tau'])*(1-rate)-residual
    assert margin == Q(data['ray_self_mapping_margin'])
    assert margin>0
    print(seed, float(margin))
    head+=f"""
/-- Exact input for the quadratic predictor at published seed {seed}. -/
def seed{seed} : Entry := ⟨{lit(r)}, {lit(budget)}, {lit(data['tau'])},
  {lit(data['normal_quadratic_norm_upper'])}, {lit(rate)}, {lit(residual)}⟩

/-- The scalar budget passes with the original radius for seed {seed}. -/
theorem checked{seed} : seed{seed}.Valid := by
  unfold Entry.Valid
  decide +kernel

#print axioms checked{seed}
"""
    scalars+=f"""
/-- The directly estimated quadratic budget for the original seed {seed}. -/
def seed{seed} := ofDirect QuadraticNumeric.seed{seed}

/-- The scalar check uses the original radius and normal error budget of seed {seed}. -/
theorem at_published{seed} : seed{seed}.passes = true ∧
    seed{seed}.r = Group00.seed{seed}.radius ∧ seed{seed}.budget = Group00.seed{seed}.normal :=
  ⟨passes _ QuadraticNumeric.checked{seed}, rfl, rfl⟩

#print axioms at_published{seed}
"""

scalars+="\nrun_cmd do\n  for n in ["+", ".join(f"``at_published{i}" for i in seeds)+"""] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
"""
for name,data in (('QuadraticNumeric',head),('QuadraticScalars',scalars)):
    output=project/'MUB6Joint/PilotBox'/f'{name}.lean'
    output.write_text(data+f"\nend MUB6Joint.PilotBox.{name}\n")
