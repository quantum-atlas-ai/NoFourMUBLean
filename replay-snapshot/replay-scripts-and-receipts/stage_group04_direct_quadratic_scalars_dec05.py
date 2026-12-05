"""Check the four Group04 quadratic scalar budgets with the physical projection bound 16."""
from fractions import Fraction
import gzip
import json
import sys

from continue_proofs_dec03 import build, t

pursuit = t.parent/'mub6-fourier-sc175-20261204/pursuits/mub6'
sys.path.insert(0, str(pursuit/'experiments'))
from export_fourier_wholeball_scalar_rows import bounds

project = t/'group00-geometry-qa'
module = 'MUB6Joint.PilotBox.Group04DirectRate'
dest = project/'MUB6Joint/PilotBox/Group04DirectRate.lean'
quad = json.loads((pursuit/'notes/fourier-group04-quadratic-replay.json').read_bytes())
scalars = {x['seed_index']:bounds(x) for x in json.loads(gzip.decompress(
    (pursuit/'notes/fourier-97-wholeball-scalar-witnesses.json.gz').read_bytes()))}
ids = (2681,2683,2685,2687)


def rat(q):
    return f'({q.numerator}/{q.denominator})'


lines = [
    'import MUB6Joint.PilotBox.DirectRateBudget',
    'import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group04',
    'import Lean.Util.CollectAxioms',
    '',
    'set_option autoImplicit false',
    'set_option warningAsError true',
    'set_option maxHeartbeats 0',
    'set_option maxRecDepth 30000',
    '',
    f'namespace {module}',
    'open QatlibOpenQuestions.MUB6.FourierSeedReuse',
    '',
    '/-- The first four original Gram jets and the physical fifth-ray remainder. -/',
    'def residual (r z f1 f2 f3 f4 : ℚ) : ℚ :=',
    '  let q := (1 + 1/10^10 : ℚ) * z',
    '  let s := (1 + 1/10^8 : ℚ) + r*q',
    '  let fifth := 16 * (70*s^3*q + 10*s^5 + 75*q^2*s)',
    '  f1*r + f2*r^2/2 + f3*r^3/6 + f4*r^4/24 + fifth*r^5/120',
    '',
]
for i in ids:
    d = quad['seeds'][str(i)]['bounds']
    r,budget = scalars[i]['r'],scalars[i]['budget']
    tau,z = map(Fraction, (d['tau'], d['normal_quadratic_norm_upper']))
    mixed,_,second = map(Fraction,d['mixed_and_normal_hessian_upper'])
    fs = list(map(Fraction,d['projected_jet_norm_upper']))
    x = 1+Fraction(1,10**10)
    q = x*z
    s = 1+Fraction(1,10**8)+r*q
    fifth = 16*(70*s**3*q+10*s**5+75*q**2*s)
    rate = Fraction(1,2048)+mixed*r+second*r**2/2+16*x*(7*s**3+15*s*q)*r**3/6+56*x*x*tau
    rem = sum(f*r**k/n for k,(f,n) in enumerate(zip([*fs,fifth],[1,2,6,24,120],strict=True),1))
    assert 0<r and 0<tau and 0<=rate<1 and rem+rate*tau<tau
    margin = budget-(x*z*r**2/2+x*tau+Fraction(1,2**18)+r*Fraction(1,2**30))
    assert margin==Fraction(d['phase_margin']) and margin>0
    print(i, 'direct radius margin', float(tau*(1-rate)-rem), flush=True)
    lines += [
        f'/-- The quadratic continuation parameters at the original seed {i}. -/',
        f'def input{i} : QuadraticNumeric.Entry :=',
        '  DirectRateBudget.update',
        f'    ⟨{rat(r)}, {rat(budget)}, {rat(tau)}, {rat(z)}, 0,',
        f'      residual {rat(r)} {rat(z)} '+ ' '.join(map(rat,fs)) + '⟩',
        f'    {rat(mixed)} {rat(second)}',
        '',
        f'/-- The direct estimates pass the scalar check at the original radius for seed {i}. -/',
        f'theorem original{i} : (QuadraticScalars.ofDirect input{i}).passes = true ∧',
        f'    (QuadraticScalars.ofDirect input{i}).r = Group04.seed{i}.radius ∧',
        f'    (QuadraticScalars.ofDirect input{i}).budget = Group04.seed{i}.normal :=',
        f'  ⟨QuadraticScalars.passes _ (by unfold QuadraticNumeric.Entry.Valid; decide +kernel), rfl, rfl⟩',
        '',
        f'#print axioms original{i}',
        '',
    ]
lines += ['run_cmd do',
          '  for target in #['+', '.join(f'``original{i}' for i in ids)+'] do',
          '    for ax in ← Lean.collectAxioms target do',
          '      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do',
          '        throwError "unexpected axiom {ax}"',
          '',
          f'end {module}', '']
source = '\n'.join(lines)
if not dest.is_file() or dest.read_text() != source:
    dest.write_text(source)
build('published-fourier-group04-quadratic-scalars-with-direct-norm16',project,[module],4)
