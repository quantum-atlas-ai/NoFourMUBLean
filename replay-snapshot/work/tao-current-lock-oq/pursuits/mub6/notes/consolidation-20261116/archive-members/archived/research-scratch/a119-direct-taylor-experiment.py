"""Exact feasibility test for simpler pair enclosures; not a Lean-checked root proof."""
from pathlib import Path
from fractions import Fraction as F
from math import factorial
import json
W=Path('/home/timidly/.qatlas-lean-lib/tmp/pursue-mub6-581-local')
D=W/'Sun2610-12180v1/replay-complete-20261010/full'
roots=[json.loads(s) for s in (D/'independent_roots.jsonl').read_text().splitlines()]
pairs=[json.loads(s) for s in (D/'independent_pairs.jsonl').read_text().splitlines()]
small={r['label']:r for r in roots if r['size']=='small'}
assert len(small)==48
Q=2**44
centers={a:[F(l+h,2*Q) for l,h in r['domain']] for a,r in small.items()}
radii={a:[F(h-l,2*Q) for l,h in r['domain']] for a,r in small.items()}
# Conservative degree-32 bound matching Mathlib taylor_mean_remainder_bound (denominator 32!).
# A complete Lean instantiation of the derivative and polynomial identity is still required.
remainder=F(7**33,factorial(32))
coeff_s=[F((-1)**((n-1)//2),factorial(n)) if n%2 else F(0) for n in range(33)]
coeff_c=[F((-1)**(n//2),factorial(n)) if n%2==0 else F(0) for n in range(33)]
def poly(coeff,x):
 y=F(0)
 for c in reversed(coeff):y=y*x+c
 return y
minimum=None; failed120=[]; failed192=[]; tested=0
for row in pairs:
 if row['possible_edge']:continue
 a,b=row['a'],row['b'];re=F(1);im=F(0);radius=5*remainder
 for j in range(5):
  x=centers[b][j]-centers[a][j];assert abs(x)<=7
  re+=poly(coeff_c,x);im+=poly(coeff_s,x)
  radius+=radii[a][j]+radii[b][j]
 gap=max(F(0),abs(re)-radius,abs(im)-radius);tested+=1
 if minimum is None or gap<minimum[0]:minimum=(gap,a,b,radius)
 if gap<=F(1,20):failed120.append([a,b])
 if gap<=F(1,32):failed192.append([a,b])
assert tested==1092
result={'checked_nonedges':tested,'degree':32,'argument_limit':'7','remainder':str(remainder),
 'minimum_raw_gap':str(minimum[0]),'minimum_pair':list(minimum[1:3]),
 'minimum_gap_decimal_for_display':float(minimum[0]),'radius_at_minimum':str(minimum[3]),
 'failures_raw_1_over_20':failed120,'failures_raw_1_over_32':failed192,
 'scope':'Exact rational endpoint experiment; Taylor/Lipschitz and root-domain semantics not instantiated in Lean here.'}
output=W/'a119-direct-taylor-experiment.json'
with output.open('x') as f:json.dump(result,f,indent=2)
print(json.dumps({k:v for k,v in result.items() if k not in ['minimum_raw_gap','radius_at_minimum']},indent=2))
