"""Check the smaller center error and the exact output-weighted Frobenius budgets."""
from fractions import Fraction as Q
import json
from pathlib import Path
import re
import sys

run = Path(__file__).resolve().parent
sys.path.insert(0,str(run.parent/'mub6-fourier-sc175-20261204/pursuits/mub6/experiments'))
from atlas_affine_transfers import ldl, matmul

data = json.loads((run/'group00-cap001-2346-exact-output-matrices.json').read_bytes())
tensors = json.loads((run/'group00-projected-tensors-2346.json').read_bytes())['tensors']
source = run/'group00-geometry-qa/QatlibOpenQuestions/OpenQuestions/MUB6/FourierSeedEnclosures/Group00.lean'
match = re.search(r"def seed2346 : Witness where.*?^  radius := \((\d+/\d+)\)", source.read_text(), re.S|re.M)
r = Q(match[1])
u, x = 1+Q(1,10**8), 1+Q(1,10**10)
b = x*Q(990943,65536)
s = u+b*r
shift = u*r+b*r*r/2
A,C,CW = 1913,1563,677

def mass(data, den):
    return Q(sum(x*x for row in data for x in row),den*den)

assert mass(data['phase'],data['phase_den']) <= A*A
assert mass(data['normal'],data['normal_den']) <= C*C
matrix = [[Q(x,data['gram_den']) for x in row] for row in data['gram']]
gram = matmul(matrix,list(map(list,zip(*matrix))))
_, pivots = ldl([[Q(CW)**2*(i==j)-gram[i][j] for j in range(4)] for i in range(4)])

threshold = {'cubic_residual':13806, 'quartic_residual':41150, 'mixed_derivative':1496,
             'normal_derivative':905, 'quadratic_derivative':871}
for name, tau in threshold.items():
    t = tensors[name]
    m = matmul(data['normal'],t['midpoint_numerators'])
    w = matmul([[abs(a) for a in row] for row in data['normal']],t['box_width_numerators'])
    a = [[abs(x)+y for x,y in zip(u,v)] for u,v in zip(m,w)]
    assert mass(a, t['midpoint_scale']*data['normal_den']) <= tau*tau, name

j0 = C*(Q(1,65536)*r+Q(3,65536)*r*r/2)
j0 += threshold['cubic_residual']*r**3/6 + threshold['quartic_residual']*r**4/24
j0 += CW*(70*s**3*b+10*s**5+75*b*b*s)*r**5/120
j1 = Q(C,2048)+threshold['mixed_derivative']*r+threshold['quadratic_derivative']*r*r/2
j1 += CW*x*(7*s**3+15*s*b)*r**3/6
j2 = threshold['normal_derivative']+5*CW*x*x*shift
j3 = 5*CW*x**3
bounds = [Q(197,10000),Q(156,5),Q(984),Q(3386)]
assert all(j<=z for j,z in zip([j0,j1,j2,j3],bounds))

old = json.loads((run/'group00-cap001-2346-weighted-direct-bounds.json').read_bytes())
post = Q(118,100000)
assert Q(old['reduce_tau_to']) < post
delta = Q(1,480000)
assert 2*36*(2*Q(1,2**23))**2+2*36*Q(1,2**40)**2 <= delta**2
j0,j1,j2,j3 = bounds
rem = j0+j1*post+j2*post**2/2+j3*post**3/6
margin = 1-Q(15,16)-rem-A*delta
assert margin > Q(1,1000)
result = {'source':2346,'cap':1,'target':2711,'predictor_bound':'15/16',
          'phase_map_Frobenius':A,'normal_map_Frobenius':C,'weighted_Gram_operator':CW,
          'output_Gram_LDL_pivots':list(map(str,pivots)),'weighted_tensor_Frobenius':threshold,
          'rounded_jet_bounds':list(map(str,bounds)),'root_bound':str(post),'center_bound':str(A*delta),
          'normal_correction':str(rem),'remaining_margin':str(margin),'kernel_verified':False}
(run/'group00-cap001-2346-weighted-frobenius-budgets.json').write_text(json.dumps(result,indent=2)+'\n')
print(float(margin))
