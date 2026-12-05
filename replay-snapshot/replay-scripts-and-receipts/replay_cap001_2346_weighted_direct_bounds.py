"""Quantify the weighted Gram correction of the actual dyadic seed 2346 predictor."""
from fractions import Fraction as Q
from pathlib import Path
import json
from math import isqrt
import sys

run = Path(__file__).resolve().parent
worktree = run.parent / 'mub6-fourier-sc175-20261204'
pursuit = worktree/'pursuits/mub6'
sys.path.insert(0, str(pursuit/'experiments'))
from atlas_affine_transfers import read_atlas, read_seed, read_dyadic, matmul
from check_fourier_group00_quadratic import spectral_upper

weights = json.loads((run/'group00-cap001-2346-exact-output-matrices.json').read_bytes())
u = Q(1) + Q(1,10**8)
x = Q(1) + Q(1,10**10)
b = x*Q(990943,65536)
tau = Q(1355,2**20)
atlas_dir = run.parent/'mub6-intake-20261201/no-four'
atlas = read_atlas(atlas_dir/'proof/seed_atlas/results/seed_atlas_certificate.json.gz')
r = read_seed(atlas['seeds'][2346])[2]
cap = atlas['seeds'][2346]['caps']['caps'][1]
n2 = sum(v*v for v in cap['v'])
height = read_dyadic(cap['h'])
delta2 = r*r*(1-height*height/n2)
speed = u+b*r
shift = u*r+b*r*r/2

def spectral_box(box):
    c = weights['normal']
    radius = box['box_width_numerators']
    mid = box['midpoint_numerators']
    scale = int(box['midpoint_scale'])*weights['normal_den']
    bounded_mid = matmul(c,mid)
    bounded_radius = matmul([[abs(v) for v in row] for row in c],radius)
    err2 = sum(v*v for row in bounded_radius for v in row)
    grid = 2**24
    err = Q(isqrt(err2*grid*grid)//scale+1,grid)
    return spectral_upper(bounded_mid,scale,grid)+err

tensors = json.loads((run/'group00-projected-tensors-2346.json').read_bytes())['tensors']
bounds = {k:spectral_box(box) for k,box in tensors.items()}
norm_w = Q(weights['exact_upper_bounds']['weighted_gram'])
norm_c = Q(weights['exact_upper_bounds']['normal_map'])
norm_a = Q(weights['exact_upper_bounds']['phase_map'])

unweighted_l5 = 16*(70*speed**3*b+10*speed**5+75*b*b*speed)
unweighted_q = Q(1,2048)+Q(1378961,65536)*r+Q(3352213,16384)*r*r/2
unweighted_q += 16*x*(7*speed**3+15*speed*b)*r**3/6 + 56*x*x*tau
unweighted_res = Q(1,65536)*r+Q(3,65536)*r*r/2+Q(12968429,32768)*r**3/6
unweighted_res += Q(9993991,32768)*r**4/24+unweighted_l5*r**5/120
assert 0 <= unweighted_q < 1 and unweighted_res <= (1-unweighted_q)*tau
tau_p = unweighted_res/(1-unweighted_q)

j0 = norm_c*(Q(1,65536)*r+Q(3,65536)*r*r/2)
j0 += bounds['cubic_residual']*r**3/6+bounds['quartic_residual']*r**4/24
j0 += norm_w*(70*speed**3*b+10*speed**5+75*b*b*speed)*r**5/120
j1 = norm_c/2048+bounds['mixed_derivative']*r+bounds['quadratic_derivative']*r*r/2
j1 += norm_w*x*(7*speed**3+15*speed*b)*r**3/6
j2 = bounds['normal_derivative'] + 5*norm_w*x*x*shift
j3 = 5*norm_w*x**3
normal_error = j0+j1*tau_p+j2*tau_p**2/2+j3*tau_p**3/6
quad = json.loads((pursuit/'notes/fourier-group00-quadratic-replay.json').read_bytes())['seeds']['2346']
projected_hessian = spectral_upper(matmul(weights['normal'], list(zip(*quad['quadratic_numerators']))),
                                    weights['normal_den']*quad['quadratic_denominator'],2**24)
taylor_error = projected_hessian*delta2/2
center_error = norm_a*Q(1,2**18)
prior = Q(json.loads((run/'group00-original-corner-bounds/Seed2346.json').read_bytes())
          ['records'][1]['rational_grams']['target']['budget'])
report = {'source_seed':2346,'cap':1,'target':weights['target'],'tensor_bounds':{k:str(v) for k,v in bounds.items()},
          'reduce_tau_to':str(tau_p),'weighted_bounds':list(map(str,[j0,j1,j2,j3])),
          'weighted_normal_error':str(normal_error),'taylor_fit_error':str(taylor_error),
          'center_error_from_current_bound':str(center_error),'original_gram_budget':str(prior)}
(run/'group00-cap001-2346-weighted-direct-bounds.json').write_text(json.dumps(report,indent=2)+'\n')
for key,value in [('original_tube',tau),('smaller_tube',tau_p),('weighted_normal_error',normal_error),
                  ('taylor_fit_error',taylor_error),('phase_center_error',center_error),('original_gram_budget',prior)]:
    print(key,float(value),flush=True)

