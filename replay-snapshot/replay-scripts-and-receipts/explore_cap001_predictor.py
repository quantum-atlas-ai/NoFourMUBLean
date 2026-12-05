"""Explore the range of the released quadratic corner predictor on the unit cap."""
from fractions import Fraction as Q
import json
from pathlib import Path
import sys
from itertools import product
import numpy as np
from scipy.optimize import minimize

run = Path(__file__).resolve().parent
pursuit = run.parent / 'mub6-fourier-sc175-20261204/pursuits/mub6'
sys.path.insert(0, str(pursuit / 'experiments'))
from atlas_affine_transfers import PI_RANGE, read_atlas, read_seed, read_dyadic, matmul, inverse
from check_fourier_group00_quadratic import integer_frame

atlas = read_atlas(run.parent/'mub6-intake-20261201/no-four/proof/seed_atlas/results/seed_atlas_certificate.json.gz')
source = atlas['seeds'][2346]
cap = source['caps']['caps'][1]
transfer = source['transfers'][cap['group_index']]
target_center, target_frame, target_radius, _ = read_seed(atlas['seeds'][transfer['target']])
target_inverse = inverse([[target_radius * a for a in row] for row in target_frame])
source_radius = read_seed(source)[2]
phase_data = json.loads((run/'group00-cap001-2346-exact-output-matrices.json').read_bytes())
phase = [[Q(v, phase_data['phase_den']) for v in row] for row in phase_data['phase']]
normal = [[Q(v, phase_data['normal_den']) for v in row] for row in phase_data['normal']]
stored = list(map(read_dyadic, source['P']))
tangent_scale, tangent_columns = integer_frame(2346, atlas['seeds'])
tangent = [[source_radius*Q(col[i][j], tangent_scale) for col in tangent_columns]
           for i, j in product(range(6), repeat=2)]
precise_quad = json.loads((pursuit/'notes/fourier-group00-quadratic-replay.json').read_bytes())['seeds']['2346']
hessian = [[source_radius**2*Q(v, precise_quad['quadratic_denominator']) for v in row]
           for row in zip(*precise_quad['quadratic_numerators'])]
linear = np.array(matmul(phase, tangent), dtype=float)
quadratic = np.array(matmul(normal, hessian), dtype=float).reshape(4, 4, 4)
v = np.array(cap['v'], dtype=float)
h = float(read_dyadic(cap['h']))
axis = v/np.linalg.norm(v)
constraints = [{'type': 'eq', 'fun': lambda x: x@x-1, 'jac': lambda x: 2*x},
               {'type': 'ineq', 'fun': lambda x: (v@x-h)/np.linalg.norm(v), 'jac': lambda x: axis}]
p = np.array(PI_RANGE, dtype=float)[0]
base = np.array(matmul(phase, [[v] for v in stored]), dtype=float)[:,0]
shift = np.array(matmul(target_inverse, [[2*p*w-a] for a,w in zip(target_center,transfer['wind'])]), dtype=float)[:,0]
start = axis
rng = np.random.default_rng(2346)
print('source orientation', source['o'], 'target orientation', atlas['seeds'][transfer['target']]['o'], 'wind',transfer['wind'], 'capHeight',h/np.linalg.norm(v),flush=True)
value = lambda x: base + shift + linear@x + (quadratic @ x @ x)/2
jac = lambda x: linear + quadratic @ x
values=[]
for k in range(20):
    if k != 0:
        step = rng.normal(size=4)
        start = axis+.25*(step-step@axis*axis)
        start /= np.linalg.norm(start)
    res = minimize(lambda x: -(value(x)@value(x)), start,
            jac=lambda x: -2*value(x)@jac(x), constraints=constraints, method='SLSQP',
            options={'maxiter':150,'ftol':1e-13})
    if res.success: values.append(res)
if not values:
    raise RuntimeError('optimizer failed to find a feasible point')
winner = min(values,key=lambda x:x.fun)
print('normAxis',np.linalg.norm(value(axis)),'maxNorm',(-winner.fun)**.5,
      'at', winner.x, 'cos', winner.x@axis, 'constant',base+shift,flush=True)
best = value(winner.x)
gradient = 2*best@jac(winner.x)
lam, mu = np.linalg.lstsq(np.stack([2*winner.x,-axis]).T,gradient,rcond=None)[0]
print('stationary coefficients', lam,mu,mu/np.linalg.norm(v),'normal',v,flush=True)
def hess(x):
    return 2*(jac(x).T @ jac(x))+2*np.einsum('r,rij->ij',value(x),quadratic)-2*lam*np.eye(4)

print('stationary Hessian eigens',np.linalg.eigvalsh(hess(winner.x)),
      'cube corners max Hessian eig', max(np.linalg.eigvalsh(hess(np.array(x)))[-1]
      for x in product((-1,1),repeat=4)),flush=True)
