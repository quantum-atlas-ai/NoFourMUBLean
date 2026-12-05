"""Test the published side-signature bounds in the first nonlinear target corner."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import sys

run = Path(__file__).resolve().parent
experiments = run.parent/'mub6-fourier-sc175-20261204/pursuits/mub6/experiments'
sys.path.insert(0,str(experiments))
from atlas_affine_transfers import read_atlas, read_dyadic
from export_fourier_side_bounds import signed_modes, dyadic_endpoint
from export_atlas_center_trig import trace

path = run.parent/'mub6-intake-20261201/no-four/proof/seed_atlas/results/seed_atlas_certificate.json.gz'
atlas = read_atlas(path)['seeds']
source = atlas[2346]
cap = source['caps']['caps'][1]
transfer = source['transfers'][cap['group_index']]
rows = transfer['rows']+[i for i in range(6) if i not in transfer['rows']]
cols = transfer['cols']+[j for j in range(6) if j not in transfer['cols']]
phase = list(map(read_dyadic,source['P']))
tangent = list(map(read_dyadic,source['U']))
normal, radius = [read_dyadic(source[k]) for k in ('n','r')]
epsilon = Q(1,65536)
for lower in (False,True):
    indices = [6*rows[i+3*lower]+cols[j+3*(not lower)] for i,j in product(range(3),repeat=2)]
    sl = [[(-1 if lower else 1)*v for v in k] for k in signed_modes()]
    arg = [sum(a*phase[i] for a,i in zip(m,indices)) for m in sl]
    cosine, sine = zip(*(tuple(map(dyadic_endpoint,trace(a)[1][-1])) for a in arg))
    slopes = [[sum(x*tangent[4*i+j] for x,i in zip(m,indices)) for j in range(4)]+m for m in sl]
    radii = [radius]*4+[normal]*9
    widths = [sum(abs(c)*r for c,r in zip(row,radii)) for row in slopes]
    loss = sum(abs(sum(c*x for c,x in zip(cosine,col)))*r for col,r in zip(zip(*slopes),radii))
    margin = sum(sine) - loss - sum(w*w+epsilon*(1+w) for w in widths)
    print('lower',lower,'signed_center',float(sum(sine)),'error',float(sum(sine)-margin),
          'margin',float(margin),'strict',margin>Q(1,20),flush=True)
