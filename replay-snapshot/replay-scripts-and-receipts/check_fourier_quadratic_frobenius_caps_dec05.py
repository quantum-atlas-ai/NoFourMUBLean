"""Try Frobenius inverse caps against the already verified quadratic continuation estimates."""
from fractions import Fraction as Q
import gzip
import json
from math import isqrt
from pathlib import Path
import sys

from continue_proofs_dec03 import t
pursuit = t.parent/'mub6-fourier-sc175-20261204/pursuits/mub6'
sys.path.insert(0, str(pursuit/'experiments'))
from check_fourier_group00_quadratic import up_sqrt
from export_fourier_wholeball_scalar_rows import bounds

quadratic_file = t/'published-fourier-original-wholeball-quadratic-preflight-dec05.json'
tangent_file = t/'all-original-fourier-physical-tangent-inputs-dec05.json'
scalars_file = pursuit/'notes/fourier-97-wholeball-scalar-witnesses.json.gz'


def check(index, chart, scalar, inverse_norm):
    d = chart['bounds']
    q_norm = Q(d['normal_quadratic_norm_upper'])
    first,second,third,fourth = map(Q,d['projected_jet_norm_upper'])
    mixed,normal,ja2 = map(Q,d['mixed_and_normal_hessian_upper'])
    tau = Q(d['tau'])
    r,budget = scalar['r'],scalar['budget']
    x_norm = 1+Q(1,10**10)
    u_norm = 1+Q(1,10**8)
    phase_quad = q_norm*x_norm
    ud,qd = u_norm*r,phase_quad*r**2
    base = ud+qd/2
    defect = Q(chart['normal_defect_upper'])
    frozen = first*r+second*r*r/2+third*r**3/6+fourth*r**4/24
    speed = u_norm + r*phase_quad
    fifth = inverse_norm*(70*speed**3*phase_quad+10*speed**5+75*phase_quad**2*speed)
    residual = frozen + fifth*r**5/120
    third_jacobian = inverse_norm*x_norm*(7*speed**3+15*speed*phase_quad)
    rate = defect+mixed*r+ja2*r*r/2+third_jacobian*r**3/6
    rate += (normal+inverse_norm*5*x_norm**2*base)*tau+inverse_norm*5*x_norm**3*tau*tau/2
    assert residual >= 0 and 0 <= rate
    gap = budget-(Q(1,2**18)+r*Q(1,2**30)+qd/2+x_norm*tau)
    assert gap == Q(d['phase_margin'])
    return tau*(1-rate)-residual, rate


if __name__ == '__main__':
    scalar={s['seed_index']:bounds(s) for s in json.loads(gzip.decompress(scalars_file.read_bytes()))}
    tangent=json.loads(tangent_file.read_bytes())['seeds']
    originals=json.loads(quadratic_file.read_bytes())['seeds']
    results={}
    for name, chart in originals.items():
        if 'bounds' not in chart:
            continue
        index=int(name)
        known = check(index,chart,scalar[index],Q(chart['inverse_norm_upper']))
        assert known[0]==Q(chart['bounds']['ray_self_mapping_margin'])
        assert known[1]==Q(chart['bounds']['ray_rate_upper'])
        flo = up_sqrt(Q(tangent[name]['inverse_squared']),1,2**16)
        opts = {'frobenius':flo}
        if flo <= 16:
            opts['sixteen']=Q(16)
        report={}
        for tag, cap in opts.items():
            margin, rate = check(index,chart,scalar[index],cap)
            report[tag]={'inverse_norm_upper':str(cap),'ray_self_mapping_margin':str(margin),
                         'ray_rate_upper':str(rate)}
            print(index,tag,float(cap),'margin',float(margin),'passes',margin>0 and rate<1)
        results[name]=report
    (t/'published-fourier-ray-frobenius-alternatives-dec05.json').write_text(json.dumps(results, indent=2)+'\n')
