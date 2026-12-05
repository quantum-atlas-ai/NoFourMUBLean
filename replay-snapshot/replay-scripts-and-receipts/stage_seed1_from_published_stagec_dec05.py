"""Prepare an exact physical Stage C replay for published atlas seed number 1."""
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import gzip
import json
import subprocess
import sys

from assemble_actual_sc175_upper_join import NEW, put
from continue_proofs_dec03 import t

source = t.parent/'mub6-intake-20261201/no-four'
experiments = NEW/'pursuits/mub6/experiments'
sys.path.insert(0,str(experiments))
from check_atlas_tangent_norms import EXPECTED_SHA256, UPSTREAM, gram_gap_positive, read_atlas, scaled_integers
from check_seed0_hinted_cover import split_table_proof, unpack

from pathlib import Path
result = t/'seed1-original-stagec-trace.json.gz'
out = t/'seed1-from-original-source-stagec'
base = 'NoFourMUBs.KernelAtlas.Seed1Check'
title = 'published seed 1 at the exact radian center and dyadic frame'


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def value(x):
    return Fraction.from_float(float.fromhex(x))


def checked_inputs():
    assert subprocess.check_output(['git','-C',str(source),'rev-parse','HEAD'],text=True).strip()==UPSTREAM
    subprocess.run(['git','-C',str(source),'diff','--quiet','HEAD','--',
                    'kernel_atlas/generators','proof/atlas','proof/seed_atlas/cert'],check=True)
    assert digest(result)=='397d2222eca5342b49af4aa9106956455a31424fe2f4b456546030f3992ec48a'
    trace = json.loads(gzip.decompress(result.read_bytes()))
    assert trace['upstream']==UPSTREAM and trace['atlas_sha256']==EXPECTED_SHA256 and trace['index']==1
    assert trace['result']['ok'] and trace['den']==192
    assert len(trace['labels'])==783 and len(trace['terminal_bins'])==21352
    assert len(set(a for a,_ in trace['terminal_bins']))==21352
    assert all(0<=key<192**5 and 0<=label<783 for key,label in trace['terminal_bins'])
    for graph, key in [('O_hex','O'),('U_hex','U')]:
        rows = [int(row,16) for row in trace[graph]]
        assert len(rows)==783 and all(0<=row<2**783 for row in rows)
        assert sum(row.bit_count() for row in rows)==2*trace['result'][key]
        assert all(((rows[a] >> b) & 1)==((rows[b] >> a) & 1) for a in range(783) for b in range(a))
    bounds = NEW/'pursuits/mub6/notes/atlas-tangent-norm-bounds.json.gz'
    assert digest(bounds)=='dcd9eb789eacbda82b61395bc54d13b49ec55b38779e8354ad27740a632e50df'
    witness = json.loads(gzip.decompress(bounds.read_bytes()))
    assert witness['upstream']==UPSTREAM and witness['atlas_sha256']==EXPECTED_SHA256
    record = read_atlas()[1]
    norms = witness['bounds'][1]
    _, rows, col, full = scaled_integers(record,norms)
    assert all(gram_gap_positive(rows[c::6],col) for c in range(6))
    assert gram_gap_positive(rows,full)
    return record,norms,trace


def stage():
    sys.path.insert(0,str(source/'kernel_atlas/generators'))
    import seed_stagec as g
    record,norms,trace = checked_inputs()
    p = list(map(value,record['P']))
    u = list(map(value,record['U']))
    d = max(q.denominator for q in u)
    assert len(p)==36 and len(u)==144 and all(d%q.denominator==0 for q in u)
    assert d==2**65
    r,n,t_col,lam = map(value,[record['r'],record['n'],*norms])
    frame = [[[int(d*u[4*(6*j+i)+k]) for i in range(6)] for j in range(6)] for k in range(4)]
    p_matrix = [p[i:i+6] for i in range(0,36,6)]
    g.DT=d
    radii = {'rH':r,'n':n,'rcol':t_col*r+n,'rF':lam*r+n}
    data = g.checker_data({'Prad':p_matrix,'That':frame,'rads':radii})
    old = {'rH':data['tp'].rHbar,'n':data['tp'].nbar,
           'rcol':data['par'].rbar,'rF':data['par'].rFbar}
    assert all(radii[k]/(2*g.KB.PI_LO) <= old[k] for k in radii)
    out.mkdir(exist_ok=True)
    stage_dir = out/'numeric'
    stage_dir.mkdir(exist_ok=True)
    g.write_data(stage_dir,base,title,data,p_matrix)
    split_table_proof(stage_dir/'Data.lean')
    g.write_t2data(stage_dir,base,title,data)
    tangent = stage_dir/'T2Data.lean'
    tangent.write_text(tangent.read_text().replace('DT = 2^60',f'DT = {d}'))
    defect = g.write_norm(stage_dir,base,title,p_matrix,frame)
    assert 1 + defect/4 <= data['par'].Kbar**2
    label_radii = []
    labels = []
    for addr,num,den,_ in trace['labels']:
        s = Fraction(num,den)
        radius = Fraction(g.KB.ceil_fr(s*g.KL.SDEN),g.KL.SDEN)
        assert 0 < s <= radius < Fraction(1,10)
        label_radii.append({'source':str(s),'checker':str(radius),'center':addr})
        labels.append((unpack(addr),radius,None))
    g.write_labels(stage_dir,base,title,labels,trace['result']['bins'],
                   'original candidate centers and outward dyadic radii')
    index = {'source_trace_sha256':digest(result),'published_atlas_sha256':EXPECTED_SHA256,
             'published_source_commit':UPSTREAM,'seed_index':1,'frame_denominator':d,
             'radii_radians':{k:str(v) for k,v in radii.items()},
             'checker_bars_cycles':{k:str(v) for k,v in old.items()},
             'operator_defect':str(defect),'original_candidate_label_radii':label_radii,
             'lean_input_sha256':{x.name:digest(x) for x in sorted(stage_dir.glob('*.lean'))}}
    put(out/'exact-inputs.json',(json.dumps(index,indent=2)+'\n').encode())
    print('Exact checker inputs bound to published seed 1; replaying one original phase window.',flush=True)
    return g,data,labels


def main():
    g,cd,labels=stage()
    args=[cd[x] for x in ('par','tc','t2','W0','R5')]
    selected=(0,0)
    ok,stats,hints = g.KL2.run(*args,only=selected,labels=labels)
    report = {'window':list(selected),'accepted':ok,
              'hint_count':len(hints[selected]),'counts':{str(k):x for k,x in stats.items()}}
    put(out/'window00-00.json',(json.dumps(report,indent=2)+'\n').encode())
    if ok:
        put(out/'window00-00-hints.json',(json.dumps(hints[selected],separators=(',',':'))+'\n').encode())
    print(report,flush=True)


if __name__=='__main__':
    main()
