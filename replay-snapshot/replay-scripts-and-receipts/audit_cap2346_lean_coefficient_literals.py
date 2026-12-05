"""Cross-check the actual generated Lean coefficient inputs with exact rational arithmetic."""
from fractions import Fraction
from hashlib import sha256
from itertools import combinations_with_replacement
import json
from pathlib import Path
import re

from continue_proofs_dec03 import t
from stage_factored_mixed_2346 import tangent_columns, frozen_columns
from stage_factored_quartic_2346 import quadratic_columns

project = t/'group00-geometry-qa'
pilot = Path('MUB6Joint/PilotBox')
oq = Path('QatlibOpenQuestions/OpenQuestions/MUB6')
sources = {}


def source(path):
    payload = (project/path).read_bytes()
    sources[str(path)] = sha256(payload).hexdigest()
    return payload.decode()


def numbers(text):
    return [Fraction(number) for number in re.findall(r'-?\d+(?:/\d+)?', text)]


def rows(values, height, width):
    assert len(values) == height*width
    return [values[i:i+width] for i in range(0, len(values), width)]


def declaration(text, prefix, end):
    return text.split(prefix,1)[1].split(end,1)[0]


def dot(first, second):
    return sum(x*y for x,y in zip(first,second,strict=True))


def main():
    origin_source = source(pilot/'Cap2346Subdiv/Origin.lean')
    output_source = source(pilot/'Cap2346Output.lean')
    packed_source = source(pilot/'PackedQuadratic2346.lean')
    shifted_source = source(pilot/'Cap2346AffineResidual/Data.lean')
    chart_source = source(oq/'FourierSeedEnclosures/Group00.lean')
    corners = source(oq/'Group00CornerBounds/Seed2346/Part00.lean')
    corners = declaration(corners,'namespace Cap001\nnamespace Target','end Target')
    pi_source = source(oq/'FourierSeedReuse.lean')
    tangents = source(pilot/'MixedChannelData2346.lean')

    output_scale = int(re.search(r'^def phaseScale : ℤ := (\d+)$',output_source,re.M)[1])
    out = rows(numbers(declaration(output_source,
      'def phaseData : Matrix (Fin 4) (Fin 36) ℤ :=','/--')),4,36)
    output = [[value / output_scale for value in row] for row in out]
    inverse = rows(numbers(declaration(origin_source,
      'def targetInverse : Matrix (Fin 4) (Fin 4) ℚ :=','/--')),4,4)
    target = numbers(declaration(origin_source,'def targetCenter : Fin 4 → ℚ :=','/--'))
    winding = numbers(declaration(origin_source,'def capWinding : Fin 4 → ℤ :=','/--'))
    assert (len(target),winding) == (4,[-1,-1,-1,0])
    phases = numbers(declaration(chart_source,'def seed2346 : Witness where\n  phases :=','  frame :='))
    assert len(phases)==36
    radius = Fraction(re.search(r'^  radius := \(([^)]+)\)$',chart_source,re.M)[1])
    affine = rows(numbers(declaration(corners,'def predictor : Fin 4 → Fin 5 → ℚ :=','/--')),4,5)
    archive = json.loads((t/'group00-original-corner-bounds/Seed2346.json').read_bytes())
    cap, = (entry for entry in archive['records'] if entry['cap']==1)
    assert (cap['kind'],cap['target'])==('T1',2711)
    assert affine==[[Fraction(x) for x in row] for row in cap['rational_grams']['target']['predictor']]

    du, tangent_columns_by_phase = tangent_columns(2346)
    tangent_values = [[int(n) for n in numbers(row)] for row in
        re.findall(r'^private def tangentDataRow\d+ : Array Int := #\[([^\]]+)\]', tangents, re.M)]
    assert tangent_values == [[tangent_columns_by_phase[j][i][k] for j in range(4)] for i in range(6) for k in range(6)]
    dx, frozen = frozen_columns()
    dq, q = quadratic_columns(2346,dx,frozen)
    packed = rows(numbers(declaration(packed_source,'def data : Array (Array Int) :=','/--')),36,16)
    assert packed == [[q[j][i][k] for j in range(16)] for i in range(6) for k in range(6)]
    pi = [Fraction(value,10**int(power)) for value,power in
        ((int(a),b) for a,b in re.findall(r'^def pi(?:Low|High) : ℚ := (\d+)/10\^(\d+)$',pi_source,re.M))]
    assert len(pi)==2 and pi[0]<pi[1]

    fit = declaration(shifted_source,'def capFit : Fit :=','/--')
    scale = int(re.search(r'⟨(\d+),',fit)[1])
    bounds = [tuple(map(int,pair)) for pair in re.findall(r'⟨(-?\d+), (-?\d+)⟩',fit)]
    assert len(bounds)==4+4*4+4*10
    for i,row in enumerate(output):
        for endpoint in pi:
            endpoint_readout = dot(row,phases) + dot(inverse[i],[2*endpoint*w-p for w,p in zip(winding,target,strict=True)])
            lo,hi=bounds[i]
            assert lo <= scale*(endpoint_readout-affine[i][4]) <= hi, ('constant',i)
        for j,vector in enumerate(zip(*tangent_values,strict=True)):
            lo,hi=bounds[4+4*i+j]
            assert lo <= scale*(radius*dot(row,vector)/du-affine[i][j]) <= hi, ('linear',i,j)
        ordered = [radius**2*dot(row,vector)/dq for vector in zip(*packed,strict=True)]
        for col,(j,k) in enumerate(combinations_with_replacement(range(4),2)):
            value = (ordered[4*j+k]+(0 if j==k else ordered[4*k+j]))/2
            lo,hi=bounds[20+10*i+col]
            assert lo <= scale*value <= hi, ('quadratic',i,j,k)
    receipt={'cap':[2346,1,2711], 'checks':{'winding_endpoints':8,'linear':16,'quadratic':40},
             'source_sha256':sources, 'arithmetic':'exact rational',
             'lean_proof_replay':False}
    path=t/'group00-cap001-2346-lean-coefficient-literal-audit.json'
    path.write_text(json.dumps(receipt,indent=2)+'\n')
    print(path)
    print('All 64 exact coefficient checks passed against the active Lean literals.')


if __name__=='__main__':
    main()
