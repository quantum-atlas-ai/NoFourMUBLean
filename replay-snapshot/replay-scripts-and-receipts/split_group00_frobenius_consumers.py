"""Separate the literal projected matrices from the finite norm proofs that use them."""
import re

from stage_remaining_group00_spectral_boxes import PILOT
from stage_remaining_group00_ball_jets import install

PREFIX = 'MUB6Joint.PilotBox.'
SEEDS = (2346,2569,2598,2634)
BOUND_MODULES = {'Mixed':'MixedBinding','Cubic':'CubicBinding',
                 'Quartic':'QuarticBinding','QJac':'JacobianBinding'}


def source(name):
    return (PILOT/(name+'.lean')).read_text()


def put(name, text):
    install(PILOT/(name+'.lean'),text)


def stage(seed, tensor):
    suffix = f'{tensor}{seed}'
    oldproof = 'FrobeniusRows'+suffix
    data = 'FrobeniusRowData'+suffix
    proof = 'FrobeniusSplitRows'+suffix
    checked_op = 'FrobeniusSplitOperator'+suffix
    old = source(oldproof)
    start = old.index('private theorem row00')
    stop = old.index('private theorem mass_eq')
    assert start < stop
    defs = old[:start].replace(oldproof,data).replace('private def ', 'def ')
    put(data, defs+f'end {PREFIX}{data}\n')
    rows = re.findall(r'^private theorem row\d{2} .*?\n  decide \+kernel\n',old[start:stop],re.M|re.S)
    assert len(rows)==21, (suffix,len(rows))
    parts = []
    for pos in range(0,len(rows),3):
        name = proof+f'Part{pos//3:02}'
        text = f'''import {PREFIX}{data}
import Lean.Elab.Tactic.Decide

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace {PREFIX}{proof}
open {data}

''' + '\n'.join(row.removeprefix('private ') for row in rows[pos:pos+3])+f'\nend {PREFIX}{proof}\n'
        put(name,text)
        parts.append(name)
    theorem = old[stop:].replace(oldproof,proof)
    text = 'import Init.Data.Fin.Lemmas\nimport Init.Data.List.OfFn\n' + ''.join(
        f'import {PREFIX}{p}\n' for p in parts)+f'''import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace {PREFIX}{proof}
open {data}

'''+theorem
    put(proof,text)
    original_operator = 'FrobeniusRowOperator'+suffix
    text = source(original_operator).replace(original_operator,checked_op)
    text = text.replace(f'import {PREFIX}{oldproof}\n',f'import {PREFIX}{proof}\n')
    text = text.replace(oldproof,data).replace(data+'.checked',proof+'.checked')
    put(checked_op,text)

    label = BOUND_MODULES[tensor]
    current = ('Core' if tensor=='Mixed' else 'Rowwise')+label+str(seed)
    name = 'Split'+label+str(seed)
    text = source(current).replace(current,name).replace(original_operator,checked_op)
    if tensor=='Mixed':
        oldlit='MixedProjectionLiteral'+str(seed)
        literal='SplitMixedProjectionLiteral'+str(seed)
        text = text.replace(oldlit,literal)
        put(literal,source(oldlit).replace(oldlit,literal).replace(oldproof,data))
    put(name,text)
    return proof


if __name__=='__main__':
    for seed in SEEDS:
        for tensor in BOUND_MODULES:
            stage(seed,tensor)
