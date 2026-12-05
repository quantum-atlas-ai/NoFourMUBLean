"""Factor the original 2346 cubic check before its 21-output left projection."""
from hashlib import sha256
import json
from pathlib import Path
import sys

from assemble_actual_sc175_upper_join import put
from continue_proofs_dec03 import build, t

work = t/'group00-geometry-qa'
path = Path('MUB6Joint/PilotBox')
module = 'MUB6Joint.PilotBox.FactoredExactCubic2346'
namespace = f'namespace {module}'
end = f'end {module}'


def once(text,before,after):
    assert text.count(before)==1,before
    return text.replace(before,after)


def stage():
    direct = (work/path/'CubicBinding2346.lean').read_text()
    old = (work/path/'SplitCubicBinding2346.lean').read_text()
    head = old.split('private theorem channels (p : Fin 30)',1)[0]
    head = head.replace('SplitCubicBinding2346', 'FactoredExactCubic2346')
    head = head.replace('FrobeniusSplitOperatorCubic2346','ProjectedCubic2346')
    head = head.replace('private abbrev ','abbrev ').replace('private def ','def ').replace('private theorem ','theorem ')
    head = once(head,'def channelMatch','/-- Equality to the packed arithmetic for a true physical Gram channel. -/\ndef channelMatch')
    head = once(head,'theorem packed_terms','/-- The same corrected phase coefficients and quadratic grid in packed form. -/\ntheorem packed_terms')
    projection = old.split('private def projectedMatch',1)[1].split('private theorem projected_check',1)[0]
    projection = '/-- Check the separately weighted channel values against the original cubic interval. -/\ndef projectedMatch'+projection
    projection = projection.replace('FrobeniusSplitOperatorCubic2346','ProjectedCubic2346')
    files = {
        path/'FactoredExactCubic2346/Data.lean':head+projection+end+'\n',
    }
    imports = []
    for label, size, theorem, extras in (
            ('Physical',30,'channelMatch','  unfold channelMatch\n  rw [packed_terms]\n'),
            ('Projected',21,'projectedMatch','  unfold projectedMatch\n')):
        for i in range(size):
            name=f'{label}{i:02}'
            imports.append(f'import {module}.{name}')
            exact = f'''import {module}.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

{namespace}

/-- The original {label.lower()} cubic coefficients in row {i} agree with the checked table. -/
theorem {label.lower()}{i:02} (j : Fin 64) : {theorem} {i} j := by
{extras}  fin_cases j <;> decide +kernel

#print axioms {label.lower()}{i:02}

{end}
'''
            files[path/'FactoredExactCubic2346'/f'{name}.lean']=exact
    headers = direct.split('private abbrev src',1)[0].split('set_option',1)[1]
    headers = 'set_option'+headers.replace('namespace MUB6Joint.PilotBox.CubicBinding2346',namespace)
    intro = '\n'.join(imports)+'\nimport Lean.Util.CollectAxioms\n\n'+headers
    physical = 'private theorem channels (i : Fin 30) (j : Fin 64) : channelMatch i j := by\n  fin_cases i\n'
    physical += ''.join(f'  · exact physical{i:02} j\n' for i in range(30))
    projected = 'private theorem projected_check (i : Fin 21) (j : Fin 64) : projectedMatch i j := by\n  fin_cases i\n'
    projected += ''.join(f'  · exact projected{i:02} j\n' for i in range(21))
    matches = 'private theorem matches'+old.split('private theorem matches',1)[1].split('/-- The exact physical cubic matrix',1)[0]
    matches = matches.replace('FrobeniusSplitOperatorCubic2346','ProjectedCubic2346')
    body = '/-- The exact physical cubic matrix'+direct.split('/-- The exact physical cubic matrix',1)[1]
    body = body.replace('end MUB6Joint.PilotBox.CubicBinding2346',end)
    # The shortened common denominator is checked by Data.denominators.
    body = once(body,'terms domain (dm*dp)','terms domain common')
    body = once(body,'[TensorEnclosures.combined,Fin.sum_univ_succ,terms,Term.physical_reindex','[TensorEnclosures.combined,Fin.sum_univ_succ,terms,tensors,Term.physical_reindex')
    files[path/'FactoredExactCubic2346.lean']=intro+'\n'+physical+'\n'+projected+'\n'+matches+body
    for name,contents in files.items():
        put(work/name,contents.encode())
    receipt = {str(k):sha256(v.encode()).hexdigest() for k,v in files.items()}
    (t/'group00-2346-factored-cubic-source-bindings.json').write_text(json.dumps(receipt,indent=2)+'\n')
    print(len(receipt),'shards bind to the original cubic spectral interval',flush=True)


def consume_after():
    from time import sleep

    # Use the new coefficient decomposition if the direct arithmetic build has
    # not already supplied the theorem after the fast independent shards pass.
    build('group00-2346-first-cubic-projected-row',work,[module+'.Projected00'],4)
    build('group00-2346-first-cubic-physical-channel',work,[module+'.Physical00'],4)
    key='group00-2346-real-cubic-predictor-interval-kernel'
    log, mark=(t/(key+suffix) for suffix in ('.log','.exit'))
    if mark.is_file() and mark.stat().st_mtime_ns>=log.stat().st_mtime_ns and mark.read_text().strip()=='0':
        return
    build('group00-2346-factored-cubic-all-coefficients',work,[module],4)


if __name__=='__main__':
    stage()
    if '--run' in sys.argv[1:]:
        consume_after()
