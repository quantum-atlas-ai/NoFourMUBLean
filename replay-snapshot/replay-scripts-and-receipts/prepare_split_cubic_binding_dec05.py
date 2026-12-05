"""Stage row-by-row kernel replay of the original 2346 cubic interval binding."""

import json
from hashlib import sha256
from pathlib import Path

from assemble_actual_sc175_upper_join import put
from continue_proofs_dec03 import t


base = Path('MUB6Joint/PilotBox')
work = t/'group00-geometry-qa'
out = t/'group00-2346-cubic-binding-by-rows'
module = 'MUB6Joint.PilotBox.CubicBinding2346'
name = 'CubicBinding2346'
namespace = f'namespace {module}'
end = f'end {module}'


def exact_rows():
    source = (work/base/(name+'.lean')).read_text()
    main, checks = source.split('private theorem matches (i : Fin 21) (j : Fin 64) :\n',1)
    statement, final = checks.split(' := by\n  revert j\n  fin_cases i <;> decide +kernel\n\n',1)
    definitions = main.replace('private abbrev ', 'abbrev ').replace('private def ', 'def ')
    definitions = definitions.replace('private theorem ', 'theorem ')
    definitions += '/-- Exact integer binding of one cubic midpoint and width. -/\n'
    definitions += 'abbrev EntryMatches (i : Fin 21) (j : Fin 64) : Prop :=\n' + statement
    definitions += '\n\n' + end + '\n'
    groups = base/name
    files = {groups/'Data.lean': definitions}
    row_imports = []
    row_proofs = []
    for i in range(21):
        row = f'Row{i:02d}'
        proof = f'row{i:02d}'
        row_imports.append(f'import {module}.{row}')
        row_proofs.append(f'  · exact {proof} j')
        files[groups/(row+'.lean')] = (
            f'import {module}.Data\n\n'
            'set_option autoImplicit false\n'
            'set_option warningAsError true\n'
            'set_option maxHeartbeats 0\n'
            'set_option maxRecDepth 50000\n\n'
            f'{namespace}\n\n'
            f'/-- Match all original cubic coefficients in projected output row {i}. -/\n'
            f'theorem {proof} : ∀ j, EntryMatches {i} j := by\n'
            f'  decide +kernel\n\n{end}\n')
    remaining = 'set_option'+source.split('set_option',1)[1].split('private abbrev src',1)[0]
    remaining += 'private theorem matches (i : Fin 21) (j : Fin 64) : EntryMatches i j := by\n'
    remaining += '  fin_cases i\n'+'\n'.join(row_proofs)+'\n\n'+final
    files[base/(name+'.lean')] = '\n'.join(row_imports)+'\n\n'+remaining

    assert all(statement in file for path,file in files.items() if path==groups/'Data.lean')
    result = {'original_source_sha256':sha256(source.encode()).hexdigest(),'sources':{}}
    for path, text in files.items():
        content = text.encode()
        put(out/path,content)
        result['sources'][path.as_posix()] = sha256(content).hexdigest()
    save = out/'source-bindings.json'
    put(save,(json.dumps(result,indent=2)+'\n').encode())
    print(f'Staged {len(files)-2} independent exact rows from {source.count(chr(10))} source lines.')


if __name__ == '__main__':
    exact_rows()
