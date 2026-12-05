"""Keep the released Fourier phase matrix unchanged and avoid importing return X to read it."""
from hashlib import sha256
import json
from pathlib import Path

from continue_proofs_dec03 import build, strict, t

current=t/'sc175-upper-four-source-joint'
frozen=strict/'.lake/mub6-joint/work/package'
frozen_source='lean/NoFourMUBs/X/Main.lean'
kernel_source='MUB6Joint/FourierEnclosureGeometry.lean'


def digest(s):
    return sha256(s.encode()).hexdigest()


def replace(path,text):
    temporary=path.with_suffix('.lean.pending')
    temporary.write_text(text)
    temporary.replace(path)


def stage():
    records={}
    names=set()
    for joint in (current,frozen):
        lock=json.loads((joint/'lake-manifest.json').read_bytes())
        original=(joint/next(d['dir'] for d in lock['packages'] if d['name']=='OQMUB6Replay')).resolve()
        main=original/frozen_source
        center=main.with_name('Center.lean')
        old=main.read_text()
        assert 'import NoFourMUBs.X.Center\n' not in old
        a=old.index('/-- `I6 → ℕ` in the order')
        b=old.index('/-- The horizontal phase quotient distance',a)
        released=old[a:b]
        assert 'def fidx' in released and 'noncomputable def PF' in released
        names.add(digest(released))
        text='''import NoFourMUBs.Horizontal

open Matrix Hadamard6

namespace NoFourMUBs.X

'''+released+'end NoFourMUBs.X\n'
        assert not center.exists()
        replace(center,text)
        new='import NoFourMUBs.X.Center\n'+old[:a]+old[b:]
        replace(main,new)
        consumer=joint/kernel_source
        before=consumer.read_text()
        assert before.count('import NoFourMUBs.X.Main\n')==1
        after=before.replace('import NoFourMUBs.X.Main\n','import NoFourMUBs.X.Center\n')
        replace(consumer,after)
        records[str(joint)]={'original_main_sha256':digest(old),'rest_of_main_sha256':digest(new),
                             'unchanged_phase_definitions_sha256':digest(released),
                             'phase_module_sha256':digest(text),'consumer_sha256':digest(after)}
    assert len(names)==1
    (t/'released-fourier-phase-definitions-split.json').write_text(json.dumps(records,indent=2)+'\n')


def main():
    receipt=t/'released-fourier-phase-definitions-split.json'
    if not receipt.is_file():
        stage()
    build('group00-affine-certificate-uses-audited-local-exclusion-current-lock',current,
          ['MUB6Joint.Mixed.AffineCertificate'],6)


if __name__=='__main__':
    main()
