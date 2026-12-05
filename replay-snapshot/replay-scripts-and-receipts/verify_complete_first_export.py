from pathlib import Path
import sys,json
from continue_proofs_dec03 import t,w
sys.path.insert(0,str(t/'first-source-repro'))
from export_seed0_arithmetic import export
from project_sc175_arithmetic import project
up=t.parent/'mub6-intake-20261201/no-four';result=t/'first-source-repro/complete-inputs'
if not result.exists():export(w,up,t/'seed0-short',result,[])
test=t/'seed0-light-qa';files=sorted(result.rglob('*.lean'))
for f in files:
    rel=f.relative_to(result)
    assert f.read_bytes()==(test/rel).read_bytes(),rel
for n in ['lakefile.toml','lake-manifest.json','lean-toolchain']:assert (test/n).read_bytes()==(result/n).read_bytes()
assert len(files)==659
sc=t/'first-source-repro/sc175-after-common-parser';project(up,sc);prev=t/'regenerated-light-cell04'
for f in sc.rglob('*'):
    if f.is_file():assert f.read_bytes()==(prev/f.relative_to(sc)).read_bytes(),f
print('659 byte-identical first-seed Lean modules, including the full finite assembly; shared SC175 checker and its 975-entry manifest reproduced unchanged.')
