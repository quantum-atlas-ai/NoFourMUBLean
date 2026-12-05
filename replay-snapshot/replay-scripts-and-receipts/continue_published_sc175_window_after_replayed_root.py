"""Read back an audited original SC175 window and build its published-radius consumer."""
from pathlib import Path
import subprocess
import sys
from time import sleep

from continue_proofs_dec03 import build, t
from resume_sc175_light_after_priority_dec05 import audit, project
import stage_two_more_sc175_windows as runner

row, col = map(int,sys.argv[1:])
assert 0<=row<12 and 0<=col<12
cell=f'Cell{row:02}_{col:02}'
while not audit(cell):
    sleep(20)
direct=audit(cell)
raw=t/f'sc175-cell{row:02}-{col:02}-original-root-retained.json'
subprocess.run([sys.executable,'-B',t/'retain_sc175_pinned_cell.py',project,'.',raw,str(row),str(col)],
               check=True)
receipt=runner.read(raw)
assert receipt['theorem']==direct['theorem']
assert receipt['olean_sha256']==direct['object_sha256']
assert receipt['source_sha256']==direct['source_sha256']
assert receipt['axioms']==direct['axioms']==['propext']
window={(row,col):(cell,receipt)}
runner.module=f'SC175Consumer.AuditedBars{row:02}{col:02}'
runner.name=Path(*runner.module.split('.'))
runner.result=t/f'sc175-cell{row:02}-{col:02}-continuous-receipt.json'
runner.group=f'NoFourMUBs.KernelAtlas.X.SC175.AuditCover.At{row:02}{col:02}'
runner.key=f'sc175-window-{row:02}-{col:02}-at-published-radii'
runner.install(window)
build(runner.key,runner.out,[runner.module],6)
runner.record(window)
