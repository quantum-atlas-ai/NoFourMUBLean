"""Consume the newly audited original window (3,8) at the physical bars."""
from pathlib import Path
import stage_two_more_sc175_windows as runner
from continue_proofs_dec03 import build,t

raw = t/'sc175-cell03-08-original-root-retained.json'
exact = runner.read(raw)
assert exact['theorem']=='NoFourMUBs.KernelAtlas.X.SC175.sub2_3_8'
assert exact['words']==12849 and exact['axioms']==['propext']
records = {(3,8):('Cell03_08',exact)}
runner.module = 'SC175Consumer.AuditedBars0308'
runner.name = Path(*runner.module.split('.'))
runner.result = t/'sc175-cell03-08-continuous-receipt.json'
runner.group = 'NoFourMUBs.KernelAtlas.X.SC175.AuditCover.At0308'
runner.key = 'sc175-window-03-08-at-original-bars-8gib'
runner.install(records)
build(runner.key,runner.out,[runner.module],8)
runner.record(records)
