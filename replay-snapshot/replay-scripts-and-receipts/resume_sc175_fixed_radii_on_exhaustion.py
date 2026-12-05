from continue_proofs_dec03 import t,w,build,done
import time
n='four-original-sc175-at-published-radii';mark=t/(n+'.exit')
while not mark.is_file():time.sleep(20)
if not done(n):
    report=(t/(n+'.log')).read_text().lower()
    if any(s in report for s in ('memory consumption','memory_exception','out of memory','oom-kill')):
        build(n,w/'.lake/mub6-upstream',['KernelAtlas.X.SC175.PilotSlabBars'],14)
