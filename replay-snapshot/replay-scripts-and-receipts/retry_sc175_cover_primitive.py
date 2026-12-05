"""Finish the exact continuous cover primitive after verified compiler memory exhaustion."""
import re
from continue_proofs_dec03 import build, done, t

prior = 'sc175-cover-primitive-on-exact-root-data'
assert not done(prior)
assert (t/(prior+'.exit')).read_text().strip()=='1'
assert "lean::memory_exception: excessive memory consumption" in (t/(prior+'.log')).read_text()
project=t/'sc175-upper-shared-geometry'
target=['SC175Consumer.CoverReplay']
for memory in (8,10):
    key=prior+'-'+str(memory)+'gib'
    try:
        build(key,project,target,memory)
    except RuntimeError:
        log=(t/(key+'.log')).read_text()
        if memory==10 or not re.search(r'(memory_exception|out.of.memory|oom.kill)',log,re.I):
            raise
    else:
        break
