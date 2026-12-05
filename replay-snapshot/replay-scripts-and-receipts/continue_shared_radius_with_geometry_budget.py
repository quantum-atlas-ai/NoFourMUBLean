import complete_shared_radius as driver
from continue_proofs_dec03 import t, build
assert 'lean::memory_exception' in (t/'shared-release-geometry.log').read_text()
def native_build(k,p,mods,mem=4):
    try:
        build(k,p,mods,max(mem,10))
    except RuntimeError:
        log=(t/(k+'.log')).read_text().lower()
        if not any(x in log for x in ('memory_exception','out of memory','oom-kill')):raise
        build(k,p,mods,14)
driver.build=native_build
driver.main()
