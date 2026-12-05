from continue_proofs_dec03 import t,strict,build,done
import time
key='pilot-analytic-source-to-matched'
flag=t/(key+'.exit');log=t/(key+'.log')
while not flag.exists() or flag.stat().st_mtime_ns<log.stat().st_mtime_ns:time.sleep(15)
if not done(key):
 s=log.read_text().lower()
 if any(x in s for x in ['memory_exception','memory consumption','out of memory','oom','killed']):
  build(key,strict/'.lake/mub6-joint/work/package',['MUB6Joint.SideSigns.SourceBridge'],10)
