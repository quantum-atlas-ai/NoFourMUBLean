"""Resume the single cap consumer that repeatedly paged its 7 GiB imported object graph at a 4 GiB limit."""
from pathlib import Path
from datetime import datetime
import hashlib
import json
import subprocess
import time

from continue_proofs_dec03 import build,done,env,strict,t

key='pilot-cap-geometric-consumer'
project=strict/'.lake/mub6-joint/work/package'
target='MUB6Joint.Mixed.Group00CapTransfers'
def resume():
    if done(key): return
    f=t/(key+'.log')
    recorded=(t/'cap-consumer-memory-retry.json')
    if not recorded.exists():
        supervisor=Path('/proc/3911541')
        process=Path('/proc/4178109')
        if not (supervisor/'cmdline').exists() or not (process/'cmdline').exists():
            if done(key):return
            raise RuntimeError('original compiler changed before measuring its cache pressure')
        assert target in (supervisor/'cmdline').read_bytes().decode().replace('\0',' ')
        assert (supervisor/'fd/1').resolve()==f.resolve()
        assert 'Group00CapTransfers.lean' in (process/'cmdline').read_bytes().decode()
        group=(process/'cgroup').read_text().strip().split('::')[1]
        assert group.endswith('/qatlib-lean-build-3911541-7ee95581.scope') and group.split('/')[-1] in f.read_text()
        cg=Path('/sys/fs/cgroup')/group[1:]
        mapped=sum(int(y,16)-int(x,16) for row in (process/'maps').read_text().splitlines()
                   if '.olean' in row for x,y in [row.split()[0].split('-')])
        read=int((process/'io').read_text().split('read_bytes: ')[1].splitlines()[0])
        assert read>4*mapped and int((cg/'memory.max').read_text())==4*2**30
        record={'time':datetime.now().astimezone().isoformat(),'target':target,'mapped_object_bytes':mapped,
                'read_bytes':read,'memory_limit_bytes':4*2**30,'retry_bytes':10*2**30,'old_scope':group.split('/')[-1],
                'source_sha256':hashlib.sha256((project/'MUB6Joint/Mixed/Group00CapTransfers.lean').read_bytes()).hexdigest()}
        recorded.write_text(json.dumps(record,indent=2)+'\n')
        subprocess.run(['systemctl','--user','stop',group.split('/')[-1]],env=env,check=True)
    while not (t/(key+'.exit')).exists(): time.sleep(2)
    build(key,project,[target],10)

if __name__=='__main__':resume()
