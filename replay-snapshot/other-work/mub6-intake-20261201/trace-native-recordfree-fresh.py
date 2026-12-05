import json
import re
import sys
import time
from pathlib import Path

root = Path.cwd()
runs = Path('/sys/fs/cgroup/user.slice/user-1002.slice/user@1002.service/qatlib.slice/qatlib-lean.slice')
parent = Path('/proc') / sys.argv[1]
source = root / 'native-recordfree-fresh.log'
receipt = root / 'native-recordfree-fresh-resource.jsonl'
while parent.exists():
    content = source.read_text(errors='replace') if source.exists() else ''
    matched = re.search(r'Running as unit: ([\w.-]+\.scope)', content)
    if matched:
        break
    time.sleep(2)
else:
    raise SystemExit('fresh did not start a cgroup')
unit = runs / matched[1]
last_events = None
next_sample = 0
with receipt.open('w') as out:
    while unit.is_dir():
        try:
            proc = dict(line.split() for line in (unit/'memory.events').read_text().splitlines())
            now = time.time()
            if now >= next_sample or proc != last_events:
                entry = {'utc':now, 'unit':unit.name, 'events':proc}
                for n in ('memory.current','memory.peak','memory.max','cpu.max','cpu.stat','io.pressure'):
                    entry[n] = (unit/n).read_text().strip()
                out.write(json.dumps(entry,sort_keys=True)+'\n')
                out.flush()
                next_sample = now + 25
                last_events = proc
            time.sleep(1)
        except FileNotFoundError:
            break
