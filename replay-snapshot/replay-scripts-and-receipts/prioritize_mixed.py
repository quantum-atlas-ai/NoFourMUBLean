"""Release the duplicate SC175 diagnostic slot after both analytic targets have returned."""
from pathlib import Path
import json
import os
import signal
import sys
import time
q,t=map(Path,sys.argv[1:3])
proj=q/'.lake/mub6-joint/work/package'
ctrl=220122
for _ in range(5000):
    signature=Path(f'/proc/{ctrl}/cmdline')
    if not signature.exists() or b'KernelAtlas.X.SC175.Subslabs.Cell00_00' not in signature.read_bytes(): break
    log=(t/'chart-and-scoped-SC175.log').read_text()
    named=[('FourierChart','checked_seed'),('Greatest','greatest_of_covers')]
    completed=True
    for mod,decl in named:
        f=proj/'MUB6Joint/Mixed'/(mod+'.lean')
        o=proj/'.lake/build/lib/lean/MUB6Joint/Mixed'/(mod+'.olean')
        failed=f'error: MUB6Joint/Mixed/{mod}.lean:' in log
        passed=o.exists() and o.stat().st_mtime>=f.stat().st_mtime and o.with_suffix('.trace').exists() and decl in o.with_suffix('.trace').read_text()
        completed=completed and (passed or failed)
    if completed:
        # Only stop the alternative layout of the one cell already proved by the baseline checkout.
        for item in Path('/proc').glob('[0-9]*/cmdline'):
            try:
                args=item.read_bytes().split(b'\0')
                if not Path(os.fsdecode(args[0])).name=='lean':continue
                actual=str(q/'.lake/mub6-upstream/kernel_atlas/lean/KernelAtlas/X/SC175/Subslabs/Cell00_00.lean').encode()
                if actual not in args:continue
                if str(ctrl) not in (item.parent/'cgroup').read_text():continue
                os.kill(ctrl,signal.SIGTERM)
                print('Deferred the duplicate cell benchmark after both named analytic targets returned.',flush=True)
                sys.exit(0)
            except (FileNotFoundError, PermissionError, IndexError):
                pass
    time.sleep(12)
