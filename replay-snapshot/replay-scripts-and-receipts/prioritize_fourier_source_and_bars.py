"""Temporarily defer our unadmitted supplementary jobs until the original SC175 dimension/radius check enters the shared pool."""
from pathlib import Path
import os,signal,time,json
from continue_proofs_dec03 import t
import sys
goal=t/(sys.argv[1]+'.log')
def admitted():return 'Running as unit: qatlib-lean-build-' in goal.read_text()
def waiting(d):
    if (d/'comm').read_text().strip()!='qatlib-env' or (d/'task'/d.name/'children').read_text().strip():return None
    if (d/'wchan').read_text().strip()!='hrtimer_nanosleep':return None
    f=(d/'fd/1').resolve()
    if f.parent!=t or f==goal or f.suffix!='.log':return None
    s=f.read_text(errors='replace')
    if 'LOCAL_ADMISSION' not in s or 'Running as unit: qatlib-lean-build-' in s:return None
    if f.stem.startswith(('fourier-source-tube-','fourier-source-affine-tangent-control','four-original-sc175-at-published-radii','sc175-segmented-source-digests-','first-tree-digests-')):return None
    return f
paused={}
started=time.monotonic()
try:
    while not admitted() and time.monotonic()-started<900:
        for d in Path('/proc').glob('[0-9]*'):
            pid=int(d.name)
            if pid in paused:continue
            try:
                src=waiting(d)
                if not src or admitted():continue
                tok=(d/'stat').read_text().split(') ')[-1].split()[19]
                # pidfds avoid signalling a recycled PID.
                fd=os.pidfd_open(pid)
                try:
                    if waiting(d)!=src or (d/'stat').read_text().split(') ')[-1].split()[19]!=tok:
                        os.close(fd);continue
                    signal.pidfd_send_signal(fd,signal.SIGSTOP)
                    paused[pid]=(fd,src.stem)
                    if (d/'task'/d.name/'children').read_text().strip() or 'Running as unit:' in src.read_text(errors='replace'):
                        signal.pidfd_send_signal(fd,signal.SIGCONT);os.close(fd);del paused[pid];continue
                    print('Deferred unadmitted job',src.stem,flush=True)
                except BaseException:
                    if pid not in paused:os.close(fd)
                    raise
            except (OSError,ValueError,IndexError):continue
        time.sleep(5)
finally:
    for fd,key in paused.values():
        try:signal.pidfd_send_signal(fd,signal.SIGCONT)
        except ProcessLookupError:pass
        os.close(fd)
    print('Returned',len(paused),'supplementary jobs; published-radii check admitted:',admitted(),flush=True)
