"""Return a redundant native seed-tree slot to the final ordered SC175 edge check."""
from pathlib import Path
from hashlib import sha256
import json
import os
import re
import signal
import subprocess
import time

from continue_proofs_dec03 import e, env, t

scope = 'qatlib-lean-build-825774-f4fd8fd7.scope'
source_key = 'resume-first-tree-Slab04_09'
priority = ('sc175-original-upper-Block384', 'sc175-original-upper-all')
control = ['systemctl', '--user']


def scope_value(name):
    return subprocess.check_output([*control,'show',scope,'-p',name,'--value'],env=env,text=True).strip()


def leased():
    doc = json.loads(subprocess.check_output([e,'pool','status'],env=env,text=True))
    return {x['pid'] for x in doc['leases']}


def waiting(pid):
    proc = Path(f'/proc/{pid}')
    try:
        if (proc/'comm').read_text().strip() != 'qatlib-env':
            return None
        if (proc/'task'/str(pid)/'children').read_text().strip():
            return None
        log=(proc/'fd/1').resolve()
        if log.parent != t or log.suffix != '.log' or log.stem in priority:
            return None
        if (proc/'wchan').read_text().strip() != 'hrtimer_nanosleep':
            return None
        return log.stem
    except OSError:
        return None


def resumed_target():
    file = t/(priority[1]+'.log')
    if not file.exists():
        return False
    log = file.read_text()
    match=re.search(r'^Running as unit: (qatlib-lean-build-[\w-]+\.scope);',log,re.M)
    return match and subprocess.run([*control,'is-active','--quiet',match[1]],env=env).returncode==0


def main():
    assert scope_value('ActiveState') == 'active'
    assert 'lake build MUB6Joint.Seed0Native.Slab04_09' in scope_value('Description')
    assert scope in (t/(source_key+'.log')).read_text()
    assert (t/'first-light-original-all144.exit').read_text().strip()=='0'
    sha = lambda p: sha256(p.read_bytes()).hexdigest()
    arith=t/'seed0-light-qa/.lake/build/lib/lean/MUB6Joint/FirstArithmetic/Whole.olean'
    arith_hash='30f27fb5de6b85cee66156522a692a45a8f4afd5dae5ddf95b513ade3773feb9'
    assert sha(arith)==arith_hash
    assert (t/'sc175-original-upper-Block360.exit').read_text().strip()=='0'
    assert not (t/'sc175-original-upper-Block384.exit').exists()
    known=t.parent/'mub6-certified-cubic-20261202/.lake/mub6-joint/work/package/.lake/build/lib/lean/MUB6Joint/Seed0Native'
    retained = {p.name:sha(p) for p in known.glob('Slab*.olean') if p.is_file()}
    note=t/'seed0-native-checkpoint-for-remaining-sc175-edges.json'
    report={'scope':scope,'exact_complete_arithmetic':arith_hash,'retained_native_objects':retained,
            'priority':list(priority)}
    with note.open('x') as f:
        json.dump(report,f,indent=2);f.write('\n')
    paused={}
    try:
        live=leased()
        for directory in Path('/proc').glob('[0-9]*'):
            pid=int(directory.name)
            if pid in live:
                continue
            key=waiting(pid)
            if key is None:
                continue
            fd=os.pidfd_open(pid)
            try:
                if waiting(pid)!=key:
                    os.close(fd);continue
                signal.pidfd_send_signal(fd,signal.SIGSTOP)
                paused[pid]=(fd,key)
                if (directory/'task'/str(pid)/'children').read_text().strip() or pid in leased():
                    signal.pidfd_send_signal(fd,signal.SIGCONT)
                    os.close(fd)
                    del paused[pid]
            except (FileNotFoundError,ProcessLookupError):
                if pid not in paused:
                    os.close(fd)
        subprocess.run([*control,'stop',scope],env=env,check=True,timeout=30)
        assert scope_value('ActiveState') == 'inactive'
        assert all(sha(known/n)==h for n,h in retained.items())
        print('Preserved',len(retained),'native proofs. Released duplicate slot to the last SC175 edge block.',flush=True)
        deadline=time.monotonic()+230
        while time.monotonic()<deadline and not resumed_target():
            time.sleep(2)
    finally:
        for fd,key in paused.values():
            try:
                signal.pidfd_send_signal(fd,signal.SIGCONT)
            except ProcessLookupError:
                pass
            os.close(fd)
        print('Returned',len(paused),'waiting jobs to normal scheduling.',flush=True)


if __name__=='__main__':
    main()
