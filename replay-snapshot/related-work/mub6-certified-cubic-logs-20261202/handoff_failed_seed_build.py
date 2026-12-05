"""Release this failed full traversal after the current named proof closes, retaining all verified objects."""
from pathlib import Path
import json,os,re,subprocess,time
log=Path('first-seed-whole-fixed.log')
pid=2281583
proc=Path('/proc')/str(pid)
scope='qatlib-lean-build-2189666-26981d51.scope'
def is_ours():
    try:
        return proc.owner()=='agony' and scope in (proc/'cgroup').read_text() and (proc/'cmdline').read_bytes().split(b'\0')[1:]==[b'build',b'MUB6Joint.Seed0Native.Whole',b'']
    except FileNotFoundError:return False
def live_slab():
    for child in Path('/proc').glob('[0-9]*'):
        try:
            if child.owner()!='agony' or scope not in (child/'cgroup').read_text():continue
            args=(child/'cmdline').read_bytes().split(b'\0')
            if not args or Path(os.fsdecode(args[0])).name!='lean':continue
            for arg in args:
                m=re.search(rb'/MUB6Joint/Seed0Native/(Slab\d\d_\d\d)\.lean$',arg)
                if m:return m[1].decode()
        except (OSError,UnicodeError):continue
    return None
while not Path('joined-recursive.exit').exists() and is_ours():time.sleep(5)
if not is_ours():print('Original traversal already terminal');raise SystemExit
assert Path('joined-recursive.exit').read_text().strip()=='0'
change=json.loads(Path('recursive-affected.json').read_bytes())
assert 'Slab00_08' in change['changed'] and change['words']==326422
assert 'error: MUB6Joint/Seed0Native/Slab00_08.lean:244:87: Tactic `decide` failed to reduce' in log.read_text()
start=live_slab()
print('Will preserve the active slab',start,'before releasing',scope,flush=True)
while start and is_ours():
    s=log.read_text()
    if re.search(r'(?:Built|Building) MUB6Joint\.Seed0Native\.'+start+r' \(',s):break
    if live_slab() not in (None,start):break
    time.sleep(5)
if is_ours():
    subprocess.run(['systemctl','--user','stop',scope],check=True)
    print('Stopped the failed Whole build after a named boundary; previous .olean outputs are retained.',flush=True)
