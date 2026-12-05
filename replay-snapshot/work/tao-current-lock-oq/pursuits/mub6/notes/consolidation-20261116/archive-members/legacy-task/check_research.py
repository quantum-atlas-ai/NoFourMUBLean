"""Strictly check branch-local research; never add it to the public library graph."""
from pathlib import Path
import fcntl, json, os, re, subprocess, sys

R = Path(__file__).resolve().parents[2]
S = Path(__file__).resolve().parent / 'lean'
W = Path.home() / '.qatlas-lean-lib/tmp/pursue-mub6-581-local'
BUILD = W / 'research-build'
lockpaths = [R/'.ci/pursue.lock', Path.home()/'.local/state/qatlas/pursue-581/hourly-run.lock', R/'.ci/main-cache.lock', R/'.ci/main-cache.lock.worker']
handles = []
try:
    for path in lockpaths:
        h = path.open('rb'); handles.append(h)
        fcntl.flock(h, fcntl.LOCK_EX | fcntl.LOCK_NB)
except BlockingIOError:
    print('BUSY: an actual kernel lock is held', flush=True); sys.exit(3)
fds = tuple(h.fileno() for h in handles)
for p in [R/'.ci/lean', R/'.lake/packages', R/'.lake/build', BUILD]:
    assert not p.is_symlink() and not str(p.resolve()).startswith(('/tmp/','/var/tmp/'))
files = {'.'.join(p.relative_to(S).with_suffix('').parts): p for p in S.rglob('*.lean')}
pre = {p: p.read_bytes() for p in files.values()}
head = subprocess.check_output(['git','rev-parse','HEAD'],cwd=R,text=True).strip()
print('INPUT_HEAD='+head, flush=True)
print('SOURCE_SCOPE='+json.dumps(sorted(files)), flush=True)
order, active, done = [], set(), set()
def visit(mod):
    if mod in done: return
    assert mod not in active, 'research import cycle'
    active.add(mod)
    for dep in re.findall(r'^import (\S+)',files[mod].read_text(),re.M):
        if dep.startswith('MUB6Research.'):
            assert dep in files, 'missing research source '+dep
            visit(dep)
    active.remove(mod); done.add(mod); order.append(mod)
for mod in sorted(files): visit(mod)
lake = str(R/'.ci/lean/bin/lake')
def run(argv, env=None):
    print('ARGV='+json.dumps(argv),flush=True)
    code=subprocess.run(argv,cwd=R,env=env,pass_fds=fds).returncode
    print('EXIT='+str(code),flush=True)
    if code: sys.exit(code)
public = sorted({dep for p in files.values() for dep in re.findall(r'^import (\S+)',p.read_text(),re.M) if not dep.startswith('MUB6Research.')})
run([lake,'--no-cache','build',*public,'Tests.MutuallyUnbiasedRegression','Tests.MUB6ProductBasesRegression','Tests.MUB6CanonicalRegression','Tests.MUB6StabilityRegression'])
leanpath=subprocess.check_output([lake,'--no-cache','env','printenv','LEAN_PATH'],cwd=R,text=True,pass_fds=fds).strip()
env=dict(os.environ,LEAN_PATH=str(BUILD)+os.pathsep+leanpath)
for mod in order:
    output=BUILD/Path(*mod.split('.')).with_suffix('.olean'); output.parent.mkdir(parents=True,exist_ok=True)
    run([str(R/'.ci/lean/bin/lean'),'--trust=0','-DautoImplicit=false','-DwarningAsError=true','--root='+str(S),str(files[mod]),'-o',str(output)],env)
assert all(p.read_bytes()==data for p,data in pre.items()), 'source changed during checking'
assert head==subprocess.check_output(['git','rev-parse','HEAD'],cwd=R,text=True).strip(), 'HEAD changed'
print('STRICT_RESEARCH_PASS='+str(len(order))+' HEAD='+head,flush=True)
