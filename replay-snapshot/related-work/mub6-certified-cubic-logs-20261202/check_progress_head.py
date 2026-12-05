"""Check the pending snapshot and its exact prospective PR registration, preserving existing PR content."""
from pathlib import Path
import hashlib,json,os,subprocess,sys
key=sys.argv[1]
L=Path(os.environ['TMPDIR'])
repo=Path.cwd()
api='repos/qatlas-lean-org/qatlas-open-question/pulls/1946'
def pr():return json.loads(subprocess.check_output(['gt','api',api]))
def head():return subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip()
def body(p,sha):
    prev=p['body']; old=p['head']['sha']; base=prev.replace(old,sha)
    a=base.index('### 首球 Stage C\n');b=base.index('按用户要求，本分支另以',a)
    return base[:a]+(L/'pr-compact-block.md').read_text().strip().replace('{head}',sha)+'\n\n'+base[b:]
p=pr();sha=head();old=p['head']['sha']
assert p['state']=='open' and p['head']['ref']=='pursue/mub6-certified-atlas' and p['user']['login']=='agony'
assert '## 研究贡献登记' in p['body'] and not p['labels']
subprocess.run(['git','merge-base','--is-ancestor',old,sha],check=True)
if sys.argv[2]=='check':
    q=dict(p); q['body']=body(p,sha);q['head']={**p['head'],'sha':sha}
    event=L/(key+'-event.json');event.write_text(json.dumps({'pull_request':q,'number':1946}))
    receipt={'head':sha,'old':old,'body_sha':hashlib.sha256(q['body'].encode()).hexdigest()}
    (L/(key+'-pre.json')).write_text(json.dumps(receipt))
    env={**os.environ,'CI_BASE_SHA':p['base']['sha'],'CI_EVENT_PATH':str(event),'PYTHONPATH':str(repo/'python')}
    python='/home/agony/.qatlas-lean-lib/tmp/oq-pr1726/venv/bin/python'
    assert subprocess.run(['git','cat-file','-e',p['base']['sha']+'^{commit}']).returncode==0
    subprocess.run(['git','diff','--check',p['base']['sha'],sha],check=True)
    subprocess.run([python,'-B','-m','qatlib_oq.ci_static'],env=env,check=True)
    subprocess.run([python,'-B','-m','unittest','discover','-s','python/tests','-p','test_*.py'],env=env,check=True)
    print('Passed',sha,flush=True)
else:
    assert sys.argv[2]=='publish'
    receipt=json.loads((L/(key+'-pre.json')).read_text())
    assert (L/(key+'.exit')).read_text().strip()=='0'
    result=(L/(key+'.log')).read_text();assert 'Ran 400 tests' in result and 'valid-fixed-head-structure' in result
    assert receipt['head']==sha and receipt['old']==old
    new=body(p,sha);assert hashlib.sha256(new.encode()).hexdigest()==receipt['body_sha']
    subprocess.run(['git','push','origin',sha+':refs/heads/'+p['head']['ref']],check=True)
    after=pr();assert after['body']==p['body'] and after['head']['sha']==sha
    subprocess.run(['gt','api','-X','PATCH',api,'--input','-'],input=json.dumps({'body':new}),text=True,stdout=subprocess.DEVNULL,check=True)
    done=pr();assert done['body']==new and done['head']['sha']==sha and done['state']=='open'
    print(done['number'],sha)
