import subprocess,json,re
from pathlib import Path
api='repos/qatlas-lean-org/qatlas-open-question/pulls/1946'
get=lambda:json.loads(subprocess.check_output(['gt','api',api]))
pr=get();head=subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip()
assert pr['head']['sha']==head and pr['state']=='open'
old=pr['body'];om=re.search(r'"head": "([a-f0-9]{40})"',old)[1]
b=old.replace(om,head).replace('目前纳入 16 批、494/741 行、121,771 个不同标签对。','远端连续回执覆盖 16 批、494/741 行、121,771 个不同标签对。本机接续与合计进度见下表后。')
start='### 首球 Stage C\n' if '### 首球 Stage C\n' in b else '首球 Stage C 新增直接消费上游'
end='按用户要求，本分支另以'
assert b.count(start)==1 and b.count(end)==1
a=b.index(start);z=b.index(end,a)
new=b[:a]+Path('/home/agony/.qatlas-lean-lib/tmp/mub6-certified-cubic-logs-20261202/pr-compact-block.md').read_text().strip().replace('{head}',head)+'\n\n'+b[z:]
assert '121,771' in new and '16 批、494/741' in new and 'FirstHintedSlab.lean' in new
subprocess.run(['gt','api','-X','PATCH',api,'--input','-'],input=json.dumps({'body':new}),text=True,stdout=subprocess.DEVNULL,check=True)
r=get();assert r['head']['sha']==head and r['body']==new;print(head,len(old),len(new))
