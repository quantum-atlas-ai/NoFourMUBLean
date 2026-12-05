import json,re,subprocess,sys
from pathlib import Path
api='repos/qatlas-lean-org/qatlas-open-question/pulls/1946'
get=lambda:json.loads(subprocess.check_output(['gt','api',api]))
pr=get();head=subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip()
assert pr['head']['sha']==head
old=re.search(r'"head": "([a-f0-9]{40})"',pr['body']).group(1)
body=pr['body'].replace(old,head)
body=body.replace("第 8 至 14 批","第 8 至 15 批").replace("15 批、480/741 行、114,960","16 批、494/741 行、121,771").replace("197 个源码输入","212 个源码输入")
key='按用户要求，本分支另以';assert body.count(key)==1
extra=Path(sys.argv[1]).read_text().strip().replace('{head}',head)
if extra not in body:body=body.replace(key,extra+'\n\n'+key)
if body!=pr['body']:
 subprocess.run(['gt','api','-X','PATCH',api,'--input','-'],input=json.dumps({'body':body}),text=True,stdout=subprocess.DEVNULL,check=True)
r=get();assert r['head']['sha']==head and r['body']==body;print(head)
