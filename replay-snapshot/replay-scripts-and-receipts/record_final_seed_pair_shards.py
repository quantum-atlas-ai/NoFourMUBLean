"""Bind the last eleven row proofs and their original batch, separately from the cross-batch assembly."""
import fcntl,hashlib,json,re,subprocess,sys
from pathlib import Path
w,r,t=map(Path,sys.argv[1:4]);folder=Path('pursuits/mub6/notes')
a=json.loads((w/folder/'seed0-pair-rows-named-prefix-18891.json').read_bytes());b=json.loads((w/folder/'seed0-pair-rows-local-continuation.json').read_bytes())
new=json.loads((t/'local-graph034-binding.json').read_bytes());assert new['batch']==34 and new['start']==266085 and new['stop']==274170
old=[x['receipt'] for x in a['verified_original_batches']]+[x for x in b['batches'] if x['batch']<34]
assert len(old)==34 and all(x['stop']==y['start'] for x,y in zip(old,[*old[1:],new])) and old[0]['start']==0
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest();out={}
log=(t/'tao023-graph034.log').read_text()
for mod in new['modules']:
 if mod.endswith('.AllRows'):continue
 name=mod.split('.')[-1];rel=Path(*mod.split('.')).with_suffix('.lean');f=r/rel;obj=r/'.lake/build/lib/lean'/rel.with_suffix('.olean')
 assert new['project_sources'][rel.as_posix()]==sha(f)
 tr=json.loads(obj.with_suffix('.trace').read_bytes());assert not tr['synthetic'] and re.search(r'Built '+re.escape(mod)+r' \(',log)
 scope='QatlibOpenQuestions.MUB6.Seed0Support.'
 if name=='Batch034':
  decl=scope+'physicalBatch034';assert 'theorem physicalBatch034 : RowRange 730 11' in f.read_text() and 'Lean.collectAxioms n' in f.read_text() and '``physicalBatch034' in f.read_text()
 else:
  decl=scope+'r'+name[1:];msg=' '.join(entry['message'] for entry in tr['log']);ax=re.search("'"+re.escape(decl)+r"' depends on axioms: \[([^\]]+)\]",msg)
  assert ax and set(s.strip() for s in ax[1].split(','))<={'propext','Classical.choice','Quot.sound'}
 out[name]={'module':mod,'theorem':decl,'source_sha256':sha(f),'olean_sha256':sha(obj),'lake_object':tr['outputs']['o'][0]}
assert len(out)==12 and 'Batch034' in out
rec={'scientific_head':new['scientific_head'],'source_commit':new['source_commit'],'source_archive_sha256':new['source_archive_sha256'],'source_table':'741 labels, the original unordered non-diagonal pairs in triangular row order','first_row':730,'past_last_row':741,'first_pair':266085,'past_last_pair':274170,'verified_numbered_batches':35,'all_rows_assembly':'separate target Seed0PairRows.AllRows','outputs':out}
dest=folder/'seed0-final-pair-batch.json';h=Path('pursuits/mub6/HANDOVER.md')
with (t/'local-delivery.lock').open('a') as lock:
 fcntl.flock(lock,fcntl.LOCK_EX);(w/dest).write_text(json.dumps(rec,ensure_ascii=False,indent=2)+'\n');s=(w/h).read_text();i=s.index('## 上一轮交接时的结果')
 (w/h).write_text(s[:i]+'首球最后一批的 11 个物理行定理和 `physicalBatch034 : RowRange 730 11` 均已编译通过。与第 0 至 33 批回执联查，35 个具名批次已覆盖全部 741 行、274,170 个无序标签对。本机正重新装配缺少历史对象的 `AllRows`，它还独立检查所有行的统一结论。[最后 11 行与原批次的源及对象摘要](notes/seed0-final-pair-batch.json)\n\n'+s[i:])
 paths=[str(dest),str(h)];subprocess.run(['git','add','--',*paths],cwd=w,check=True);subprocess.run(['git','diff','--cached','--check','--',*paths],cwd=w,check=True);subprocess.run(['git','commit','--only','-qm','mub6: certify the last eleven first-seed edge rows and the complete numbered batch partition','--',*paths],cwd=w,check=True)
print('Final numbered batch, 11 checked rows, 35 ordered contiguous batches and 274170 pairs',flush=True)
