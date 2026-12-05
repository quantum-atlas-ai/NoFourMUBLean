from continue_proofs_dec03 import t,w,r
from pathlib import Path
import json,hashlib,re,tarfile,io,subprocess,fcntl
inputs=json.loads((t/'tao-local031-inputs.json').read_bytes())
ref=inputs['source_commit'];g=lambda path:subprocess.check_output(['git','show',ref+':'+path],cwd=r)
sig=json.loads(g('.gitea/scripts/refined-inputs.json'))
archive=g('.gitea/scripts/'+sig['bundle']);hashbytes=lambda b:hashlib.sha256(b).hexdigest()
assert hashbytes(archive)==sig['bundle_sha256']==inputs['source_archive_sha256']
base=Path('pursuits/mub6');ledger=base/'notes/tao-original-refinements';rec=ledger/'m24-final-two-original-ranges.json';hand=base/'HANDOVER.md';a=[]
with tarfile.open(fileobj=io.BytesIO(archive),mode='r:gz') as arch:
 for lo,hi in [(761856,774144),(774144,775680)]:
  name='QatlibOpenQuestions.OpenQuestions.MUB6.TaoRefinedSuite.Range24From'+str(lo)
  assert name in inputs['job']['modules']
  f=Path(*name.split('.')).with_suffix('.lean');s=r/f;ob=r/'.lake/build/lib/lean'/f.with_suffix('.olean')
  assert s.read_bytes()==arch.extractfile(f.as_posix()).read();expected_hash=inputs['inputs'][f.as_posix()]
  assert hashbytes(s.read_bytes())==expected_hash==sig['generated'][f.as_posix()]
  text=s.read_text();ns=f'M24Range{lo}to{hi}';decl='QatlibOpenQuestions.MUB6.TaoRefined.'+ns+'.all_originals'
  assert 'namespace '+ns in text and f'(hlo : {lo} ≤ n) (hhi : n < {hi}) : Classified level24 n' in text
  assert 'Lean.collectAxioms '+chr(96)*2+'all_originals' in text and 'throwError "unexpected axiom' in text
  tr=json.loads(ob.with_suffix('.trace').read_bytes());assert not tr['synthetic'] and any(k==str(s.resolve()) for k,v in tr['inputs'])
  assert any(('Built '+name+' (') in line for line in (t/'tao-independent-031.log').read_text().splitlines())
  a.append({'range':[lo,hi],'decl':decl,'source_sha256':expected_hash,'olean_sha256':hashbytes(ob.read_bytes()),'cache_object':tr['outputs']['o'][0]})
d={'source_commit':ref,'source_archive_sha256':inputs['source_archive_sha256'],'level':24,'canonical_batch':31,'remaining_batch_targets':inputs['job']['modules'][2:],'axiom_whitelist_enforced_in_each_source':['propext','Classical.choice','Quot.sound'],'ranges':a}
with (t/'local-delivery.lock').open('a') as lk:
 fcntl.flock(lk,fcntl.LOCK_EX)
 assert not (w/rec).exists()
 prior=json.loads((w/ledger/'named-local-continuation.json').read_bytes())
 assert any(i['stop']==761856 for i in prior['batches'])
 (w/rec).write_text(json.dumps(d,indent=2)+'\n')
 old=(w/hand).read_text();mark='## 上一轮交接时的结果'
 msg='Tao 的 M24 最后两个原序候选段 [761856,774144) 和 [774144,775680) 均已在本地内核通过。它们与第 30 批的终点相接。第 31 批还包含末段物理模板和整层 \x60All24.physical\x60，整批按各目标的回执验收。[末段两个内核对象](notes/tao-original-refinements/m24-final-two-original-ranges.json)\n\n'
 assert old.count(mark)==1;(w/hand).write_text(old.replace(mark,msg+mark));ps=list(map(str,[rec,hand]))
 for c in (['add','--',*ps],['diff','--cached','--check','--',*ps],['commit','--only','-qm','mub6: verify the final two original Tao M24 candidate ranges through 775680','--',*ps]):subprocess.run(['git',*c],cwd=w,check=True)
