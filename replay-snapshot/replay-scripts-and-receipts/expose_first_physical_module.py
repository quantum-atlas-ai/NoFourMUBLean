from pathlib import Path
import fcntl,hashlib,json,re,subprocess
from continue_proofs_dec03 import w,r,t
old=Path('pursuits/mub6/formalization/Seed0SourceLabelObstruction.lean')
new=Path('QatlibOpenQuestions/OpenQuestions/MUB6/Seed0SourceLabelObstruction.lean')
readme=Path('pursuits/mub6/formalization/README.md')
receipt=Path('pursuits/mub6/notes/seed0-physical-graph.json')
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
with (t/'local-delivery.lock').open('a') as guard:
    fcntl.flock(guard,fcntl.LOCK_EX)
    rec=json.loads((w/receipt).read_bytes())
    assert rec['source_sha256']==sha(w/old)==sha(r/new) and not (w/new).exists()
    pending=[new];verified={}
    while pending:
        f=pending.pop()
        if f in verified:continue
        local=w/(old if f==new else f)
        assert sha(local)==sha(r/f),f
        verified[f.as_posix()]=sha(local)
        pending.extend(Path(*m.split('.')).with_suffix('.lean') for m in
                       re.findall(r'^(?:public )?import (QatlibOpenQuestions\.[\w.]+)',local.read_text(),re.M))
    assert len(verified)==524
    digest=hashlib.sha256(json.dumps(verified,sort_keys=True,separators=(',',':')).encode()).hexdigest()
    rec.update(source=new.as_posix(), local_source_closure={'modules':len(verified),'sha256_sorted_path_digest_json':digest})
    subprocess.run(['git','mv',str(old),str(new)],cwd=w,check=True)
    (w/receipt).write_text(json.dumps(rec,indent=2,ensure_ascii=False)+'\n')
    doc=(w/readme).read_text()
    a=doc.index('[TaoSourceObstruction.lean]');b=doc.index('[Tao 56 批]',a)
    doc=doc[:a]+'''[首球标签定理](../../../QatlibOpenQuestions/OpenQuestions/MUB6/Seed0SourceLabelObstruction.lean)已在本地导入 `Seed0PairRows.AllRows` 和原着色，通过 Lean 4.35 及三公理审计。它排除两组向量均落在 741 个原标签球中、各自正交且彼此互无偏的情形。可按模块名 `QatlibOpenQuestions.OpenQuestions.MUB6.Seed0SourceLabelObstruction` 构建。源码、编译对象以及全部项目内导入的摘要见[首球物理图回执](../notes/seed0-physical-graph.json)。

[TaoSourceObstruction.lean](TaoSourceObstruction.lean) 依赖后三层的 `TaoRefinedSuite.Terminal`。其有限分片仍在续验。'''+doc[b:]
    (w/readme).write_text(doc)
    subprocess.run(['git','add','--',str(receipt),str(readme)],cwd=w,check=True)
    paths=list(map(str,[old,new,receipt,readme]))
    for args in (['diff','--cached','--check','--',*paths],
                 ['commit','--only','-qm','mub6: expose the verified first-seed physical obstruction at its native import path','--',*paths]):
        subprocess.run(['git',*args],cwd=w,check=True)
    print('Native module available with',len(verified),'matching source files and closure SHA-256',digest)
