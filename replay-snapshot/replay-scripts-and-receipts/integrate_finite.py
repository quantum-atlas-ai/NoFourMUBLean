"""Integrate newly verified rows after an independent hash and prefix check."""
import hashlib
import io
import tarfile
import json
import math
from pathlib import Path
import re
import shutil
import subprocess
import sys

repo, qa, store = map(Path, sys.argv[1:])
prefix = Path("pursuits/mub6/notes")
g = prefix / "seed0-pair-rows-local-continuation.json"
t = prefix / "tao-original-refinements/named-local-continuation.json"
def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
def load(root, p):
    return json.loads((root/p).read_bytes())
def git(*args):
    return subprocess.check_output(["git", *map(str, args)], cwd=repo, text=True)
assert git("branch","--show-current").strip()=="pursue/mub6-certified-atlas"
assert not git("diff","--cached","--name-only").strip()
changed = []
pending = {}
for p in [g,t]:
    old, new = load(repo,p),load(store,p)
    a,b=old["batches"],new["batches"]
    assert a==b[:len(a)]
    assert {k:v for k,v in old.items() if k not in ("inputs","batches")} == {k:v for k,v in new.items() if k not in ("inputs","batches")}
    assert all(new.get("inputs",{}).get(k)==v for k,v in old.get("inputs",{}).items())
    for record in b[len(a):]:
        assert record["batch"]==b[b.index(record)-1]["batch"]+1
        if p==g:
            for f, key in record["project_sources"].items():
                assert digest(qa/f)==key
                if (repo/f).exists(): assert digest(repo/f)==key
        for row in record["outputs"]:
            base = Path(*row["module"].split("."))
            src, obj = base.with_suffix(".lean"),base.with_suffix(".olean")
            binary = qa/".lake/build/lib/lean"/obj
            assert digest(qa/src)==row["source_sha256"]
            assert binary.stat().st_size==row.get("object_bytes",row.get("olean_bytes"))
            assert digest(binary)==row["olean_sha256"]
            if p==g:
                assert digest(store/src)==row["source_sha256"]
                if not (repo/src).exists(): pending[src]=(store/src).read_bytes()
    if len(a)!=len(b):
        pending[p]=(store/p).read_bytes()
        changed.append(p)
if not changed:
    print("no new verified batch")
    sys.exit(0)
gs,ts=load(store,g)["batches"][-1],load(store,t)["batches"][-1]
rows=(1+math.isqrt(1+8*gs["stop"]))//2
assert rows*(rows-1)//2==gs["stop"]
h=Path("pursuits/mub6/HANDOVER.md")
s=(repo/h).read_text().replace("其声明仍有六项输入：2,775 个种子证书", "调用时仍需提供 2,775 个种子证书")
a=s.index("首球物理删边已通过第"); z=s.index("各具名目标的冻结源码",a)
if ts["level"]==24:
    receipt=load(store,t)
    ref=receipt["source_commit"]
    lock=json.loads(git("show",ref+":.gitea/scripts/refined-inputs.json"))
    bundle=subprocess.check_output(["git","show",ref+":.gitea/scripts/"+lock["bundle"]],cwd=repo)
    assert hashlib.sha256(bundle).hexdigest()==lock["bundle_sha256"]==receipt["source_archive_sha256"]
    archive=tarfile.open(fileobj=io.BytesIO(bundle),mode="r:gz")
    adapters=[]
    for row in load(store,t)["batches"]:
        for target in row["outputs"]:
            name=target["module"].split(".")[-1]
            m=re.fullmatch(r"Adapter24From(\d+)",name)
            if m:
                start=int(m[1])
                # Inspect the exact adapter conclusion to obtain its right endpoint.
                source=qa/Path(*target["module"].split(".")).with_suffix(".lean")
                key=source.relative_to(qa).as_posix()
                raw=archive.extractfile(key).read()
                assert hashlib.sha256(raw).hexdigest()==lock["generated"][key]==target["source_sha256"]
                text=raw.decode()
                match=re.search(r"^theorem supply \(j : Nat\) \(hlo : (\d+) ≤ j\) \(hhi : j < (\d+)\)",text,re.M)
                assert match and int(match[1])==start,source
                adapters.append((start,int(match[2])))
    for first, second in zip(adapters,adapters[1:]):
        assert first[1]==second[0]
    stop=max(z for _,z in adapters)
    status=f"Tao 的 24 等分层已通过第 {ts['batch']} 号批次，候选连续覆盖 `[0,{ts['stop']})`，物理模板覆盖 `[0,{stop})`。"
else:
    status=f"Tao 已通过原序第 {ts['batch']} 号批次，最新的 {ts['level']} 等分层候选分片为 `[{ts['start']},{ts['stop']})`。"
final_batch=prefix/"seed0-final-pair-batch.json"
if gs["batch"]==33 and (repo/final_batch).is_file():
    certified=load(repo,final_batch)
    assert certified["first_pair"]==gs["stop"] and certified["past_last_pair"]==274170
    assert certified["verified_numbered_batches"]==35 and "Batch034" in certified["outputs"]
    rows=741
    physical="首球物理删边已通过第 34 号批次，35 批逐段覆盖 741 行、274,170 个无序标签对。本机正在汇总各批，统一定理为 `all_actual_pairs`。"
elif gs["batch"]==34:
    assert rows==741 and any(o["module"].endswith(".AllRows") for o in gs["outputs"])
    physical="首球物理删边已通过第 34 号批次，覆盖 741 行、274,170 个无序标签对。Lean 已在本机核准统一定理 `all_actual_pairs`。"
else:
    physical=f"首球物理删边已通过第 {gs['batch']} 号批次，连续覆盖 {rows}/741 行和 {gs['stop']:,} 个无序标签对。下一批从第 {rows} 行开始。"
pending[h]=(s[:a]+physical+status+s[z:]).encode()
for p in pending:
    if (repo/p).exists():
        assert not git("diff","--name-only","--",p).strip(),p
for p,raw in pending.items():
    (repo/p).write_bytes(raw)
git("add","--",*pending)
git("diff","--cached","--check")
print(git("commit","--only","-m",f"mub6: verify seed-zero rows through {rows} and Tao batch {ts['batch']}","--",*pending))
