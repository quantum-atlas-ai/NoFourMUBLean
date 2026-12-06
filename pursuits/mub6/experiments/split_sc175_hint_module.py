"""Partition a large historical HintParts module without changing declarations.

Use only in a private replay tree. The original source is retained next to the
wrapper, and --verify checks all partitioned source bytes against it. The
split is not a proof receipt until the named kernel consumer has passed.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re


def sha(value):
    return hashlib.sha256(value.encode()).hexdigest()


def partition(raw, module, blocks):
    if blocks < 1:
        raise ValueError("positive block count required")
    h=raw.index("private noncomputable def d")
    k=raw.index("\ntheorem lit",h)
    header=raw[:h];tail=raw[k:]
    imports=re.findall(r"^import (\S+)$",header,re.M)
    if len(imports)!=1:
        raise ValueError("unexpected historical import chain")
    ns=re.search(r"^namespace (\S+)",header,re.M)[1]
    closing=f"end {ns}\n"
    if not tail.endswith(closing):
        raise ValueError("unexpected namespace ending")
    chunks=[x for x in re.split(r"(?=^private noncomputable def d\d+ : List Nat)",raw[h:k],flags=re.M) if x.strip()]
    if not all(re.search(r"^theorem ok\d+",x,re.M) and len(re.findall(r"^theorem ok\d+",x,re.M))==1 for x in chunks):
        raise ValueError("unexpected digit proof blocks")
    sources={};last=imports[0]
    for i in range(0,len(chunks),blocks):
        name=module+f"Chunk{i:03}"
        sources[name]=header.replace("import "+imports[0],"import "+last,1)+"".join(chunks[i:i+blocks])+"\n"+closing
        last=name
    sources[module]=header.replace("import "+imports[0],"import "+last,1)+tail
    return sources,len(chunks)


def split(project,module,blocks,verify=False):
    path=project/Path(*module.split(".")).with_suffix(".lean")
    original=path.with_suffix(".original.lean.txt")
    raw=original.read_text() if verify else path.read_text()
    sources,count=partition(raw,module,blocks)
    receipt={"original_module":module,"original_source_sha256":sha(raw),"proof_only_partition":True,
             "blocks":count,"new_sources":{n:sha(v) for n,v in sources.items()},
             "public_declarations_preserved":True,"scope":"source partition only, no kernel claim until rebuilt"}
    rec=project/(module+".split.json")
    if verify:
        if json.loads(rec.read_text())!=receipt:
            raise ValueError("partition receipt mismatch")
        for name,text in sources.items():
            if (project/Path(*name.split(".")).with_suffix(".lean")).read_text()!=text:
                raise ValueError("partition source mismatch: "+name)
    else:
        if original.exists() and original.read_text()!=raw:
            raise ValueError("original source backup already exists with different bytes")
        if not original.exists():
            original.write_text(raw)
        for name,text in sources.items():
            f=project/Path(*name.split(".")).with_suffix(".lean")
            if name!=module and f.exists() and f.read_text()!=text:
                raise ValueError("chunk source already differs: "+name)
            f.write_text(text)
        rec.write_text(json.dumps(receipt,indent=2)+"\n")
    return receipt


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("project",type=Path)
    p.add_argument("module")
    p.add_argument("--blocks",type=int,default=8)
    p.add_argument("--verify",action="store_true")
    a=p.parse_args()
    r=split(a.project,a.module,a.blocks,a.verify)
    print(r["blocks"],"digit blocks,",len(r["new_sources"])-1,"chunk modules; source partition verified")
