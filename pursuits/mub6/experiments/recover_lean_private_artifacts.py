"""Restore missing private Lean module parts from exact local checkpoints.

This is an import-closure repair, not a proof checker. Never pair private
data with a different public or server object. The input setup and checkpoint
archives are read-only; only the designated output tree is written.
"""
import argparse
import hashlib
import json
from pathlib import Path
import zipfile


def sha(data):
    return hashlib.sha256(data).hexdigest()


def recover(setup_path,checkpoint_dir,out):
    setup=json.loads(setup_path.read_text())
    missing={k: v for k,v in setup["importArts"].items()
             if len(v)==2 and len(v[0])==2}
    expected={k:(sha(Path(v[0][0]).read_bytes()),sha(Path(v[0][1]).read_bytes()))
              for k,v in missing.items()}
    rels={k:"lib/lean/"+"/".join(k.split("."))+".olean" for k in missing}
    out.mkdir(parents=True,exist_ok=True)
    found={}
    for archive in sorted(checkpoint_dir.glob("*.zip"),key=lambda x:x.stat().st_mtime,reverse=True):
        try:
            with zipfile.ZipFile(archive) as z:
                names=set(z.namelist())
                for module,rel in rels.items():
                    if module in found or not {rel,rel+".server",rel+".private"}<=names:
                        continue
                    if (sha(z.read(rel)),sha(z.read(rel+".server")))!=expected[module]:
                        continue
                    # IR parts, when present, must agree as well. These are
                    # never substituted with newly rebuilt, merely similar objects.
                    base=rel.removesuffix(".olean")
                    ir={}
                    for path,ext in zip(missing[module][1],[".ir.sig",".ir"]):
                        if base+ext in names:
                            actual=sha(z.read(base+ext))
                            if actual!=sha(Path(path).read_bytes()):
                                break
                            ir[ext+"_sha256"]=actual
                    else:
                        private=z.read(rel+".private")
                        dest=out/(module.replace(".","_")+".olean.private")
                        dest.write_bytes(private)
                        found[module]={"checkpoint":str(archive),"public_sha256":expected[module][0],
                                       "server_sha256":expected[module][1],"private_sha256":sha(private),
                                       "private_path":str(dest),"verified_ir":ir}
                        missing[module][0].append(str(dest.resolve()))
                        print("Recovered",module,flush=True)
        except (zipfile.BadZipFile,OSError,KeyError):
            continue
        if len(found)==len(missing):
            break
    unresolved=[k for k in missing if k not in found]
    receipt={"scope":"Exact matched private data recovery; Lean joint consumer still requires verification",
             "input_setup_sha256":sha(setup_path.read_bytes()),"found":found,"missing":unresolved}
    (out/"receipt.json").write_text(json.dumps(receipt,indent=2)+"\n")
    if unresolved:
        raise ValueError(f"could not recover exact private parts for {unresolved}")
    result=out/"full-private.setup.json"
    result.write_text(json.dumps(setup))
    return result


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("setup",type=Path)
    p.add_argument("checkpoints",type=Path)
    p.add_argument("output",type=Path)
    a=p.parse_args()
    print(recover(a.setup,a.checkpoints,a.output))
