"""Round trip the exact original seed 1 center payload through the historical Lean generator."""
import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys

from continue_proofs_dec03 import build,t
repo=t.parent/"mub6-fourier-sc175-20261204"
sys.path.insert(0,str(repo/"pursuits/mub6/experiments"))
from export_atlas_center_records import module

notes=repo/"pursuits/mub6/notes"
bundle=t.parent/"mub6-atlas-20261201/pursuits/mub6/notes/phase-atlas-all-center-witnesses.jsonl.gz"
manifest=json.loads(gzip.decompress((notes/"phase-atlas-all-center-witnesses-manifest.json.gz").read_bytes()))
inventory=json.loads(gzip.decompress((notes/"phase-atlas-all-center-lean-inputs.json.gz").read_bytes()))
assert sha256(bundle.read_bytes()).hexdigest()==manifest["bundle_sha256"]==inventory["bundle_sha256"]
with gzip.open(bundle,"rb") as stream:
    next(stream)
    raw=next(stream)
r=json.loads(raw)
assert r["seed"]==r["record"]["seed_index"]==1
digest=sha256(raw).hexdigest()
assert manifest["record_line_sha256"][1]==[1,digest]
assert r["record"]["source_atlas_sha256"]==manifest["original_atlas_sha256"]
lean=module(r["record"],digest).encode()
assert inventory["records"][1]==[1,len(lean),sha256(lean).hexdigest()]
p=t/"oq-mub6-70cd56c9"
path=p/"QatlibOpenQuestions/OpenQuestions/MUB6/CenterAtlasBatch/Record0001.lean"
path.parent.mkdir(parents=True,exist_ok=True)
if path.exists():
    assert path.read_bytes()==lean
else:
    path.write_bytes(lean)
(t/"seed1-original-center-line.json.gz").write_bytes(gzip.compress(raw,mtime=0))
print(digest,len(lean),r["record"]["source_orientation"],flush=True)
build("seed1-two-original-side-roots-at-published-center-on-current-lock",p,
      ["QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record0001"],6)
