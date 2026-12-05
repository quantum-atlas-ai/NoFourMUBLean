"""Verify finished C2 sphere jobs against the fixed source archive and keep their compact receipts locally."""
import gzip
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import time

root=Path(sys.argv[1])
out=Path(sys.argv[2]);out.mkdir(exist_ok=True)
base="repos/qatlas-lean-org/qatlas-open-question/actions/"
run_id=18867
sha="44efd655b69eaa46b728ceba5eac488ddf483f9d"
sys.path.insert(0,str(root/"pursuits/mub6/experiments"))
from record_polar_kernel_job import bound_job

def get(path):
    return subprocess.check_output(["gt","api",base+path],timeout=90)

def known():
    result={}
    for d in (root/"pursuits/mub6/notes/phase-atlas-polar-kernel",out):
        for p in d.glob("*.json.gz"):
            record=json.loads(gzip.decompress(p.read_bytes()))
            if record.get("source_range"):
                result[record["batch"]]=record
    return result

def inspect():
    run=json.loads(get(f"runs/{run_id}"))
    assert run["head_sha"]==sha and run["run_attempt"]>=2
    complete=known()
    all_jobs=[]
    for page in range(1,5):
        response=json.loads(get(f"runs/{run_id}/jobs?limit=50&page={page}"))
        all_jobs+=response["jobs"]
        if len(all_jobs)>=response.get("total_count",0):break
    for j in all_jobs:
        key=re.fullmatch(r"polar_records \((\d+)\)",j["name"])
        if not key or j.get("conclusion")!="success" or int(key[1]) in complete:continue
        num=j['id']
        job=json.loads(get(f'jobs/{num}'))
        assert job["head_sha"]==sha and job["run_id"]==run_id
        log=get(f'jobs/{num}/logs').decode()
        data=bound_job(job,{'status':200,'text':log},run_id)
        assert int(key[1])==data['batch']
        raw=(json.dumps(data,sort_keys=True,separators=(",",":"))+"\n").encode()
        destination=out/f'{run_id}-{num}.json.gz'
        with destination.with_suffix('.partial').open('wb') as f,gzip.GzipFile(filename='',fileobj=f,mode='wb',mtime=0) as stream:stream.write(raw)
        destination.with_suffix('.partial').replace(destination)
        print('Verified',num,data['batch'],data['source_range'],hashlib.sha256(raw).hexdigest(),flush=True)
    if run["status"]=="completed":
        print(run['status'],run.get('conclusion'),[(x['id'],x['name']) for x in all_jobs if x.get('conclusion')=='failure'],flush=True)
        return True
    return False

while True:
    try:
        if inspect():break
    except subprocess.SubprocessError as e:
        print("Temporary read failure",type(e).__name__,flush=True)
    time.sleep(60)
