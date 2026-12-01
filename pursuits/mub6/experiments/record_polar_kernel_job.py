"""Retain exact theorem and whitelist output for a completed original polar-atlas batch."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import re

ROOT=Path(__file__).resolve().parents[3]
INPUT=ROOT/"pursuits/mub6/notes/phase-atlas-polar-lean-inputs.json.gz"
AXIOMS={"propext","Classical.choice","Quot.sound"}


def bound_job(job,log,run):
    head=job["head_sha"]
    if job["run_id"]!=run or job["status"]!="completed" or job["conclusion"]!="success":
        raise ValueError("completed successful job identity required")
    text=log["text"]
    if log["status"]!=200 or not re.search(r"Job succeeded",text):
        raise ValueError("a complete successful remote log is required")
    m=re.search(r"MUB6_CALIBRATION_OR_BATCH (\d+) start=(\d+) stop=(\d+) head=([0-9a-f]+)",text)
    if not m or m[4]!=head:
        raise ValueError("batch interval/commit missing")
    batch,start,stop=map(int,m.group(1,2,3))
    # This receipt covers completed seed cohorts. The large single Fourier input has its own endpoint.
    expected=[f"Seed{i:04d}" for i in range(start,stop)]
    rows=text.splitlines()
    inventory=json.loads(gzip.decompress(INPUT.read_bytes()))
    evidence={}
    for pos,s in enumerate(rows):
        found=re.search(r"'QatlibOpenQuestions\.MUB6\.SeedAtlas\.Polar\.Generated\.(Seed\d{4})\.sphereCovered' depends on axioms: \[",s)
        if not found: continue
        key=found[1]
        actual=[s]
        while not actual[-1].rstrip().endswith("]"):
            actual.append(rows[pos+len(actual)])
            if len(actual)>5:raise ValueError(f"malformed axiom output for {key}")
        body=" ".join(re.sub(r"^\S+Z\s*","",x) for x in actual).split("depends on axioms: [")[1].rsplit("]",1)[0]
        if set(re.findall(r"[A-Za-z.]+",body))!=AXIOMS:
            raise ValueError(f"unexpected axiom report for {key}")
        marker=next((j for j in rows if re.search(r"MUB6_KERNEL_TARGET_PASSED \S+\."+key+r"\.Result$",j)),None)
        if not marker:raise ValueError(f"missing kernel pass marker for {key}")
        evidence[key]={"input":inventory["records"][key],"theorem_output":actual,"target_output":marker}
    if sorted(evidence)!=expected:
        raise ValueError("the source interval and accepted target list differ")
    return {"run_id":run,"job_id":job["id"],"job_url":job["html_url"],"completed_at":job["completed_at"],
            "runner":job["runner_name"],"verified_head":head,"batch":batch,"source_range":[start,stop],
            "original_atlas_sha256":inventory["atlas_sha256"],"input_inventory_sha256":hashlib.sha256(INPUT.read_bytes()).hexdigest(),
            "complete_downloaded_log_sha256":hashlib.sha256(text.encode()).hexdigest(),"records":evidence}


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("job",type=Path);p.add_argument("log",type=Path);p.add_argument("output",type=Path)
    p.add_argument("--run",type=int,required=True)
    a=p.parse_args()
    record=bound_job(json.loads(a.job.read_text()),json.loads(a.log.read_text()),a.run)
    raw=(json.dumps(record,sort_keys=True,separators=(",",":"))+"\n").encode()
    with a.output.open("wb") as stream,gzip.GzipFile(filename="",fileobj=stream,mode="wb",mtime=0) as out:
        out.write(raw)
    print(record["source_range"],len(record["records"]),record["verified_head"])
