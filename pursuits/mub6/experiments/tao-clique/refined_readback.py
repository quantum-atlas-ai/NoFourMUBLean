"""Read back and validate the hash chain from a finished or running serial Tao Gitea verification."""

import argparse
import hashlib
import json
import os
import re
import subprocess
import time
from pathlib import Path

from qatlib_oq.pr_ops import target_api
from refined_job import canonical, target_path

REPO = "https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question"
MARKER = "TAO_REFINEMENT_JOB_OK "


def all_jobs(api, base):
    by_id = {}
    for page in range(1, 128):
        obj = api.request(base + f"/jobs?limit=100&per_page=100&page={page}")
        batch = obj["jobs"]
        before = len(by_id)
        by_id.update((j["id"], j) for j in batch)
        if (
            len(by_id) == before
            or ("total_count" in obj and len(by_id) >= obj["total_count"])
            or not batch
        ):
            break
    return sorted(by_id.values(), key=lambda j: j["id"])


def get_receipt(job_id, marker=MARKER):
    cmd = ["qatlib-forge", "logs", "--platform", "gitea", "--repo", REPO, str(job_id)]
    records = json.loads(subprocess.check_output(cmd, text=True))["text"].splitlines()
    found = [line.split(marker, 1)[1] for line in records if marker in line]
    if not found:
        raise ValueError(f"no retained job receipt in job {job_id}")
    digest, raw = found[-1].split(" ", 1)
    obj = json.loads(raw)
    if hashlib.sha256(canonical(obj)).hexdigest() != digest:
        raise ValueError(f"invalid canonical receipt digest in {job_id}")
    return digest, obj


def validate(idx, job, lock, schedule, prior):
    expected = schedule["jobs"][idx]
    if (
        job["job"] != idx
        or job["verification"] != hashlib.sha256(canonical(lock)).hexdigest()
    ):
        raise ValueError("receipt belongs to another program or source range")
    if (
        job["scientific_head"] != lock["scientific_head"]
        or job["previous_sha256"] != prior
        or any(job[k] != expected[k] for k in ("level", "start", "stop"))
    ):
        raise ValueError("invalid scientific head, range, or preceding receipt")
    names = lock.get("warmup", {}).get(str(idx), []) + expected["modules"]
    if [v["module"] for v in job["outputs"]] != names:
        raise ValueError("missing or reordered module receipts")
    for v in job["outputs"]:
        path = str(target_path(v["module"]))
        sha = lock["generated"].get(path, lock["science_files"].get(path))
        if (
            not sha
            or sha != v["source_sha256"]
            or not re.fullmatch("[0-9a-f]{64}", v["olean_sha256"])
            or v["object_bytes"] <= 0
        ):
            raise ValueError(f"incomplete Lean object receipt for {v['module']}")


def state(run_id, lock, schedule, dest):
    api, _ = target_api(None, REPO)
    base = api.endpoint + f"/actions/runs/{run_id}"
    run = api.request(base)
    jobs = all_jobs(api, base)
    matches = {}
    for j in jobs:
        name = j.get("name", "")
        m = re.search(r"batch(\d{3})$", name)
        if m:
            matches[int(m[1])] = j
    previous = None
    stored_jobs = set()
    digests = []
    for i in range(len(schedule["jobs"])):
        f = dest / f"job{i:03}.json"
        if not f.is_file():
            break
        stored = json.loads(f.read_bytes())
        digest = stored["digest"]
        obj = stored["receipt"]
        if hashlib.sha256(canonical(obj)).hexdigest() != digest:
            raise ValueError("changed local receipt")
        validate(i, obj, lock, schedule, previous)
        stored_jobs.add((stored["run_id"], stored["gitea_job_id"]))
        digests.append(digest)
        previous = digest
    # The Gitea job is a worker slot; the authenticated receipt names its original
    # mathematical batch. This supports both historical and offset-slot restarts.
    for slot, j in sorted(matches.items()):
        if j.get("conclusion") != "success" or (run_id, j["id"]) in stored_jobs:
            continue
        marker = lock.get("receipt_tag", "TAO_REFINEMENT") + "_JOB_OK "
        digest, obj = get_receipt(j["id"], marker)
        i = obj["job"]
        if not isinstance(i, int) or not 0 <= i < len(schedule["jobs"]):
            raise ValueError("receipt batch lies outside the frozen plan")
        if i < len(digests):
            if digests[i] != digest:
                raise ValueError("conflicting receipts for one original source range")
            continue
        if i != len(digests):
            raise ValueError(
                f"load the verified earlier run receipts for original batches before {i}"
            )
        validate(i, obj, lock, schedule, previous)
        f = dest / f"job{i:03}.json"
        stored = {
            "run_id": run_id,
            "gitea_job_id": j["id"],
            "worker_slot": slot,
            "digest": digest,
            "receipt": obj,
        }
        tmp = f.with_suffix(f".{os.getpid()}.tmp")
        try:
            tmp.write_text(json.dumps(stored, indent=2) + "\n")
            tmp.replace(f)
        finally:
            tmp.unlink(missing_ok=True)
        digests.append(digest)
        previous = digest
        domain = schedule.get("unit", f"M={obj['level']} source candidates")
        print(
            f"verified job {i} {domain} [{obj['start']},{obj['stop']}) with {len(obj['outputs'])} actual named artifacts",
            flush=True,
        )
    return (
        run["status"],
        run.get("conclusion"),
        len(digests),
        [
            (len(digests), j["id"])
            for j in matches.values()
            if j.get("status") == "in_progress"
        ],
    )


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("run", type=int)
    cli.add_argument("lock", type=Path)
    cli.add_argument("schedule", type=Path)
    cli.add_argument("dest", type=Path)
    cli.add_argument("--wait", action="store_true")
    a = cli.parse_args()
    a.dest.mkdir(parents=True, exist_ok=True)
    lock = json.loads(a.lock.read_text())
    raw = a.schedule.read_bytes()
    if hashlib.sha256(raw).hexdigest() != lock["schedule_sha256"]:
        raise ValueError("different scientific schedule")
    schedule = json.loads(raw)
    last = None
    while True:
        result = state(a.run, lock, schedule, a.dest)
        if last != result:
            print(*result, flush=True)
            last = result
        if result[0] == "completed":
            if result[1] != "success" or result[2] != len(schedule["jobs"]):
                raise SystemExit("incomplete full-domain readback")
            break
        if not a.wait:
            break
        time.sleep(45)
