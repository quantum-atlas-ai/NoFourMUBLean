"""Resume one stopped Gitea verification workflow at its first unaudited batch."""

import argparse
import hashlib
import json
import re
import subprocess
from pathlib import Path

from qatlib_env.cloud import CloudLoop, CloudRequest
from qatlib_oq.pr_ops import target_api
from refined_readback import REPO, state


def submit_resume(
    previous, branch, head, lockfile, schedule_file, receipts, statefile, *, submit
):
    if not re.fullmatch(r"verify/mub6-[a-z0-9-]+", branch) or not re.fullmatch(
        r"[0-9a-f]{40}", head
    ):
        raise ValueError("a frozen verification branch and full Git SHA are required")
    ref = subprocess.check_output(
        ["git", "ls-remote", "origin", "refs/heads/" + branch], text=True
    ).split()
    if len(ref) != 2 or ref[0] != head:
        raise ValueError("verification branch differs from requested SHA")
    raw = schedule_file.read_bytes()
    lock = json.loads(lockfile.read_bytes())
    if hashlib.sha256(raw).hexdigest() != lock["schedule_sha256"]:
        raise ValueError("different frozen schedule")
    plan = json.loads(raw)
    receipts.mkdir(parents=True, exist_ok=True)
    status, conclusion, count, _ = state(previous, lock, plan, receipts)
    if (
        status != "completed"
        or conclusion not in ("failure", "skipped")
        or count >= len(plan["jobs"])
    ):
        raise ValueError("only a stopped unfinished failed verification can resume")
    api, _ = target_api(None, REPO)
    old = api.request(api.endpoint + f"/actions/runs/{previous}")
    if old["head_branch"] != branch:
        raise ValueError("previous run belongs to another branch")
    runs = api.workflow_runs("build.yml", branch=branch)["workflow_runs"]
    if any(
        r.get("head_branch") == branch and r["status"] not in ("completed", "cancelled")
        for r in runs
    ):
        raise ValueError("this verification branch already has a pending run")
    request = CloudRequest(
        "gitea", REPO, "build.yml", branch, {"resume_from": str(count)}
    )
    print(
        "verified prefix",
        count,
        "of",
        len(plan["jobs"]),
        "next",
        plan["jobs"][count]["start"],
        "source unit",
        plan.get("unit", "Tao"),
        flush=True,
    )
    if not submit:
        return
    if statefile.exists():
        raise ValueError("choose a new file for the resumed Gitea dispatch")
    result = CloudLoop(api, statefile).submit(request)
    live = api.request(api.endpoint + f"/actions/runs/{result['run_id']}")
    if live["head_sha"] != head:
        raise ValueError("dispatched verification SHA mismatch")
    print("resumed", result["run_id"], head, request.inputs, live["status"], flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("previous", type=int)
    p.add_argument("branch")
    p.add_argument("head")
    p.add_argument("lockfile", type=Path)
    p.add_argument("schedule", type=Path)
    p.add_argument("receipts", type=Path)
    p.add_argument("statefile", type=Path)
    p.add_argument("--submit", action="store_true")
    a = p.parse_args()
    submit_resume(
        a.previous,
        a.branch,
        a.head,
        a.lockfile,
        a.schedule,
        a.receipts,
        a.statefile,
        submit=a.submit,
    )
