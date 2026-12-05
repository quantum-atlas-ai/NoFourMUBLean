"""Replay the remaining named finite batches against their two frozen upstream schedules."""
import json
import os
from pathlib import Path
import subprocess
import sys

work = Path(__file__).resolve().parent
qa = Path(sys.argv[1]).resolve()
receipts = Path(sys.argv[2]).resolve()
env_tool = Path(sys.argv[3]).resolve()
generators = work / "snapshot/generators"
env = dict(os.environ, TMPDIR=str(work), QATLIB_POOL_WAIT_TIMEOUT="21600",
           XDG_RUNTIME_DIR=f"/run/user/{os.getuid()}",
           DBUS_SESSION_BUS_ADDRESS=f"unix:path=/run/user/{os.getuid()}/bus",
           PATH=str(env_tool.parent) + os.pathsep + os.environ["PATH"])

def latest(path):
    data = json.loads((receipts / "pursuits/mub6/notes" / path).read_bytes())
    return data["batches"][-1]["batch"]

def prepare(name, number):
    if name == "tao":
        path = work / f"tao-local{number:03d}-inputs.json"
        script = generators / "stage_tao_local.py"
    else:
        path = work / f"local-graph{number:03d}-binding.json"
        script = work / "stage_graph_with_imports.py"
    subprocess.run([sys.executable, "-B", str(script), str(number), str(path)],
                   cwd=qa, env=env, check=True)
    data = json.loads(path.read_bytes())
    return data["job"]["modules"] if name == "tao" else data["modules"]

while True:
    tao = latest("tao-original-refinements/named-local-continuation.json") + 1
    graph = latest("seed0-pair-rows-local-continuation.json") + 1
    batch = [(name, index) for name, index, end in
             [("tao", tao, 56), ("graph", graph, 35)] if index < end]
    if not batch:
        break
    modules = []
    for name, index in batch:
        modules.extend(prepare(name, index))
    key = "-".join(f"{name}{index:03d}" for name, index in batch)
    args = [str(env_tool), "run", "--no-prepare", "--allow-local-heavy",
            "--jobs", "1", "--lean-threads", "1", "--memory-budget", "4GiB",
            "--module-timeout", "7200", "--stage-timeout", "86400",
            "--", "lake", "build", *modules]
    with (work / (key + ".log")).open("w") as f:
        run = subprocess.run(args, cwd=qa, env=env, stdout=f, stderr=subprocess.STDOUT)
    (work / (key + ".exit")).write_text(f"{run.returncode}\n")
    run.check_returncode()
    for name, index in batch:
        subprocess.run([sys.executable, "-B", str(work / ("collect_" + name + ".py")),
                        str(work), str(qa), str(receipts), str(index), key],
                       cwd=qa, env=env, check=True)
    print("Verified " + key, flush=True)
