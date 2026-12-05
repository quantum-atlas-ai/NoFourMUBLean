"""Serially stage the verified upstream split and build the four-seed exclusion."""
from pathlib import Path
import hashlib
import os
import runpy
import shutil
import subprocess
import sys
import time

work, tmp, exe = map(Path, sys.argv[1:4])
project = work / ".lake/mub6-joint/work/package"
up = work / ".lake/mub6-upstream"
relative = Path("kernel_atlas/lean/KernelAtlas/X/SC175")
ref = tmp / "fresh-sc175" / relative
expected = list(ref.glob("H2Slab*.lean")) + list((ref / "Subslabs").glob("Cell*.lean"))
assert len(expected) == 156
controller = Path("/proc/88816/cmdline")
while controller.exists():
    try:
        if b"MUB6Joint.Seed0Native.Slab00_08" not in controller.read_bytes():
            break
    except FileNotFoundError:
        break
    time.sleep(10)
assert (up / ".lake/build/lib/lean/KernelAtlas/X/SC175/Subslabs/Cell00_00.olean").is_file()
base = up / relative
if (base / "H2Slab00.lean").read_bytes() != (ref / "H2Slab00.lean").read_bytes():
    runpy.run_path(str(work / "pursuits/mub6/sources/no-four-mubs/materialize.py"))["split_sc175"](up)
for f in expected:
    assert f.read_bytes() == (base / f.relative_to(ref)).read_bytes(), f
src = work / "pursuits/mub6/formalization/joint"
for rel in ["MUB6Joint/FourierEnclosureGeometry.lean", *("MUB6Joint/Mixed/" + n + ".lean" for n in
        ["Core","Transfer","Atlas","EdgeXAtlas","RecordFree","FourierMethod","FourierChecked",
         "FourierGroup00Bounds","FourierSC175","FourierGroup00","Greatest"])]:
    f, dest = src / rel, project / rel
    if not dest.exists() or dest.read_bytes() != f.read_bytes():
        shutil.copy2(f,dest)
    print(rel, hashlib.sha256(dest.read_bytes()).hexdigest(), flush=True)
env = dict(os.environ, TMPDIR=str(tmp), XDG_RUNTIME_DIR="/run/user/1002",
           DBUS_SESSION_BUS_ADDRESS="unix:path=/run/user/1002/bus", QATLIB_POOL_WAIT_TIMEOUT="172800")
cmd = [str(exe), "--project", ".", "run", "--no-prepare", "--allow-local-heavy",
       "--jobs", "1", "--lean-threads", "1", "--memory-budget", "12GiB",
       "--module-timeout", "14400", "--stage-timeout", "604800", "--", "lake", "build",
       "MUB6Joint.Mixed.FourierGroup00", "MUB6Joint.Mixed.Greatest"]
print("Starting", *cmd, flush=True)
code = subprocess.call(cmd, cwd=project, env=env)
(tmp / "sc175-group00-kernel.exit").write_text(str(code) + "\n")
sys.exit(code)
