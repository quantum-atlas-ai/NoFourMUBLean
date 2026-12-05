"""Bind the original tail root to its published continuous SC175 window."""
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
from time import sleep

from continue_proofs_dec03 import build, e, env, t
from retain_sc175_pinned_cell import receipt
from replay_dense_sc175_tail import primary, secondary
import stage_two_more_sc175_windows as runner

cell = "Cell04_05"
module = "KernelAtlas.X.SC175.Subslabs." + cell
relative = Path(*module.split("."))
artifact = secondary / ".lake/build/lib/lean" / relative.with_suffix(".olean")
marker = t / f"sc175-isolated-tail-{cell}-4gib.exit"
log = marker.with_suffix(".log")
declaration = "NoFourMUBs.KernelAtlas.X.SC175.sub2_4_5"


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def terminal_artifact():
    trace = artifact.with_suffix(".trace")
    if not artifact.is_file() or not trace.is_file():
        return False
    sample = json.loads(trace.read_bytes())
    actual = any(Path(f) == secondary / relative.with_suffix(".lean") for f, _ in sample["inputs"])
    return not sample["synthetic"] and actual and any(
        f"'{declaration}' depends on axioms: [propext]" in line["message"] for line in sample["log"])


def active_original():
    pool = json.loads(subprocess.check_output([e, "pool", "status"], env=env))
    return any(Path(entry["owner"]) == secondary and
               Path(f"/proc/{entry['pid']}/fd/1").resolve() == log for entry in pool["leases"])


def part_denied():
    if not marker.exists() or marker.stat().st_mtime_ns < log.stat().st_mtime_ns:
        return None
    if marker.read_text().strip() == "0":
        return None
    problem = re.search(r"permission denied \(error code: 13\)\n  file: (.*Part\d{3}\.ilean)", log.read_text())
    if not problem:
        return None
    entry = Path(problem[1])
    parent = secondary / ".lake/build/lib/lean/KernelAtlas/X/SC175/PhysicalParts" / cell
    assert entry.parent == parent
    return entry


def obtain_root():
    while True:
        if terminal_artifact():
            return receipt(secondary, secondary, 4, 5)
        if not active_original() and (entry := part_denied()) is not None:
            # Keep the shared cache inode unchanged. Only its local output link was in the way.
            if entry.is_file() and not entry.is_symlink():
                assert entry.stat().st_nlink >= 2 and not entry.stat().st_mode & 0o222
                subprocess.run(["trash-put", "--", entry], check=True, env=env)
            build("sc175-tail-root-0405-after-duplicate-writer-is-gone", secondary, [module], 4)
            assert terminal_artifact()
            return receipt(secondary, secondary, 4, 5)
        sleep(25)


if __name__ == "__main__":
    proof = obtain_root()
    assert proof["axioms"] == ["propext"] and proof["theorem"] == declaration
    assert all(digest(primary / f) == h == digest(secondary / f) for f, h in proof["source_files"].items())
    (t / "sc175-cell04-05-original-root-retained.json").write_text(json.dumps(proof, indent=2) + "\n")
    result = {(4,5):(cell,proof)}
    runner.module = "SC175Consumer.AuditedBars0405"
    runner.name = Path(*runner.module.split("."))
    runner.result = t / "sc175-cell04-05-continuous-receipt.json"
    runner.group = "NoFourMUBs.KernelAtlas.X.SC175.AuditCover.At0405"
    runner.key = "sc175-window-04-05-at-published-radii"
    runner.install(result)
    build(runner.key,runner.out,[runner.module],8)
    runner.record(result)
