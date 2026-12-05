"""Replay the other three Group00 original-chart continuation interfaces."""

from pathlib import Path
import re
from shutil import copy2
import time

from continue_proofs_dec03 import build, strict, t

PILOT = Path("MUB6Joint/PilotBox")
FROM = t / "group00-geometry-qa"
TO = strict / ".lake/mub6-joint/work/package"
SEEDS = ((1, 2569), (2, 2598), (3, 2634))


def synchronize(relative):
    source, target = FROM / relative, TO / relative
    if target.is_file():
        if source.read_bytes() != target.read_bytes():
            raise ValueError(f"conflicting original proof source: {relative}")
    else:
        copy2(source, target)


def replace_once(text, old, new):
    if text.count(old) != 1:
        raise ValueError(f"expected one occurrence of {old!r}")
    return text.replace(old, new)


def local_closure(targets, *, match_existing=True):
    seen = set()
    pending = list(targets)
    while pending:
        module = pending.pop()
        if module in seen:
            continue
        seen.add(module)
        relative = Path(*module.split('.')).with_suffix('.lean')
        target = TO / relative
        if not target.is_file() or (match_existing and (FROM / relative).is_file()):
            target.parent.mkdir(exist_ok=True, parents=True)
            synchronize(relative)
        pending.extend(name for name in re.findall(r'^(?:public |meta )?import ([\w.]+)', target.read_text(), re.M)
                       if name.startswith('MUB6Joint.'))
    return seen


def stage():
    baseline = (TO / PILOT / "ActualDirect2346.lean").read_text()
    frame_norm = (TO / PILOT / "QuadraticFrameNorm.lean").read_text()
    for index, seed in SEEDS:
        for name in ("TangentArithmetic", "Actual"):
            synchronize(PILOT / f"{name}{seed}.lean")

        cap, = re.findall(
            rf"theorem phase_quad{seed}\b.*?\(\(([0-9]+/[0-9]+)\) : ℝ\)",
            frame_norm,
            re.S,
        )
        text = re.sub(r"(?<=[A-Za-z])2346\b", str(seed), baseline)
        text = replace_once(text, "import MUB6Joint.PilotBox.PublishedTangent\n",
                            "import MUB6Joint.PilotBox.PublishedTangentMore\n")
        text = replace_once(text, ".chart 0", f".chart {index}")
        text = replace_once(text, "990943/65536", cap)
        target = TO / PILOT / f"ActualDirect{seed}.lean"
        if target.exists() and target.read_text() != text:
            raise ValueError(f"continuation interface already differs: {target}")
        if not target.exists():
            target.write_text(text)
    planned = local_closure(f"MUB6Joint.PilotBox.ActualDirect{seed}" for _, seed in SEEDS)
    print(f"Original continuation targets have {len(planned)} joint proof modules", flush=True)


def ready(seed):
    key = f"group00-original-{seed}-tangent-kernel"
    log, result = (t / (key + suffix) for suffix in (".log", ".exit"))
    return (result.is_file() and log.is_file() and result.stat().st_mtime_ns >= log.stat().st_mtime_ns
            and result.read_text().strip() == "0")


if __name__ == "__main__":
    while not all(ready(seed) for _, seed in SEEDS):
        time.sleep(30)
    stage()
    build("group00-original-other-three-direct-continuations", TO,
          [f"MUB6Joint.PilotBox.ActualDirect{seed}" for _, seed in SEEDS], 8)
