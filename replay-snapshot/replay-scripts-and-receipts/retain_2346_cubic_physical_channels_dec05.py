"""Retain the checked 2346 cubic coefficient rows with their exact source closure."""
import argparse
import fcntl
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
from time import sleep

from continue_proofs_dec03 import t
from extend_four_sc175_with_audited_window_dec05 import exact_import, output, verified

project = t / "group00-geometry-qa"
work = t.parent / "mub6-fourier-sc175-20261204"
archive = work / "pursuits/mub6/formalization/joint"
scope = Path("MUB6Joint/PilotBox/FactoredExactCubic2346")
notes = work / "pursuits/mub6/notes/fourier-2346-cubic-physical-channel-kernel.json"
data = scope / "Data"


def sha(path):
    return sha256(path.read_bytes()).hexdigest()


def closure(modules):
    pending = list(modules)
    matched = {}
    while pending:
        name = pending.pop()
        relative = Path(*name.split(".")).with_suffix(".lean")
        if relative in matched:
            continue
        original = project / relative
        current = archive / relative
        source = original.read_bytes()
        if current.exists():
            assert current.read_bytes() == source, relative
        else:
            current.parent.mkdir(parents=True, exist_ok=True)
            current.write_bytes(source)
        matched[relative] = sha(current)
        pending.extend(re.findall(r"^(?:(?:public|meta) )?import (MUB6Joint\.\S+)$", source.decode(), re.M))
    return matched


def git(*args):
    return subprocess.check_output(["git", *args], cwd=work, text=True)


def receipt(complete):
    prefix = ".".join(scope.parts)
    audited = {}
    projection_count = 21 if complete else 4
    for kind, count in (("Physical", 30), ("Projected", projection_count)):
        for row in range(count):
            part = f"{kind}{row:02}"
            rel = scope / part
            proof = output(project, rel, f"{prefix}.{part.lower()}")
            proof["data_import_sha256"] = exact_import(project, rel, project, data)
            audited[part] = proof
    assert len({row["data_import_sha256"] for row in audited.values()}) == 1
    attained = [f"{prefix}.{part}" for part in audited]
    if complete:
        attained.append(prefix)
    checked = closure(attained)
    inputs = {}
    for name in re.findall(r"^import (MUB6Joint\.\S+)$", (project / data.with_suffix(".lean")).read_text(), re.M):
        relative = Path(*name.split("."))
        assert sha(project / relative.with_suffix(".lean")) == checked[relative.with_suffix(".lean")]
        inputs[name] = exact_import(project, data, project, relative)
    lock = json.loads((project / "lake-manifest.json").read_bytes())
    value = {"scope": "Kernel equality between the native 2346 cubic interval coefficients and the factored tables.",
             "toolchain": (project / "lean-toolchain").read_text().strip(),
             "mathlib_revision": next(p["rev"] for p in lock["packages"] if p["name"] == "mathlib"),
             "physical_rows": list(range(30)), "projected_rows": list(range(projection_count)), "columns_per_row": 64,
             "common_data_actual_imports": inputs,
             "source_sha256": {str(path): digest for path, digest in sorted(checked.items())}, "audited": audited}
    if complete:
        aggregate = {decl: output(project, scope, f"{prefix}.{decl}") for decl in ("interval", "jet_bound")}
        aggregate["actual_imports"] = {
            part: exact_import(project, scope, project, scope / part) for part in audited
        }
        assert all(aggregate["actual_imports"][part] == row["olean_sha256"] for part, row in audited.items())
        value["projected_jet"] = aggregate
    notes.write_text(json.dumps(value, indent=2) + "\n")
    return checked


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--complete", action="store_true")
    complete = parser.parse_args().complete
    if complete:
        while not verified("group00-2346-factored-cubic-all-coefficients"):
            sleep(30)
    with (t / "local-delivery.lock").open("a") as lease:
        fcntl.flock(lease, fcntl.LOCK_EX)
        before = git("rev-parse", "HEAD").strip()
        checked = receipt(complete)
        handover = work / "pursuits/mub6/HANDOVER.md"
        body = handover.read_text()
        marker = "Group00 的通用导数界已通过 Lean 和三公理审计。"
        assert body.count(marker) == 1
        line = ("种子 2346 的三阶 Gram 区间中点和宽度已按原算式核验全部 30 个物理通道及前 4 个左逆投影行，"
                "每行 64 项。共 34 条 Lean 定理均通过三公理审计，并实际导入同一份区间数据对象。余下 17 个投影行及整球残差接合继续构建。"
                "[具名行、源码与实际导入](notes/fourier-2346-cubic-physical-channel-kernel.json)\n\n")
        if complete:
            full = ("种子 2346 的三阶 Gram 区间中点和宽度已按原算式核验全部 30 个物理通道和 21 个左逆投影行，"
                    "每行 64 项。Lean 已核准三阶残差区间与整方向范数界，并逐行回读其实际导入对象。"
                    "[三阶残差、源码与实际导入](notes/fourier-2346-cubic-physical-channel-kernel.json)\n\n")
            assert body.count(line) == 1
            handover.write_text(body.replace(line, full, 1))
        elif line not in body:
            handover.write_text(body.replace(marker, line + marker, 1))
        selected = [str((archive / f).relative_to(work)) for f in checked]
        selected.extend(str(f.relative_to(work)) for f in (notes, handover))
        assert git("rev-parse", "HEAD").strip() == before
        git("add", "--", *selected)
        git("diff", "--cached", "--check")
        message = ("Retain the verified 2346 cubic interval and projected jet"
                   if complete else "Retain the audited physical cubic channels of the original 2346 chart")
        print(git("commit", "-m", message, "--", *selected), end="")
