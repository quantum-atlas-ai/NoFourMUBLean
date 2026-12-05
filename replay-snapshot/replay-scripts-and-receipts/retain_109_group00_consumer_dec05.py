"""Archive the four real Group00 consumers and actual imports of the 109th window."""
import json
from pathlib import Path

from extend_four_sc175_with_audited_window_dec05 import (
    consumer, digest, exact_import, four, geometry, output, read, sc, t, verified,
)

branch = t.parent / "mub6-fourier-sc175-20261204"
review = branch / "pursuits/mub6"
note = review / "notes"
job = "group00-four-enclosures-classified-on-109-original-windows"
assert verified(job)
previous = read(note / "fourier-group00-sc175-108-window-kernel.json")
added = read(note / "sc175-cell04-11-continuous.json")
counts = read(note / "sc175-audited-root-object-index-dec05.json")
geom = sc / "RecoveredBars109"
recovered = sc / "RecoveredBars108"
new = sc / "AuditedBars0411"
geom_theorem = "NoFourMUBs.KernelAtlas.X.SC175.AuditCover.Extended109.recovered_at_bars"
module = four / "FourPlaced109"
main = "MUB6Joint.MixedFourier.SourceTube.four_on_109"
stage = four / "FourPlacedWindow"
g = output(geometry, geom, geom_theorem)
c = output(consumer, module, main)
assert set(g["axioms"]) == set(c["axioms"]) == {"Classical.choice", "Quot.sound", "propext"}
p = exact_import(geometry, geom, geometry, recovered)
a = exact_import(geometry, geom, geometry, new)
assert p == previous["geometry"]["olean_sha256"] and a == added["olean_sha256"]
assert exact_import(consumer, module, geometry, geom) == g["olean_sha256"]
provider = exact_import(consumer, module, consumer, stage)
assert provider == previous["classification"]["actual_olean_imports"]["MUB6Joint.Mixed.FourPlacedWindow"]
g["actual_olean_imports"] = {".".join(recovered.parts): p, ".".join(new.parts): a}
c["actual_olean_imports"] = {".".join(geom.parts): g["olean_sha256"], ".".join(stage.parts): provider}
lock = read(branch / "lake-manifest.json")
qatlib, = [p["rev"] for p in lock["packages"] if p["name"] == "Qatlib"]
assert qatlib == previous["qatlib_revision"]
hint_words = previous["total_hint_words"] + counts["current_assembly"]["Cell04_11"]["words"]
assert previous["windows"] == 108 and hint_words == 697002
content = {"scope": "The four original Fourier affine enclosures classify all 109 recovered continuous SC175 windows at the published radii.",
           "windows": 109, "total_hint_words": hint_words, "new_coordinate": [4, 11],
           "seeds": previous["seeds"], "source_commit": previous["source_commit"],
           "lean_toolchain": previous["lean_toolchain"], "qatlib_revision": qatlib,
           "geometry": g, "classification": c}
for project, dest, name, evidence in ((geometry, "sc175-next-five/geometry", geom, g), (consumer, "joint", module, c)):
    source = project / name.with_suffix(".lean")
    local = review / "formalization" / dest / name.with_suffix(".lean")
    assert digest(source) == evidence["source_sha256"]
    local.parent.mkdir(parents=True, exist_ok=True)
    local.write_bytes(source.read_bytes())
(note / "fourier-group00-sc175-109-window-kernel.json").write_text(json.dumps(content, indent=2) + "\n")
handover = review / "HANDOVER.md"
source = handover.read_text()
old = "已核验的连续窗口增至 109 个，四个 Group00 包络调用第 109 个窗口的构建正在续跑。"
new_text = ("四个 Group00 原包络已通过 `four_on_109` 调用这 109 个窗口，覆盖 697,002 个原提示词。"
            "内核核对了实际导入的 108 窗口对象及新增窗口对象。"
            "定理仍以相位落在原发布仿射包络为条件。[四包络内核回执](notes/fourier-group00-sc175-109-window-kernel.json) ")
assert source.count(old) == 1
handover.write_text(source.replace(old, new_text))
