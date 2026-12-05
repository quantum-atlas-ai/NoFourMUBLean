"""Build the exact released (7,6) and (9,4) continuous windows with named root imports."""
from pathlib import Path
import json

from continue_proofs_dec03 import build, t
from extend_four_sc175_with_audited_window_dec05 import digest, exact_import, output

geom=t/"sc175-upper-shared-geometry"
numbers=t/"sc175-light-qa"
branch=t.parent/"mub6-fourier-sc175-20261204"
module=Path("SC175Consumer/AuditedPair07060904")
new="NoFourMUBs.KernelAtlas.X.SC175.AuditCover.At07060904"
previous="NoFourMUBs.KernelAtlas.X.SC175.ReplayWindows.AdditionalPair"
operator=Path("SC175Consumer/WindowAtPublished")
classification=Path("KernelAtlas/SC175Replay/AdditionalPair")


def stage():
    raw=(numbers/classification.with_suffix(".lean")).read_text()
    start=raw.index("/-- The audited root pairs")
    end=raw.index("#print axioms checked",start)
    source=(geom/"SC175Consumer/AdditionalPair.lean").read_text()
    source=source.replace("import KernelAtlas.SC175Replay.AdditionalPair",
        "import KernelAtlas.SC175Replay.Window\nimport KernelAtlas.X.SC175.Subslabs.Cell07_06\n"
        "import KernelAtlas.X.SC175.Subslabs.Cell09_04")
    source=source.replace(previous,new)
    anchor="open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas\n"
    assert source.count(anchor)==1
    source=source.replace(anchor,anchor+"open ReplayWindows (Window)\n\n"+raw[start:end])
    dest=geom/module.with_suffix(".lean")
    if dest.is_file():
        assert dest.read_text()==source
    else:
        dest.write_text(source)


if __name__=="__main__":
    stage()
    build("sc175-exact-07-06-and-09-04-continuous-at-original-radii",geom,[".".join(module.parts)],8)
    outcome=output(geom,module,new+".covered")
    assert set(outcome["axioms"])=={"propext","Classical.choice","Quot.sound"}
    idx_file=branch/"pursuits/mub6/notes/sc175-audited-root-object-index-dec05.json"
    idx=json.loads(idx_file.read_bytes())
    refs={}
    for key in ("Cell07_06","Cell09_04"):
        name=Path("KernelAtlas/X/SC175/Subslabs")/key
        expected=idx["current_assembly"][key]
        assert digest(numbers/name.with_suffix(".lean"))==expected["source_sha256"]
        actual=exact_import(geom,module,numbers,name)
        assert actual==expected["olean_sha256"]
        refs[key]={"source_sha256":expected["source_sha256"],"import_olean_sha256":actual,
                   "words":expected["words"]}
    outcome["original_roots"]=refs
    outcome["actual_window_operator"]=exact_import(geom,module,geom,operator)
    outcome["coordinates"]=[[7,6],[9,4]]
    (t/"sc175-exact-07-06-and-09-04-current-continuous-receipt.json").write_text(json.dumps(outcome,indent=2)+"\n")
