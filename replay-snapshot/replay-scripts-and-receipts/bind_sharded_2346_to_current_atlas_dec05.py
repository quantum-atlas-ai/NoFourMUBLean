"""Use the original sharded physical coefficients for seed 2346 on the current Qatlib lock."""
from hashlib import sha256
import json
from pathlib import Path
import re
from time import sleep

from continue_proofs_dec03 import build, strict, t
from extend_four_sc175_with_audited_window_dec05 import exact_import, output, verified
import connect_verified_2346_chart_to_current_sc175 as connector

branch = t.parent / "mub6-fourier-sc175-20261204"
geometry = t / "group00-geometry-qa"
old = strict / ".lake/mub6-joint/work/package"
joint = t / "sc175-upper-four-source-joint-70cd56c9"
parked = t / "sharded-2346-current-atlas-sources"
pilot = Path("MUB6Joint/PilotBox")
prefix = "MUB6Joint.PilotBox."
manifest = {}
new = "ShardedCertifiedMatched2346"
old_lock = "70cd56c9acc34b252bae8bc44fa8ed7329d655c2"


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def install(path, payload):
    path.parent.mkdir(parents=True, exist_ok=True)
    if not path.is_file():
        path.write_bytes(payload)
    else:
        assert path.read_bytes() == payload, path


def generate():
    cases = (
        (geometry, "BallJets", {"FactoredQuarticBinding2346": "ShardedQuarticBinding2346",
                                 "FrobeniusJacobianBinding2346": "ShardedJacobianBinding2346"}),
        (old, "Actual", {"SlicedCertifiedBallJets2346": "ShardedCertifiedBallJets2346"}),
        (old, "Matched", {"SlicedCertifiedActual2346": "ShardedCertifiedActual2346"}),
    )
    for tree, stem, substitutions in cases:
        src = f"SlicedCertified{stem}2346"
        dest = f"ShardedCertified{stem}2346"
        payload = (tree/pilot/(src+".lean")).read_text().replace(src,dest)
        for before, after in substitutions.items():
            assert before in payload
            payload = payload.replace(before,after)
        install(parked/pilot/(dest+".lean"),payload.encode())


def exact_closure(top):
    queue = [top]
    selected = {}
    while queue:
        module = queue.pop()
        if module in selected:
            continue
        path = Path(*module.split(".")).with_suffix(".lean")
        dst = joint/path
        candidates = [parked/path, geometry/path, old/path,
                      branch/"pursuits/mub6/formalization/joint"/path, dst]
        options = [f for f in candidates if f.is_file()]
        assert options, module
        src = options[0]
        if src.is_relative_to(parked) or "Sharded" in module:
            if dst.is_file():
                assert dst.read_bytes() == src.read_bytes(), (module,dst,src)
        elif dst.is_file():
            if dst.read_bytes() != src.read_bytes():
                # Keep the declared imports already selected in the currently checked joint atlas.
                manifest[module] = {"retained_current":digest(dst),"reference":digest(src)}
            src = dst
        install(dst,src.read_bytes())
        selected[module] = digest(dst)
        queue.extend(re.findall(r"^(?:public |meta )?import (MUB6Joint\.[\w.]+)",dst.read_text(),re.M))
    return selected


if __name__ == "__main__":
    generate()
    dependencies = (
        "2346-sharded-quartic-physical-jet", "2346-sharded-jacobian-physical-jet",
        "group00-2346-split-exact-mixed-physical-binding", "group00-2346-real-cubic-predictor-interval-kernel",
    )
    while not all(map(verified,dependencies)):
        sleep(25)
    lock = json.loads((branch/"lake-manifest.json").read_bytes())
    assert any(p["name"]=="Qatlib" and p["rev"]==old_lock for p in lock["packages"])
    source = prefix+new
    evidence = exact_closure(source)
    (t/"sharded-2346-current-atlas-inputs.json").write_text(json.dumps({
        "qatlib_revision":old_lock,"inputs":evidence,"alternate_existing_imports":manifest,
    },indent=2)+"\n")
    build("group00-2346-sharded-original-closed-ball-current-lock",joint,[source],8)
    provider = Path(*source.split("."))
    cert = output(joint,provider,source+".matched")
    (t/"sharded-2346-current-closed-ball-kernel.json").write_text(json.dumps(cert,indent=2)+"\n")
    while not verified("fourier-global-atlas-original-sc175-root-checked-four"):
        sleep(25)
    connector.CURRENT = joint
    connector.out_name = "MUB6Joint.Mixed.Seed2346FromShardedJets"
    connector.stage(new)
    build("group00-2346-sharded-closed-ball-uses-original-sc175-roots",joint,[connector.out_name],8)
    consumer = Path(*connector.out_name.split("."))
    audited = output(joint,consumer,"MUB6Joint.MixedFourier.SourceTube.excludes2346")
    assert exact_import(joint,consumer,joint,provider) == cert["olean_sha256"]
    audited["matched_chart"] = cert
    (t/"sharded-2346-current-sc175-root-consumer.json").write_text(json.dumps(audited,indent=2)+"\n")
