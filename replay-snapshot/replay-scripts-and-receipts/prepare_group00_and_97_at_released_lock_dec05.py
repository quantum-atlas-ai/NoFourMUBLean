"""Use one Qatlib lock for the original geometry and its all-97 atlas consumer."""
from hashlib import sha256
import json

import assemble_actual_sc175_upper_join as setup
from continue_proofs_dec03 import build,t
from retain_ordered_fourier_stage import read_audit
import stage_97_with_checked_roots_dec05 as stage

old=setup.JOINT
target=t/"sc175-upper-four-source-joint-70cd56c9"
setup.JOINT=target
stage.JOINT=target
if not (target/"lake-manifest.json").is_file():
    setup.configure_joint()
for file in (old/"MUB6Joint").rglob("*.lean"):
    if "/ScalarRows/" in str(file):
        continue
    name = file.relative_to(old)
    dest = target/name
    if name.as_posix() in {"MUB6Joint/Mixed/FourierGroup00Bounds.lean",
                            "MUB6Joint/Mixed/SourceTube.lean"} and dest.exists():
        historical = setup.OLD_JOINT / name
        assert dest.read_bytes() in (historical.read_bytes(),file.read_bytes()),name
        dest.write_bytes(file.read_bytes())
    else:
        setup.put(dest,file.read_bytes())
expected=stage.stage()
pin=json.loads((target/"lake-manifest.json").read_bytes())
rev,=[item["rev"] for item in pin["packages"] if item["name"]=="Qatlib"]
assert rev=="70cd56c9acc34b252bae8bc44fa8ed7329d655c2"
decl0="MUB6Joint.MixedFourier.SourceTube.greatest_from_roots"
decl1="MUB6Joint.MixedFourier.SourceTube.Published.all_exclude"
decl2="MUB6Joint.MixedFourier.Checked97.greatest"

def checked_module(module, declaration):
    source=target/stage.mixed/(module.rsplit(".",1)[1]+".lean")
    obj=target/".lake/build/lib/lean"/source.relative_to(target).with_suffix(".olean")
    trace=json.loads(obj.with_suffix(".trace").read_bytes())
    assert not trace["synthetic"] and any(p==str(source) for p,_ in trace["inputs"])
    message=" ".join(" ".join(m["message"].split()) for m in trace["log"])
    assert f"'{declaration}' depends on axioms: [propext, Classical.choice, Quot.sound]" in message
    return {"theorem":declaration,"source_sha256":sha256(source.read_bytes()).hexdigest(),
            "olean_sha256":sha256(obj.read_bytes()).hexdigest()}

def actual_import(consumer,dep):
    path=target/".lake/build/ir"/stage.mixed/(consumer.rsplit(".",1)[1]+".setup.json")
    raw=json.loads(path.read_bytes())["importArts"][dep][0][0]
    return sha256((target/raw).read_bytes()).hexdigest()

build("group00-published-root-consumer-on-70cd56",target,[stage.group00],6)
pilot=checked_module(stage.group00,decl0)
for group in range(1,25,4):
    upto=min(group+4,25)
    build(f"published-fourier-fit-on-70cd56-{group:02}-{upto-1:02}",target,
          [f"{stage.package}.FourierTube.Group{i:02}" for i in range(group,upto)],6)
build("published-fourier-97-local-results-on-70cd56",target,[stage.placement],6)
local=checked_module(stage.placement,decl1)
assert actual_import(stage.placement,stage.group00)==pilot["olean_sha256"]
build("published-fourier-97-global-consumer-on-70cd56",target,[stage.coverage],6)
global_result=checked_module(stage.coverage,decl2)
assert actual_import(stage.coverage,stage.placement)==local["olean_sha256"]
report={"revision":rev,"indices":expected["original_indices"],"group00":pilot,
        "local_exclusion_from_root_checks":local,"global_consumer_from_root_checks":global_result}
setup.put(t/"published-fourier-97-local-and-global-on-70cd56.json",(json.dumps(report,indent=2)+"\n").encode())
