"""Audit the current-lock atlas consumer and the exact Tao inputs it imports."""
from pathlib import Path
from hashlib import sha256
import subprocess
import json
import time
from continue_proofs_dec03 import strict,t

strict=t/"tao-current-lock-oq"
joint=strict/".lake/mub6-joint/work/package"
key="tao-orbit-relocked-93ad-global-consumer"
mark,log=(t/(key+s) for s in (".exit",".log"))
while not (mark.is_file() and log.is_file() and mark.stat().st_mtime_ns>=log.stat().st_mtime_ns):
    time.sleep(20)
assert mark.read_text().strip()=="0", log
assert "Build completed successfully" in log.read_text()

h=lambda path: sha256(path.read_bytes()).hexdigest()
jload=lambda path:json.loads(path.read_bytes())
preflight={"source_sha256":jload(t/"tao-93ad-global-inputs.json")}
frozen=jload(t/"verified-tao-orbit-exclusion-imports.json")
for path,hash_ in preflight["source_sha256"].items():
    repo=joint if path.startswith("MUB6Joint/") else strict
    assert h(repo/path)==hash_,path

def objects(module):
    name=Path(*module.split("."))
    obj=joint/".lake/build/lib/lean"/name.with_suffix(".olean")
    trace=jload(obj.with_suffix(".trace"))
    source=joint/name.with_suffix(".lean")
    assert not trace["synthetic"] and any(Path(path).resolve()==source.resolve() for path,_ in trace["inputs"])
    setup=jload(joint/".lake/build/ir"/name.with_suffix(".setup.json"))["importArts"]
    return source,obj,trace,setup

def verified(module,theorem):
    source,obj,trace,_=objects(module)
    target=f"'{theorem}' depends on axioms: [propext, Classical.choice, Quot.sound]"
    assert any(target in event["message"] for event in trace["log"]),theorem
    return {"theorem":theorem,"source_sha256":h(source),"olean_sha256":h(obj),
            "axioms":["propext","Classical.choice","Quot.sound"]}

def imported(consumer,name):
    _,_,_,setup=objects(consumer)
    obj,=[joint/a for group in setup[name] for a in group if a.endswith(".olean")]
    return obj

consumer="MUB6Joint.Mixed.WithTaoCorrected"
tao="MUB6Joint.TaoExclusion"
tao_source=joint/Path(*tao.split(".")).with_suffix(".lean")
assert h(tao_source)==frozen["source_sha256"]
assert h(imported(consumer,tao))==frozen["olean_sha256"]
result={
    "global_consumer":verified(consumer,"MUB6Joint.MixedFourier.Pilot.greatest_with_tao"),
    "tao":{field:frozen[field] for field in ("theorem","source_sha256","olean_sha256","axioms")},
    "tao_classifier_imports":{},
}
for name,origin in frozen["physically_checked_inputs"].items():
    source=strict/Path(*name.split(".")).with_suffix(".lean")
    assert h(source)==origin["source_sha256"]
    endpoint=imported(consumer,name)
    assert h(endpoint)==origin["olean_sha256"]
    result["tao_classifier_imports"][name]={"source_sha256":h(source),"olean_sha256":h(endpoint)}
result["import_verification"]="The current Lake setup points to byte-identical objects audited in the frozen Tao receipt."
result["checked_source_count"]=len(preflight["source_sha256"])
manifest=jload(joint/"lake-manifest.json")
rev,=[p["rev"] for p in manifest["packages"] if p["name"]=="Qatlib"]
assert rev=="93adf0b6c772cbd59b1197a7b3b9135548edb82f"
assert subprocess.check_output(["git","-C",joint/".lake/packages/Qatlib","rev-parse","HEAD"],text=True).strip()==rev
result["qatlib_revision"]=rev
result["lean_toolchain"]=(joint/"lean-toolchain").read_text().strip()
result["original_tao_inputs_sha256"]=h(t/"verified-tao-orbit-exclusion-imports.json")
result["remaining_inputs"]=["SC175 neighborhood exclusion","four corrected Group00 balls",
    "remaining seed and edge balls","seed and edge boundary covers"]
with (t/"verified-tao-current-lock-global-consumer.json").open("x") as out:
    json.dump(result,out,indent=2)
    out.write("\n")
print("Audited the actual Tao object imported by the current-lock global atlas consumer.",flush=True)
