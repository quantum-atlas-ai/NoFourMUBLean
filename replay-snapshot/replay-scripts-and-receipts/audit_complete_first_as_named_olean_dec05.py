"""Audit the exact original seed-zero proof as a named, resource-managed Lake module."""
import json
from pathlib import Path
import re

from audit_completed_first_seed import (
    base, joint, oq, numeric, module, ball, tree, rows, ready, module_path, obj, read, digest, bound_import,
    decls, whitelist, t,
)
from bind_current_first_ball_and_tao import extend_owned_modules
from continue_proofs_dec03 import build

audit_module="MUB6Joint.VerifyCertifiedFirstSeed"
key="independent-audit-on-complete-first-seed-named-module"

ready()
source = joint/module_path(module).with_suffix(".lean")
artifact = obj(joint,module)
trace = read(artifact.with_suffix(".trace"))
assert not trace["synthetic"] and any(a==str(source) for a,_ in trace["inputs"])
setup=read(joint/".lake/build/ir"/module_path(module).with_suffix(".setup.json"))["importArts"]
physical={}
for name, project in [(ball,joint),(tree,numeric),(rows,oq)]:
    imported=bound_import(setup,name)
    verified=obj(project,name)
    assert digest(imported)==digest(verified)
    physical[name]={"source_sha256":digest(project/module_path(name).with_suffix(".lean")),
                    "olean_sha256":digest(imported)}
assert physical[tree]["olean_sha256"]=="30f27fb5de6b85cee66156522a692a45a8f4afd5dae5ddf95b513ade3773feb9"
preflight=read(base/"certified-first-seed-source-preflight.json")
for path, record in preflight["source_bindings"].items():
    assert digest(oq/path)==record["after_sha256"]
extend_owned_modules([audit_module])
leaf=joint/module_path(audit_module).with_suffix(".lean")
lines=[f"import {module}","import Lean.Util.CollectAxioms","",
       "set_option autoImplicit false","set_option warningAsError true",""]
for decl in decls:
    lines.append(f"#print axioms {decl}")
lines.extend(["run_cmd do","  for decl in #["+", ".join(chr(96)*2+decl for decl in decls)+"] do",
              "    for ax in ← Lean.collectAxioms decl do",
              "      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do",
              '        throwError "unexpected axiom {ax}"',""])
leaf.write_text("\n".join(lines))
build(key,joint,[audit_module],8)
audit_obj=obj(joint,audit_module)
events=read(audit_obj.with_suffix(".trace"))
assert not events["synthetic"] and any(a==str(leaf) for a,_ in events["inputs"])
actual=read(joint/".lake/build/ir"/module_path(audit_module).with_suffix(".setup.json"))["importArts"]
assert digest(bound_import(actual,module))==digest(artifact)
msg=" ".join(row["message"] for row in events["log"])
axioms={}
for decl in decls:
    m=re.search(rf"'{re.escape(decl)}' depends on axioms:\s*\[([^\]]*)\]",msg)
    assert m,decl
    ax=[a.strip() for a in m[1].split(",") if a.strip()]
    assert set(ax)<=whitelist
    axioms[decl]=ax
qrev,=[p["rev"] for p in read(joint/"lake-manifest.json")["packages"] if p["name"]=="Qatlib"]
receipt={"qatlib_revision":qrev,"lean_toolchain":(joint/"lean-toolchain").read_text().strip(),
         "consumer":{"source_sha256":digest(source),"olean_sha256":digest(artifact)},
         "proof_bindings":physical,"audit_source_sha256":digest(leaf),
         "audit_olean_sha256":digest(audit_obj),
         "source_preflight_sha256":digest(base/"certified-first-seed-source-preflight.json"),
         "axioms":axioms}
path=t/"verified-complete-first-seed-closed-consumer.json"
path.write_text(json.dumps(receipt,indent=2)+"\n")
print("Verified the original first seed and all four declared axiom closures.",flush=True)
