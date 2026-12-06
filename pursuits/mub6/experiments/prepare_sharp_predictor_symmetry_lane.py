"""Prepare original T3/T4 physical lanes, separating exact symmetry,
finite checks, and typed raw/projected consumers. No Lean is invoked."""
import argparse, hashlib, json, re, shutil
from pathlib import Path

def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()

def prep(b, kind):
    n, w, block = (3, 64, 8) if kind == "T3" else (4, 256, 16)
    d = b / f"seed3-sharp-physical-{kind.lower()}-symmetry-candidate"
    backup = d / "original-unsplit"
    backup.mkdir(exist_ok=True)
    if not (backup / "manifest.json").exists():
        shutil.copyfile(d / "manifest.json", backup / "manifest.json")
        for f in d.glob("*.lean"): shutil.copyfile(f, backup / f.name)
    old = json.loads((backup / "manifest.json").read_text())
    R = f"MUB6Joint.Seed3SharpActual.{kind}.Physical"
    reg = {}
    def put(stem, s, name):
        p = d / (stem + ".lean")
        p.write_text(s)
        reg[stem] = {"module": name, "source_sha256": sha(p), "deps": []}
    generic = b / "seed3-sharp-predictor-symmetric-entries-candidate"
    gp = generic / "PredictorBoxSymmetry.lean"
    gr = json.loads((generic / "receipts.json").read_text())["PredictorBoxSymmetry"]
    go = generic / "objects/PredictorBoxSymmetry.olean"
    assert gr["actual_return"] == 0 and sha(gp) == gr["identity"]["source"] and sha(go) == gr["object"]
    base = json.loads((b / "seed3-weighted-targets-first-group-candidate/base.setup.json").read_text())
    base["importArts"]["MUB6Joint.PredictorBoxSymmetry"] = [[str(go.resolve())]]
    (d / "base.setup.json").write_text(json.dumps(base, sort_keys=True))
    shutil.copyfile(b / "seed3-weighted-targets-first-group-candidate/run.py", d / "run.py")
    put(kind + "Check", (backup / (kind + "Check.lean")).read_text(), R + ".Check")
    s = (backup / (kind + "Transport.lean")).read_text()
    pre = s.split("theorem h2_ref_symm")[0]
    first = s.split("theorem raw_cols_step")[0]
    first = first.replace("  rw [h2_box_symm,h2_box_symm]",
        "  rw [h2_box_symm ((StoredJacobian.rows p).1,k) i j, h2_box_symm ((StoredJacobian.rows p).2,k) i j]\n  rfl")
    put(kind + "SymStep", first + "end " + R + "\n", R + ".SymStep")
    pref = f"import {R}.SymStep\n" + pre
    groups = w // block
    leaves = []
    for a in range(n - 1):
        for q in range(groups):
            tag = f"{a}{q:02}"
            stem = kind + "Sym" + tag
            body = pref
            for t in ("raw", "err"):
                body += f"theorem {t}_cols_{tag} : ∀ j : Fin {block},\n    {t}Cols (⟨{block*q}+j.val,by omega⟩ : Fin {w})={t}Cols (step {a} ⟨{block*q}+j.val,by omega⟩) := by decide +kernel\n"
            name = R + ".Sym" + tag
            put(stem, body + "end " + R + "\n", name)
            leaves.append(name)
    transport = "".join(f"import {x}\n" for x in leaves) + pref
    for t in ("raw", "err"):
        transport += f"""theorem {t}_cols_step (s : Fin {n-1}) (j : Fin {w}) : {t}Cols j={t}Cols (step s j) := by
  obtain ⟨a,b,e⟩ : ∃ a : Fin {groups}, ∃ b : Fin {block},
      j=(⟨{block}*a.val+b.val,by omega⟩ : Fin {w}) := by
    refine ⟨⟨j.val/{block},by omega⟩,⟨j.val%{block},by omega⟩,?_⟩
    apply Fin.ext
    change j.val={block}*(j.val/{block})+j.val%{block}
    omega
  rw [e]
  fin_cases s <;> fin_cases a
"""
        for a in range(n - 1):
            for q in range(groups):
                transport += f"""  · change {t}Cols (⟨{block*q}+b.val,by omega⟩ : Fin {w})={t}Cols (step {a} ⟨{block*q}+b.val,by omega⟩)
    exact {t}_cols_{a}{q:02} b
"""
    transport += s[s.index("theorem check_step"):]
    transport = transport.replace("  rw [←canonical_run]\n  exact replay_iff _ _ _", "  exact (replay_iff i (path j) j).trans (by rw [canonical_run j])")
    put(kind + "Transport", transport, R + ".Transport")
    for i in range(30):
        st = f"{kind}Entry{i:02}"
        put(st, (backup / (st + ".lean")).read_text(), R + f".Row{i:02}")
    orig = (backup / (kind + "Physical.lean")).read_text()
    checks = orig.split("theorem true_entry")[0].replace("set_option maxHeartbeats 0", "set_option maxHeartbeats 3000000")
    put(kind + "Checks", checks + "end " + R + "\n", R + ".Checks")
    c = b / "seed3-sharp-physical-entries-candidate"
    for st, suffix in [("TrueEntry", "TrueEntry"), ("RawError", "RawError"), ("RefOp", "RefOp"), ("Physical", "")]:
        t = (c / ("C" + st + ".lean")).read_text().replace("Seed3SharpActual.C", "Seed3SharpActual." + kind).replace("Seed3SharpGram.C", "Seed3SharpGram." + kind).replace("trueRawC", "trueRaw" + kind).replace("Fin 84", f"Fin {w}").replace(" .c ", " ." + kind.lower() + " ")
        put(kind + st, t, R + ("." + suffix if suffix else ""))
    names = {x["module"]: k for k, x in reg.items()}
    earlier = set()
    for st, x in reg.items():
        deps = [names[z] for z in re.findall(r"^import (\S+)", (d / (st + ".lean")).read_text(), re.M) if z in names]
        assert set(deps) <= earlier, (st, deps)
        x["deps"] = deps
        earlier.add(st)
    old["modules"] = reg
    old["generic_symmetry_object_sha256"] = sha(go)
    (d / "manifest.json").write_text(json.dumps(old, indent=2) + "\n")
    print(kind, len(reg), "modules; original", old["original_ordered_checks"], "checks; exact canonical", old["canonical_checks"])

if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("base", type=Path)
    p.add_argument("kind", choices=["T3", "T4"])
    a = p.parse_args()
    prep(a.base.resolve(), a.kind)
