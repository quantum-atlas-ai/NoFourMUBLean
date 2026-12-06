"""Emit exact mixed-scale projection errors from pinned original packet data.

The raw columns are bound in Lean to the identical verified rounded Gram
rows. Integer masses are computed per source row and checked in the kernel.
"""
import argparse
from fractions import Fraction as F
import gzip
import hashlib
import json
from pathlib import Path
from export_seed_c1_list_gram import emit as gram_emit, rows
from export_seed_c1_rounded_gram import PREFIX,rat


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def load(path):
    raw=path.read_bytes()
    return sha(raw),json.loads(gzip.decompress(raw))


def emit(base_path,packet_path,out):
    base_sha,base=load(base_path)
    packet_sha,p=load(packet_path)
    assert p["source"]["base_sha256"]==base_sha and p["seed"]==base["seed"]
    seed=p["seed"];out.mkdir(parents=True,exist_ok=True)
    head=f"SeedAtlasSeed{seed:04}"
    root=f"QatlibOpenQuestions.MUB6.SeedAtlas.RoundedGramCertificate.Seed{seed:04}"
    cross_ns=f"QatlibOpenQuestions.MUB6.SeedAtlas.RoundedCrossProduct.Seed{seed:04}"
    c=base["cubic"]
    raw3={"numerator":c["rounded"],"factor":c["factor"],"scale":c["scale"],
          "s":c["spectral_center"],"bound":c["spectral_bound"],"delta":c["gram_defect_bound"]}
    assert raw3["scale"]==2**20
    jobs=[gram_emit(seed,"RawThird",raw3,base_sha,out)]
    W=p["left"]["W0_num"];dw=p["left"]["W0_scale"]
    assert len(W)==21 and all(len(r)==30 for r in W) and dw==2**32
    nleft=head+"ProjectedLeftExact";nsleft=cross_ns+".LeftExact"
    f=out/(nleft+".lean")
    f.write_text("\n".join(["module",f"public import {PREFIX}.SeedAtlasRoundedCrossProduct",
        "import Lean.Util.CollectAxioms","@[expose] public section","set_option autoImplicit false",
        "set_option warningAsError true","set_option maxRecDepth 100000","set_option maxHeartbeats 0",
        "open Matrix",f"namespace {nsleft}","open RoundedCrossProduct",f"def rows : Fin 21 → List ℤ := {rows(W)}",
        f"def scale : ℤ := {dw}","theorem lengths : ∀ i, (rows i).length=30 := by decide +kernel",
        "noncomputable def W0 : Matrix (Fin 21) (Fin 30) ℝ := realMatrix rows scale",
        f"end {nsleft}",""]))
    jobs.append(dict(module=PREFIX+"."+nleft,source_sha256=sha(f.read_bytes()),theorem=nsleft+".lengths"))
    for name,raw in [("Third",raw3),("Fourth",p["raw4"]["raw"])]:
        raw_num=raw["numerator"];q=raw["scale"]
        projected=p[name.lower()]["projected"];C=projected["numerator"];bound=F(p[name.lower()]["round_error"])
        m=len(raw_num[0]);cols=[list(r) for r in zip(*raw_num)]
        assert q==projected["scale"]==2**20 and len(raw_num)==30 and len(C)==21
        assert all(len(r)==m for r in raw_num+C)
        mass=[sum((sum(a*b for a,b in zip(W[i],cols[j]))-dw*C[i][j])**2 for j in range(m)) for i in range(21)]
        assert F(sum(mass)) <= (bound*dw*q)**2
        mod=head+"ProjectedProduct"+name;ns=cross_ns+"."+name
        raw_ns=root+".ListRaw"+name;proj_ns=root+".ListProjected"+name
        s=["module",f"public import {PREFIX}.{nleft}",f"public import {PREFIX}.{head}ListGramRaw{name}",
           f"public import {PREFIX}.{head}ListGramProjected{name}","import Mathlib.Tactic.FinCases",
           "import Lean.Util.CollectAxioms","@[expose] public section","set_option autoImplicit false",
           "set_option warningAsError true","set_option maxRecDepth 100000","set_option maxHeartbeats 0",
           "open Matrix",f"namespace {ns}","open RoundedCrossProduct","open NormalGram.Seed0 (length)",
           f"def cols : Fin {m} → List ℤ := {rows(cols)}",
           f"def mass : Fin 21 → ℤ := ![{','.join(map(str,mass))}]",
           f"theorem cols_length : ∀ j, (cols j).length=30 := by decide +kernel",
           f"theorem cols_match (j : Fin {m}) : cols j = List.ofFn (fun i : Fin 30 => {raw_ns}.cert.toCert.numerator i j) := by",
           "  fin_cases j <;> decide +kernel",
           f"theorem raw_binding : (realMatrix (k:=30) cols {q})ᵀ = RoundedGramCertificate.realMatrix {raw_ns}.cert.toCert.numerator {q} := by",
           "  ext i j",
           f"  change ((cols j).getD i.val 0:ℝ)/({q}:ℝ) = ({raw_ns}.cert.toCert.numerator i j:ℝ)/({q}:ℝ)",
           "  rw [cols_match,List.getD_eq_getElem?_getD,List.getElem?_ofFn,dite_eq_left i.isLt]",
           "  rfl"]
        for i in range(21):
            s += [f"theorem mass{i:02} : (∑ j : Fin {m}, (errorEntry {nsleft}.rows cols {proj_ns}.cert.toCert.numerator {nsleft}.scale {i} j)^2) = mass {i} := by decide +kernel"]
        s += [f"theorem mass_binding (i : Fin 21) : (∑ j : Fin {m}, (errorEntry {nsleft}.rows cols {proj_ns}.cert.toCert.numerator {nsleft}.scale i j)^2) = mass i := by",
              "  fin_cases i"]+[f"  · exact mass{i:02}" for i in range(21)]
        s += [f"theorem mass_check : ((∑ i, mass i : ℤ):ℚ) ≤ ({rat(bound)}*({nsleft}.scale:ℚ)*{q})^2 := by decide +kernel",
              f"theorem product_bound (x : Fin {m} → ℝ) : length (({nsleft}.W0 * RoundedGramCertificate.realMatrix {raw_ns}.cert.toCert.numerator {q} - RoundedGramCertificate.realMatrix {proj_ns}.cert.toCert.numerator {q})*ᵥx) ≤ (({rat(bound)}:ℚ):ℝ)*length x := by",
              "  rw [←raw_binding]",
              f"  unfold {nsleft}.W0",
              f"  apply rounded_product_bound_rat {nsleft}.rows cols {proj_ns}.cert.toCert.numerator {nsleft}.lengths cols_length (d:={nsleft}.scale) (e:={q}) (by decide +kernel) (by decide +kernel) ({rat(bound)}:ℚ) (by norm_num) x",
              "  simp only [mass_binding]",
              f"  simpa only [← mul_assoc,Int.cast_ofNat] using mass_check",
              "#print axioms product_bound","run_cmd do",
              "  for n in [``cols_match,``raw_binding,``product_bound] do",
              "    for ax in ← Lean.collectAxioms n do",
              "      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError \"unexpected axiom {ax}\"",
              f"end {ns}",""]
        point=next(i for i,x in enumerate(s) if x.startswith("theorem product_bound"))
        data_mod=mod+"Data"
        data=s[:point]+["#print axioms mass_check","run_cmd do",
             "  for n in [``cols_match,``raw_binding,``mass_check] do",
             "    for ax in ← Lean.collectAxioms n do",
             "      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError \"unexpected axiom {ax}\"",
             f"end {ns}",""]
        f=out/(data_mod+".lean");f.write_text("\n".join(data))
        jobs.append(dict(module=PREFIX+"."+data_mod,source_sha256=sha(f.read_bytes()),theorem=ns+".mass_check"))
        proof=["module",f"public import {PREFIX}.{data_mod}","import Lean.Util.CollectAxioms",
               "@[expose] public section","set_option autoImplicit false","set_option warningAsError true",
               "open Matrix",f"namespace {ns}","open RoundedCrossProduct","open NormalGram.Seed0 (length)"]+s[point:]
        f=out/(mod+".lean");f.write_text("\n".join(proof))
        jobs.append(dict(module=PREFIX+"."+mod,source_sha256=sha(f.read_bytes()),theorem=ns+".product_bound",shape=[21,m],bounds=str(bound)))
    manifest=dict(seed=seed,base_sha256=base_sha,packet_sha256=packet_sha,scope="Exact source-bound rounded projection discrepancy; physical binding pending.",modules=jobs)
    (out/"manifest.json").write_text(json.dumps(manifest,indent=2)+"\n")
    return manifest


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for name in ("base","projected","output"):p.add_argument(name,type=Path)
    a=p.parse_args()
    print(json.dumps(emit(a.base,a.projected,a.output),indent=2))
