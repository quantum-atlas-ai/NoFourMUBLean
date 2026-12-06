"""Round an exact Gram lower-factor proposal and bind it to checked source reference."""

import argparse, gzip, hashlib, json, math
from fractions import Fraction as F
from pathlib import Path
import re
from preflight_seed_c1_direct import gram, ldl

PREFIX="QatlibOpenQuestions.OpenQuestions.MUB6."


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def generate(base,bundle,template,out):
    b=json.loads(gzip.decompress(base.read_bytes()));u=json.loads(gzip.decompress(bundle.read_bytes()))
    assert b["source"]["bundle_sha256"]==sha(bundle) and b["seed"]==u["seed"]
    seed=b["seed"];mu=F(b["lower"]["mu"]);s=mu+F(1,400)
    R=u["gram"]["reference_scaled_4096"]
    G=gram([[F(v,4096) for v in row] for row in R])
    d=ldl([[G[i][j]-(s*s if i==j else 0) for j in range(21)] for i in range(21)])
    scale=2**20
    L=[[round(float(d["lower"][i][j])*math.sqrt(float(d["pivots"][j]))*scale) for j in range(21)] for i in range(21)]
    defect=F(1,100000)
    assert mu*mu+21*defect<=s*s
    assert all(abs(G[i][j]-(s*s if i==j else 0)-sum(F(L[i][k]*L[j][k],scale**2) for k in range(21)))<=defect for i in range(21) for j in range(21))
    text=template.read_text().replace("import Mathlib.Tactic.NormNum", "import Mathlib.Tactic.NormNum\nimport Mathlib.Algebra.BigOperators.Field")
    text=text.replace("SeedAtlasSeedTwoDirectBoxData",f"SeedAtlasSeed{seed:04}JacobianMassData")
    text=re.sub(r"\bSeed2\b",f"Seed{seed}",text).replace(".DirectBox (refNum ref_binding)",".JacobianMass (refNum ref_binding)")
    start=text.index("def factorInt");end=text.index("def factorScale",start)
    tab="def factorInt : Matrix N N ℤ := Matrix.of ![\n  "+",\n  ".join("!["+", ".join(map(str,r))+"]" for r in L)+"\n]\n"
    text=text[:start]+tab+text[end:]
    # Only change mathematical constants after the factor table; no broad
    # substitutions in the integer coefficient data.
    start=text.index("def factorScale");head,body=text[:start],text[start:]
    body=re.sub(r"\b1600\b",str(s.denominator**2),body)
    body=re.sub(r"\b961\b",str(s.numerator**2),body)
    body=body.replace("31/40",f"{s.numerator}/{s.denominator}").replace("77/100",f"{mu.numerator}/{mu.denominator}")
    text=head+body
    out.mkdir(parents=True,exist_ok=True)
    f=out/f"SeedAtlasSeed{seed:04}ReferenceLowerDefect.lean";f.write_text(text)
    m=dict(seed=seed,base_sha256=sha(base),bundle_sha256=sha(bundle),template_sha256=sha(template),
        lower=str(mu),factor_shift=str(s),defect=str(defect),modules=[dict(module=PREFIX+f.stem,source_sha256=sha(f))])
    (out/"lower-defect-manifest.json").write_text(json.dumps(m,indent=2)+"\n")
    return m

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for x in ('base','bundle','template','out'):p.add_argument(x,type=Path)
    a=p.parse_args();print(json.dumps(generate(a.base,a.bundle,a.template,a.out),indent=2))
