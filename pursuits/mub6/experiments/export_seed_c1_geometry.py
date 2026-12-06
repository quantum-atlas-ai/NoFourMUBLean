"""Specialize checked positive-orientation C1 geometry templates to a released seed.

The source data comes from the SHA-pinned atlas bytes. Template identities and
generated Lean sources are retained. Floating-point trigonometric proposals are
only candidates: the generated baseMatches theorem independently checks the
dyadic values against the original checked trig traces before strictness can be
used. This exporter does not assert the new theorems have built.
"""
import argparse
from fractions import Fraction
import gzip
import hashlib
import json
import math
from pathlib import Path
import re
from check_seed_atlas_cap_rows import ATLAS, EXPECTED_SHA256, decode_dyadic

PREFIX = "QatlibOpenQuestions.OpenQuestions.MUB6."

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def q(t):
    z=decode_dyadic(t)
    return f"({z.numerator} / {z.denominator})"

def vector(xs):
    return "!["+", ".join(xs)+"]"

def matrix(rows):
    return "Matrix.of ![\n  "+",\n  ".join(map(vector,rows))+"\n]"

def horizontal_record(seeds, seed):
    if type(seed) is not int or not 0 <= seed < len(seeds):
        raise ValueError("invalid original seed index")
    d = seeds[seed]
    if type(d["o"]) is not int or d["o"] != 1 or d.get("gauge") != "hor":
        raise ValueError("positive-orientation horizontal seed required")
    # The upstream box fallback starts with k subdivisions along each of four axes.
    if type(d["k"]) is not int or not 1 <= d["k"] <= 64:
        raise ValueError("unexpected initial grid subdivision count")
    if tuple(len(d[key]) for key in ("theta0", "Mth", "P", "U")) != (4, 16, 36, 144):
        raise ValueError("unexpected released dimensions")
    return d

def generate(seed, template, out, center_batch="Batch0002to0004", germ_batch="SeedAtlasGermBatch0002to0004"):
    if sha(ATLAS)!=EXPECTED_SHA256:
        raise ValueError("unexpected released atlas")
    d=horizontal_record(json.loads(gzip.decompress(ATLAS.read_bytes()))["seeds"], seed)
    out.mkdir(parents=True,exist_ok=True)
    names=("SourceData","CenterGauge","Strict")
    modules=[];templates={}
    for name in names:
        path=template/f"SeedAtlasSeedTwo{name}.lean"
        text=path.read_text()
        templates[path.name]=sha(path)
        text=text.replace("SeedAtlasSeedTwo",f"SeedAtlasSeed{seed:04}")
        text=text.replace("CenterAtlasBatch.Batch0002to0004",f"CenterAtlasBatch.{center_batch}")
        text=text.replace("SeedAtlasGermBatch0002to0004",germ_batch)
        text=re.sub(r"\bSeed2\b",f"Seed{seed}",text).replace("Record0002",f"Record{seed:04}").replace("Seed 2",f"Seed {seed}").replace("index 2, positive",f"index {seed}, positive")
        text=text.replace(f"public import {PREFIX}SeedAtlasSeed{seed:04}C1Numeric",
            f"public import {PREFIX}SeedAtlasSeed{seed:04}NumericGram\npublic import {PREFIX}SeedAtlasSeed{seed:04}NumericCompletion\npublic import {PREFIX}SeedAtlasSeed{seed:04}NumericStoredJacobian")
        if name=="SourceData":
            start=text.index("def theta :")
            end=text.index("theorem theta_matches",start)
            src="def theta : Fin 4 → ℚ := "+vector(list(map(q,d["theta0"])))+"\n"
            src+="def frame : Matrix (Fin 4) (Fin 4) ℚ := "+matrix([[q(z) for z in d["Mth"][4*i:4*i+4]] for i in range(4)])+"\n"
            src+="def storedPhase : Matrix (Fin 6) (Fin 6) ℚ := "+matrix([[q(z) for z in d["P"][6*i:6*i+6]] for i in range(6)])+"\n"
            src+="def storedU : Fin 4 → Matrix (Fin 6) (Fin 6) ℚ := ![\n  "+",\n  ".join(matrix([[q(d["U"][4*(6*i+j)+k]) for j in range(6)] for i in range(6)]) for k in range(4))+"\n]\n"
            src+="def radius : ℚ := "+q(d["r"])+"\ndef budget : ℚ := "+q(d["n"])+"\n"
            text=text[:start]+src+text[end:]
        elif name=="Strict":
            angles=[float.fromhex(v) for v in d["theta0"]]
            for field,f in (("baseC",math.cos),("baseS",math.sin)):
                v=vector([str(round(f(a)*2**40)) for a in angles])
                text,n=re.subn(rf"def {field} \(i : I\) : ℚ := \(!\[[^\]]+\] i : ℚ\)/1099511627776",
                    f"def {field} (i : I) : ℚ := ({v} i : ℚ)/1099511627776",text)
                if n!=1: raise ValueError("unexpected strictness template")
        p=out/f"SeedAtlasSeed{seed:04}{name}.lean";p.write_text(text)
        modules.append(dict(module=PREFIX+p.stem,source_sha256=sha(p)))
    r=dict(seed=seed,atlas_sha256=EXPECTED_SHA256,center_batch=center_batch,germ_batch=germ_batch,templates=templates,modules=modules)
    (out/"geometry-manifest.json").write_text(json.dumps(r,indent=2)+"\n")
    return r

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("template",type=Path); p.add_argument("output",type=Path)
    p.add_argument("--seed",type=int,required=True)
    p.add_argument("--center-batch",default="Batch0002to0004")
    p.add_argument("--germ-batch",default="SeedAtlasGermBatch0002to0004")
    a=p.parse_args()
    print(json.dumps(generate(a.seed,a.template,a.output,a.center_batch,a.germ_batch),indent=2))
