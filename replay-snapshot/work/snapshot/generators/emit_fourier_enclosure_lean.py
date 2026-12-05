"""Emit kernel-checkable original Fourier phase enclosures and their source indices."""
import argparse
from fractions import Fraction
import gzip
import hashlib
import json
from pathlib import Path
from check_atlas_tangent_norms import read_atlas, scaled_integers
from check_seed_atlas_cap_rows import decode_dyadic

PREFIX="QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures"
EXPECTED="75655073e5d32002e04da1d793dccc5d638cb9354411a0aa34762d654feebb01"


def vec(items): return "!["+", ".join(str(v) for v in items)+"]"
def mat(rows): return "!["+",\n    ".join(vec(r) for r in rows)+"]"
def grid(flat): return [flat[j:j+6] for j in range(0,36,6)]
def qlit(q):
    return str(q.numerator) if q.denominator==1 else f"({q.numerator}/{q.denominator})"


def equiv(p):
    assert sorted(p)==list(range(6))
    return f"{{ toFun := {vec(p)}, invFun := {vec(p.index(j) for j in range(6))}, left_inv := by decide +kernel, right_inv := by decide +kernel }}"


def write(target,name,imports,lines):
    target.mkdir(parents=True,exist_ok=True)
    body=["module","",*["public import "+i for i in imports],"import Lean.Util.CollectAxioms","",
        "/-! Certified subset of original seed phase enclosures in the Fourier neighborhood.",
        "oq_supports: mub6","-/","@[expose] public section","set_option autoImplicit false",
        "set_option warningAsError true","set_option maxRecDepth 32000","set_option maxHeartbeats 0",
        "namespace QatlibOpenQuestions.MUB6.FourierSeedReuse."+name,"",*lines,
        "end QatlibOpenQuestions.MUB6.FourierSeedReuse."+name,""]
    (target/(name+".lean")).write_text("\n".join(body))


def generate(target,records,bounds):
    raw=gzip.decompress(records.read_bytes())
    assert hashlib.sha256(raw).hexdigest()==EXPECTED
    data=json.loads(raw);seeds=read_atlas();bs=json.loads(gzip.decompress(bounds.read_bytes()))['bounds']
    assert len(data)==97 and len(bs)==len(seeds)==2775
    groups=[]
    for start in range(0,len(data),4):
        group=f"Group{start//4:02}";groups.append(group);packed=[];lines=[]
        for row in data[start:start+4]:
            i=row['index'];s=seeds[i];name=f'seed{i}'
            den,u,t,lam=scaled_integers(s,bs[i])
            U=vec(vec(vec(v) for v in side) for side in grid(u))
            cap=Fraction(7,40)-decode_dyadic(s['n'])-decode_dyadic(s['r'])*Fraction(lam,den)
            assert cap==Fraction(row['budget']) and all(Fraction(row[k])<=cap**2 for k in ('center_square_lo','center_square_hi'))
            lines += [f"def {name} : Witness where",
                "  phases := "+mat(grid(list(map(lambda x:qlit(decode_dyadic(x)),s['P'])))),
                f"  frame := ⟨{den}, {U}, {t}, {lam}⟩",f"  radius := {qlit(decode_dyadic(s['r']))}",
                f"  normal := {qlit(decode_dyadic(s['n']))}", "  rows := "+equiv(row['rows']),
                "  cols := "+equiv(row['columns']),"  wind := "+mat(grid(row['winding'])),"",
                f"theorem {name}_checked : {name}.check = true := by decide +kernel",""]
            packed.append(f"({i},⟨{name},{name}_checked⟩)")
        lines+=["def records : List (Fin 2775 × {s : Witness // s.check = true}) := ["+",".join(packed)+"]","",
                "#print axioms "+name+"_checked",""]
        write(target,group,["QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedReuse"],lines)
    lines=["def records : List (Fin 2775 × {s : Witness // s.check = true}) := ["+
        ",".join(g+".records" for g in groups)+"].flatten",
        "theorem identifiers : records.map Prod.fst = ["+",".join(str(w['index']) for w in data)+"] := by decide +kernel",
        "theorem count : records.length = 97 := by decide +kernel","",
        "theorem centers (row : Fin records.length) :",
        "    (∑ p : Index, (centered (records.get row).2.val.offset p.1 p.2)^2) ≤ ((records.get row).2.val.budget:ℝ)^2 :=",
        "  center_bound _ (records.get row).2.property","","#print axioms centers","run_cmd do",
        "  for ax in ← Lean.collectAxioms ``centers do",
        '    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"',""]
    write(target,'Whole',[PREFIX+'.'+g for g in groups],lines)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);p.add_argument('witnesses',type=Path);p.add_argument('bounds',type=Path)
    args=p.parse_args();generate(args.output,args.witnesses,args.bounds)
