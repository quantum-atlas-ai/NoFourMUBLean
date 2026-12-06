"""Specialize checked tangent arithmetic and physical consumers to a pinned seed.

This emits the same exact source matrix identities as the Seed2 replay, with the
actual candidate integers and rounded bounds from a verified per-seed packet.
No candidate is marked proved until Lean verifies all modules.
"""
import argparse,gzip,hashlib,json,math,re
from fractions import Fraction as F
from pathlib import Path
from preflight_seed_c1_direct import source_frames, weight_tables, ROW_PAIRS, exact_int
from check_seed_atlas_cap_rows import ATLAS, EXPECTED_SHA256
from export_atlas_frozen_basis import SOURCE_SHA

PREFIX="QatlibOpenQuestions.OpenQuestions.MUB6."
ROOT="QatlibOpenQuestions.MUB6.SeedAtlas."
NAMES=("TangentData","TangentResidual","TangentGap","TangentBinding","TangentResidualGap",
       "TangentBoxProof","TangentProposalError","TangentStoredGap","TangentErrors","Tangent","TangentSpectral")
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def rational(x):
    x=F(x);return f"({x.numerator}/{x.denominator})"
def v(xs):return "!["+", ".join(map(str,xs))+"]"
def mat(a):return "Matrix.of ![\n  "+",\n  ".join(v(r) for r in a)+"\n]"
def tensor(a):return "![\n  "+",\n  ".join(v(v(r) for r in a[6*i:6*i+6]) for i in range(6))+"\n]"
def replace_def(text,name,new):
    a=text.index("def "+name+" ");p=re.search(r"\n(?:def |theorem |private theorem |noncomputable def |end )",text[a+4:])
    if not p: raise ValueError("cannot find end of "+name)
    z=a+4+p.start()
    return text[:a]+new+"\n"+text[z:]

def generate(base,bundle,basis,template,out):
    b=json.loads(gzip.decompress(base.read_bytes()));u=json.loads(gzip.decompress(bundle.read_bytes()))
    assert b["source"]==dict(atlas_sha256=EXPECTED_SHA256,basis_sha256=SOURCE_SHA,bundle_sha256=sha(bundle))
    assert sha(ATLAS)==EXPECTED_SHA256 and sha(basis)==SOURCE_SHA and b["seed"]==u["seed"]
    seed=b["seed"];a=json.loads(gzip.decompress(ATLAS.read_bytes()))["seeds"][seed]
    bas=json.loads(basis.read_bytes());X,U,*_=source_frames(a,bas,u["tangent"])
    w,_,r=weight_tables(u["completion"]);den=b["data"]["den"];un=b["data"]["u_num"]
    assert un==[[exact_int(q,den) for q in row] for row in U] and w==b["data"]["weight_num"] and r==b["data"]["radius_num"]
    M=[F.from_float(float.fromhex(q)) for q in a["Mth"]];md=max(q.denominator for q in M)
    assert den%(36*md)==0
    mn=[[exact_int(M[4*i+j],md) for j in range(4)]for i in range(4)]
    z=u["tangent"]["normal_tangent"];assert u["tangent"]["denominator"]==2**32
    tn=[]
    for i in range(30):
        a0,a1=ROW_PAIRS[i%15]
        tn.append([abs(sum(w[i][k]*(un[a0*6+k][j]-un[a1*6+k][j]) for k in range(6)))+
            2**13*sum(r[i][k]*abs(un[a0*6+k][j]-un[a1*6+k][j]) for k in range(6)) for j in range(4)])
    rbound=F(b["tangent"]["residual_bound"])
    assert F(sum(x*x for row in tn for x in row),(2**62*den)**2)==F(b["residuals"]["tangent_residual_square"])
    assert sum(x*x for row in tn for x in row)*rbound.denominator**2 <=rbound.numerator**2*(2**62*den)**2
    stored=[F.from_float(float.fromhex(q)) for q in a["U"]]
    gd=math.lcm(den,*[q.denominator for q in stored]);gf=gd//den
    sn=[[exact_int(stored[4*i+j],gd) for j in range(4)] for i in range(36)]
    gap=F(1,2**28)
    assert F(sum((un[i][j]*gf-sn[i][j])**2 for i in range(36) for j in range(4)),gd**2)==F(b["residuals"]["stored_tangent_gap_square"])<=gap**2
    inv=F(b["lower"]["W"]);proposal=F(b["tangent"]["proposal_gap"])
    pb=F(-(-proposal.numerator*10**6//proposal.denominator),10**6)
    final_gap=F(b["direct"]["gapU"])
    assert pb+gap<=final_gap
    op=F(b["tangent"]["op"]);gnum=[[sum(row[i]*row[j] for row in un) for j in range(4)] for i in range(4)]
    lower=[[F(x) for x in row] for row in b["tangent"]["lower"]];piv=[F(x) for x in b["tangent"]["pivots"]]
    assert all(x>0 for x in piv)
    assert all((op**2 if i==j else 0)-F(gnum[i][j],den**2)==sum(lower[i][k]*piv[k]*lower[j][k] for k in range(4))
        for i in range(4) for j in range(4))
    out.mkdir(parents=True,exist_ok=True)
    jobs=[];templates={}
    for name in NAMES:
        file=template/f"SeedAtlasSeedTwo{name}.lean";text=file.read_text();templates[file.name]=sha(file)
        text=text.replace("SeedAtlasSeedTwo",f"SeedAtlasSeed{seed:04}").replace("SeedTwoTangentSpectral",f"Seed{seed:04}TangentSpectral")
        text=re.sub(r"\bSeed2\b",f"Seed{seed}",text).replace("Record0002",f"Record{seed:04}")
        text=text.replace(f"public import {PREFIX}SeedAtlasSeed{seed:04}PhysicalInverse",
                          f"public import {PREFIX}SeedAtlasSeed{seed:04}TangentPhysicalBridge")
        text=text.replace(f"public import {PREFIX}SeedAtlasSeed{seed:04}GaugeBudget\n","")
        text=text.replace(f"open ExactCenterGram.Seed{seed} (physical_left physical_inverse_norm)",
                          f"open ExactCenterGram.Seed{seed}.TangentPhysicalBridge (physical_left physical_inverse_norm)")
        text=text.replace(f"ExactCenterGram.Seed{seed}.rawBox",f"ExactCenterGram.Seed{seed}.JacobianMass.rawBox")
        text=text.replace("69/500000",rational(rbound)).replace("242/10^6",rational(pb)).replace("7/4",rational(inv))
        if name=="TangentData":
            text=replace_def(text,"zRaw",f"def zRaw : Matrix NormalBasis.I Param ℤ := {mat(z)}")
            text=replace_def(text,"proposalRaw",f"def proposalRaw : Fin 6 → Fin 6 → Param → ℚ := {tensor([[rational(q) for q in row] for row in U])}")
            text=replace_def(text,"iDen",f"def iDen : ℤ := {den}")
            text=replace_def(text,"mDen",f"def mDen : ℤ := {md}")
            text=replace_def(text,"vFactor",f"def vFactor : ℤ := {den//(36*md)}")
            text=replace_def(text,"mNum",f"def mNum : Matrix Param Param ℤ := {mat(mn)}")
            text=replace_def(text,"uNumRaw",f"def uNumRaw : Fin 6 → Fin 6 → Param → ℤ := {tensor(un)}")
            text=replace_def(text,"tWeight",f"def tWeight : Matrix K (Fin 6) ℤ := ExactCenterGram.Seed{seed}.JacobianMass.weightNum")
            text=replace_def(text,"tRadius",f"def tRadius : Matrix K (Fin 6) ℤ := ExactCenterGram.Seed{seed}.JacobianMass.radiusNum")
            text=replace_def(text,"tResNum",f"def tResNum : Matrix K Param ℤ := {mat(tn)}")
            text=text.replace(":= by decide +kernel\n\ntheorem tRes_check",f":= ExactCenterGram.Seed{seed}.JacobianMass.source_raw_binding\n\ntheorem tRes_check")
            text=text.replace("*(500000:ℤ)^2 ≤ 69^2*tScale^2",f"*({rbound.denominator}:ℤ)^2 ≤ {rbound.numerator}^2*tScale^2")
        elif name=="TangentResidual":
            text=text.replace("*(500000:ℚ)^2 ≤ 69^2*(tScale:ℚ)^2",f"*({rbound.denominator}:ℚ)^2 ≤ {rbound.numerator}^2*(tScale:ℚ)^2")
        elif name=="TangentGap":
            text=replace_def(text,"gapDen",f"def gapDen : ℤ := {gd}")
            text=replace_def(text,"gapFactor",f"def gapFactor : ℤ := {gf}")
            text=replace_def(text,"storedNumRaw",f"def storedNumRaw : Fin 6 → Fin 6 → Param → ℤ := {tensor(sn)}")
        elif name=="TangentBoxProof":
            start=text.index("  exact GenericTangent.use_proposal_error")
            end=text.index("\n\n#print",start)
            text=text[:start]+f"""  rw [proposal_binding]
  have r := residual_gap H box
  rw [proposal_binding] at r
  have h := GenericTangent.proposal_error H (lift SourceData.Seed{seed}.frame) normalCorrection
    (canonicalLeft (normalJac H)) left {rational(inv)} {rational(rbound)} (by norm_num) op r
  exact h.trans (by norm_num [frameBound])
"""+text[end:]
        elif name=="Tangent":
            text=text.replace(f"(WholeBall.Seed{seed}.gaugeBudget.r:ℝ)",f"(SourceData.Seed{seed}.radius:ℝ)")
            text=text.replace(f"(WholeBall.Seed{seed}.gaugeBudget.gapU:ℝ)",rational(final_gap))
            text=re.sub(r"  have g : .*\n  rw \[g\]\n","",text)
        elif name=="TangentSpectral":
            text=replace_def(text,"den",f"def den : ℤ := {den}")
            text=replace_def(text,"raw",f"def raw : Fin 6 → Fin 6 → Param → ℤ := {tensor(un)}")
            text=replace_def(text,"gramNum",f"def gramNum : Matrix Param Param ℤ := {mat(gnum)}")
            text=replace_def(text,"lower",f"def lower : Matrix Param Param ℚ := {mat([[rational(q) for q in row] for row in lower])}")
            text=replace_def(text,"pivots",f"def pivots : Param → ℚ := {v(rational(q) for q in piv)}")
            text=text.replace("1000002000001/1000000000000",rational(op**2)).replace("1000001/1000000",rational(op))
        # General per-seed gap; replace occurrences of the prior seed's final tangent budget.
        if final_gap != F(1,4000):text=text.replace("1/4000",rational(final_gap))
        f=out/f"SeedAtlasSeed{seed:04}{name}.lean";f.write_text(text);jobs.append(dict(module=PREFIX+f.stem,source_sha256=sha(f)))
    m=dict(seed=seed,base_sha256=sha(base),bundle_sha256=sha(bundle),basis_sha256=SOURCE_SHA,
           residual=str(rbound),proposal=str(pb),gap=str(final_gap),templates=templates,modules=jobs)
    (out/'manifest.json').write_text(json.dumps(m,indent=2)+'\n')
    return m

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for x in ("base","bundle","basis","template","out"):p.add_argument(x,type=Path)
    a=p.parse_args();print(json.dumps(generate(a.base,a.bundle,a.basis,a.template,a.out),indent=2))
