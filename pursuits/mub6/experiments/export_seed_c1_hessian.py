"""Generate exact quadratic source leaves and the sharpened physical consumer."""
import argparse,gzip,json,hashlib,re,math
from pathlib import Path
from fractions import Fraction as F
from export_seed_c1_tangent import mat,tensor,v,replace_def,rational,sha
from preflight_seed_c1_direct import ROW_PAIRS,weight_tables,source_frames,exact_int
from check_seed_atlas_cap_rows import ATLAS,EXPECTED_SHA256
from export_atlas_frozen_basis import SOURCE_SHA

PREFIX="QatlibOpenQuestions.OpenQuestions.MUB6."
NAMES=("QuadraticDataNumeric","QuadraticData","QuadraticResidual","TrueQuadratic")
def generate(base,bundle,basis,template,out):
    b=json.loads(gzip.decompress(base.read_bytes()));u=json.loads(gzip.decompress(bundle.read_bytes()))
    assert b["source"]==dict(atlas_sha256=EXPECTED_SHA256,basis_sha256=SOURCE_SHA,bundle_sha256=sha(bundle))
    assert sha(ATLAS)==EXPECTED_SHA256 and sha(basis)==SOURCE_SHA and b["seed"]==u["seed"]
    seed=b["seed"];a=json.loads(gzip.decompress(ATLAS.read_bytes()))["seeds"][seed]
    X,U,H,_=source_frames(a,json.loads(basis.read_bytes()),u["tangent"])
    den=b["data"]["den"];un=b["data"]["u_num"];hn=b["data"]["h_num"]
    assert un==[[exact_int(q,den) for q in row] for row in U] and hn==[[exact_int(q,den) for q in row] for row in H]
    weight,second,radius=weight_tables(u["completion"]);assert (weight,second,radius)==tuple(b["data"][k] for k in ("weight_num","second_num","radius_num"))
    absn=[]
    for i in range(30):
        a0,a1=ROW_PAIRS[i%15];du=[[un[a0*6+k][j]-un[a1*6+k][j] for j in range(4)] for k in range(6)]
        dh=[[hn[a0*6+k][j]-hn[a1*6+k][j] for j in range(16)] for k in range(6)]
        row=[]
        for j in range(16):
            first,right=divmod(j,4);q=[du[k][first]*du[k][right] for k in range(6)]
            row.append(abs(sum(second[i][k]*q[k]+weight[i][k]*dh[k][j]*den for k in range(6)))+
                2**13*sum(radius[i][k]*(abs(q[k])+abs(dh[k][j])*den) for k in range(6)))
        absn.append(row)
    scale=2**62*den**2;mass=sum(z*z for row in absn for z in row)
    rb=F(b["hessian"]["residual_bound"]);assert F(mass,scale**2)==F(b["residuals"]["hessian_residual_square"])<=rb**2
    hop=F(b["hessian"]["op"]);lower=[[F(x) for x in row] for row in b["hessian"]["lower"]];piv=[F(v) for v in b["hessian"]["pivots"]]
    hraw=u["tangent"]["normal_hessian"];assert u["tangent"]["denominator"]==2**32
    assert all(x>0 for x in piv)
    for i in range(16):
        for j in range(16):
            assert (hop**2 if i==j else 0)-sum(F(v[i]*v[j],2**64) for v in hraw)==sum(lower[i][k]*piv[k]*lower[j][k] for k in range(16))
    to=F(b["tangent"]["op"]);p=F(b["tangent"]["proposal_gap"]);pb=F(-(-p.numerator*10**6//p.denominator),10**6)
    inv=F(b["lower"]["W"]);beta=F(b["direct"]["beta"]);fb=1+F(1,10**10)
    assert fb*inv*(rb+F(7,2)*pb*(2*to+pb))+fb*hop<=beta
    assert sum(q*q for row in U for q in row)<=F(2001,1000)**2
    out.mkdir(parents=True,exist_ok=True)
    jobs=[];templates={}
    for name in NAMES:
        src=template/f"SeedAtlasSeedTwo{name}.lean";text=src.read_text();templates[src.name]=sha(src)
        text=text.replace("SeedAtlasSeedTwo",f"SeedAtlasSeed{seed:04}")
        text=re.sub(r"\bSeed2\b",f"Seed{seed}",text).replace("Record0002",f"Record{seed:04}")
        text=text.replace(f"open ExactCenterGram.Seed{seed} (rawBox)",f"open ExactCenterGram.Seed{seed}.JacobianMass (rawBox)")
        text=text.replace(f"open ExactCenterGram.Seed{seed} (physical_left physical_inverse_norm)",f"open ExactCenterGram.Seed{seed}.TangentPhysicalBridge (physical_left physical_inverse_norm)")
        text=text.replace("259/200",rational(hop)).replace("67081/40000",rational(hop**2))
        text=text.replace("205/10^6",rational(rb)).replace("(10^6)^2 ≤ 205^2",f"({rb.denominator}:ℤ)^2 ≤ {rb.numerator}^2")
        text=text.replace("*(10^6)^2 ≤ 205^2*(scale:ℝ)^2",f"*({rb.denominator}:ℝ)^2 ≤ {rb.numerator}^2*(scale:ℝ)^2")
        if name=="QuadraticResidual":
            # The two cast inequalities have distinct scalar types.
            text=text.replace(f"(∑ i, ∑ j, (absNum i j:ℝ)^2)*({rb.denominator}:ℤ)^2",f"(∑ i, ∑ j, (absNum i j:ℝ)^2)*({rb.denominator}:ℝ)^2")
        elif name=="QuadraticDataNumeric":
            text=replace_def(text,"hRaw",f"def hRaw : Matrix N (Fin 16) ℤ := {mat(hraw)}")
            text=replace_def(text,"uDen",f"def uDen : ℤ := {den}")
            text=replace_def(text,"uNumRaw",f"def uNumRaw : Fin 6 → Fin 6 → Fin 4 → ℤ := {tensor(un)}")
            text=replace_def(text,"hNumRaw",f"def hNumRaw : Fin 6 → Fin 6 → Fin 16 → ℤ := {tensor(hn)}")
            text=replace_def(text,"lower",f"def lower : Matrix (Fin 16) (Fin 16) ℚ := {mat([[rational(x) for x in row] for row in lower])}")
            text=replace_def(text,"pivots",f"def pivots : Fin 16 → ℚ := {v(rational(x) for x in piv)}")
            text=replace_def(text,"weightNum",f"def weightNum : Matrix K (Fin 6) ℤ := ExactCenterGram.Seed{seed}.JacobianMass.weightNum")
            text=replace_def(text,"secondNum",f"def secondNum : Matrix K (Fin 6) ℤ := {mat(second)}")
            text=replace_def(text,"radiusNum",f"def radiusNum : Matrix K (Fin 6) ℤ := ExactCenterGram.Seed{seed}.JacobianMass.radiusNum")
            text=replace_def(text,"absNum",f"def absNum : Matrix K (Fin 16) ℤ := {mat(absn)}")
            # Proof shape unchanged. Use row-local decisions instead of large forall reducer if necessary.
            text=text.replace("import Mathlib.Tactic.Linarith","import Mathlib.Tactic.Linarith\nimport Mathlib.Tactic.FinCases\nimport Mathlib.Algebra.BigOperators.Field")
            text=text.replace("theorem binds_residual : ∀ i j, residualCheck i j=true := by decide +kernel","theorem binds_residual : ∀ i j, residualCheck i j=true := by\n  intro i; fin_cases i <;> decide +kernel")
        elif name=="TrueQuadratic":
            text=text.replace(f"public import {PREFIX}SeedAtlasSeed{seed:04}GaugeBudget",f"public import {PREFIX}SeedAtlasSeed{seed:04}TangentSpectral")
            start=text.index(f"namespace QatlibOpenQuestions.MUB6.SeedAtlas.WholeBall.Seed{seed}")
            end=text.index(f"namespace QatlibOpenQuestions.MUB6.SeedAtlas.FirstHessian.Seed{seed}",start)
            text=text[:start]+text[end:]
            text=text.replace("1/4000",rational(pb)).replace("4002/1000",rational(2*to)).replace("2001/1000",rational(to)).replace("7/4",rational(inv))
            text=text.replace("  have b : ‖flatten (along proposalFrame p)‖", "  have b : ‖flatten (along proposalFrame p)‖")
            start=text.index("    apply (frame_directions _ _).trans",text.index("  have b : ‖flatten (along proposalFrame p)‖"))
            end=text.index("\n\nnoncomputable def proposedNormal",start)
            text=text[:start]+f"""    rw [← parameter_length p]
    exact Seed{seed:04}TangentSpectral.proposal_op _
  have tri : ‖flatten (along t p)‖ ≤ ‖flatten (along t p-along proposalFrame p)‖+‖flatten (along proposalFrame p)‖ := by
    simpa only [map_sub,sub_add_cancel] using norm_add_le
      (flatten (along t p)-flatten (along proposalFrame p)) (flatten (along proposalFrame p))
  have ab : ‖flatten (along t p)‖+‖flatten (along proposalFrame p)‖ ≤ ({rational(2*to)}+{rational(pb)}:ℝ)*‖p‖ := by
    linarith only [tri,a,b]
  apply (GenericQuadratic.quadratic_difference_norm _ (norm_weights h v hh hv) _ _).trans
  calc
    _ ≤ ((7/2:ℝ)*({rational(pb)}*‖p‖))*(({rational(2*to)}+{rational(pb)}:ℝ)*‖p‖) :=
      mul_le_mul (mul_le_mul_of_nonneg_left a (by norm_num)) ab
        (add_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (norm_nonneg _)))
    _ = _ := by ring
"""+text[end:]
            text=text.replace(f"(WholeBall.Seed{seed}.quadraticBudget.r:ℝ)",f"(SourceData.Seed{seed}.radius:ℝ)")
            text=text.replace(f"(WholeBall.Seed{seed}.quadraticBudget.beta:ℝ)",rational(beta))
            text=text.replace(f",WholeBall.Seed{seed}.quadraticBudget","").replace(f" [WholeBall.Seed{seed}.quadraticBudget]","")
            text=text.replace(f"``WholeBall.Seed{seed}.quadratic_budget_passes,","")
        elif name=="QuadraticData":
            text=text.replace("import Mathlib.Tactic.Linarith","import Mathlib.Tactic.Linarith\nimport Mathlib.Algebra.BigOperators.Field")
        f=out/f"SeedAtlasSeed{seed:04}{name}.lean";f.write_text(text);jobs.append(dict(module=PREFIX+f.stem,source_sha256=sha(f)))
    m=dict(seed=seed,base_sha256=sha(base),bundle_sha256=sha(bundle),basis_sha256=SOURCE_SHA,residual=str(rb),hessian_op=str(hop),
           beta=str(beta),tangent_gap=str(pb),templates=templates,modules=jobs)
    (out/'manifest.json').write_text(json.dumps(m,indent=2)+'\n')
    return m

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for x in ('base','bundle','basis','template','out'):p.add_argument(x,type=Path)
    a=p.parse_args();print(json.dumps(generate(a.base,a.bundle,a.basis,a.template,a.out),indent=2))
