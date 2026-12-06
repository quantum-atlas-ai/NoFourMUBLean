"""Generate Seed3's sharpened true unit-direction third/fourth/fifth bounds.

The physical projected coefficients must already have been checked.  This
script only creates a Lean candidate; no kernel receipt is implied.
"""
import argparse,gzip,json
from pathlib import Path
from fractions import Fraction as F
from export_seed_c1_tangent import sha,rational

def generate(base,packet,template,out):
    b=json.loads(gzip.decompress(base.read_bytes()));p=json.loads(gzip.decompress(packet.read_bytes()))
    assert b['seed']==p['seed']==3 and p['source']['base_sha256']==sha(base)
    w=F(b['lower']['W']);a=F(p['direct']['u']);beta=F(p['direct']['beta'])
    a0=F(b['tangent']['op']);da=F(97,500000);hop=F(b['hessian']['op'])
    fb=F(p['direct']['x']);db=fb*w*(F(b['hessian']['residual_bound'])+F(7,2)*da*(2*a0+da));b0=fb*hop
    def prop(k):
        r=p[k]
        return F(r['projected']['bound'])+F(r['round_error'])+w*F(r['raw_error'])+F(p['left']['W_error'])*F(r['raw_bound'])
    t3=F(p['direct']['t3']);t4=F(p['direct']['t4']);l5=F(p['direct']['l5'])
    assert prop('third')+w*(F(21,2)*(da*beta+a0*db)+5*da*(a*a+a0*a+a0*a0))<=t3
    assert prop('fourth')+w*(7*da*(a**3+a*a*a0+a*a0*a0+a0**3)+F(21,2)*db*(beta+b0)+30*(da*(a+a0)*beta+a0*a0*db))<=t4
    t=F(10001,100000);speed=F(1141,1000)
    assert a+t*beta<=speed
    hi,mid,lo=10*w,7*w,5*w
    assert w*w*96<=hi*hi and w*w*48<=mid*mid and w*w*24<=lo*lo
    assert 10*mid*speed**3*beta+hi*speed**5+15*lo*beta**2*speed<=l5
    def r(x):return f"({rational(x)})"
    f=template/'SeedAtlasSeedTwoUnitJets.lean'
    s=f.read_text().replace('SeedAtlasSeedTwo','SeedAtlasSeed0003').replace('SeedTwoTangentSpectral','Seed0003TangentSpectral').replace('Seed2','Seed3').replace('Record0002','Record0003')
    s=s.replace('public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeed0003RawCubicLine',
        'public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeed0003RawThirdLine\npublic import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeed0003RawFourthLine')
    s=s.replace('public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeed0003PhysicalInverseStrong','public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasGenericQuarticVariation')
    s=s.replace('open ExactCenterGram.Seed3 (physical_inverse_norm_strong)','open ExactCenterGram.Seed3.TangentPhysicalBridge (physical_inverse_norm)')
    s=s.replace('physical_inverse_norm_strong','physical_inverse_norm').replace('Seed3.CubicData','Seed3.RawThird')
    s=s.replace('(7/5)',r(w)).replace('1302/1000',rational(beta)).replace('259/200',rational(hop)).replace('242/10^6',rational(da)).replace('47/10',rational(t3))
    # source proposal now already includes the actual physical left inverse.
    s=s.replace('proposal_cubic_bound (actualH h v) W (all_entries _ _ hh hv)\n    (physical_inverse_norm _ _ hh hv) p','proposal_cubic_bound (actualH h v) (all_entries _ _ hh hv) p')
    z=s.index('/-- The uniform high derivatives');end=s.index('#print axioms',z)
    fifth=(template/'SeedAtlasGenericHigherJetsStrong.lean').read_text()
    start=fifth.index('theorem strong_fifth_on_interval');stop=fifth.index('#print axioms',start)
    fifth=fifth[start:stop].strip().replace('strong_fifth_on_interval','fifth_on_interval')
    fifth=fifth.replace('(7/5:ℝ)',f'({rational(w)}:ℝ)').replace('(7/5)',r(w)).replace('1302/1000',rational(beta)).replace('1132/1000',rational(speed)).replace('450',rational(l5))
    # Fixed coefficients are already certified via order inequalities.
    fifth=fifth.replace('S S [S,S,S] 14','S S [S,S,S] '+r(hi)).replace('S S [S,B] 10','S S [S,B] '+r(mid)).replace('B B [S] 7','B B [S] '+r(lo))
    fifth=fifth.replace('10*(10*','10*('+r(mid)+'*').replace('14*',r(hi)+'*').replace('15*(7*','15*('+r(lo)+'*')
    # Generic theorem uses the private rotate_bound and triangle lemmas in its
    # own file; make local versions here and open the same namespaces.
    helpers="""open HigherJets GramVariation StoredJacobian ProjectedPredictor
private theorem local_rotate_bound (z : Coefficients) (hz : ∀ i k, ‖z i k‖≤1) (i : P) (k : Fin 6) :
    ‖rotate z i k‖≤1 := by simpa [rotate,norm_mul] using hz i k
private theorem local_three_add_sub {E : Type*} [NormedAddCommGroup E] (a b c : E) :
    ‖a+b-c‖≤‖a‖+‖b‖+‖c‖ :=
  (norm_sub_le _ _).trans (add_le_add (norm_add_le a b) (le_refl ‖c‖))
"""
    fifth=fifth.replace('rotate_bound','local_rotate_bound').replace('three_add_sub','local_three_add_sub')
    # avoid conflicts with local direction/curvature binders
    fifth=fifth.replace('theorem fifth_on_interval','private theorem fifth_on_interval')
    s=s[:z]+helpers+'\n'+fifth+f"""

theorem fourth_fifth (h v : Space)
    (hh : h∈closedBall (rationalPoint horizontalCenter) horizontal.ε)
    (hv : v∈closedBall (rationalPoint verticalCenter) vertical.ε)
    (flat : ∀ i k, ‖actualH h v i k‖=1) (p : Parameters) (unit : ‖p‖=1) :
    let W := canonicalLeft (normalJac (actualH h v))
    let z := centerWeights (actualH h v)
    ‖projected W z (delta (A h v p)) (delta (B h v p)) 4 0‖ ≤ {r(t4)} ∧
    ∀ t∈Set.Icc 0 (10001/100000:ℝ), ‖projected W z (delta (A h v p)) (delta (B h v p)) 5 t‖ ≤ {r(l5)} := by
  intro W z
  have weights : ∀ i k, ‖z i k‖≤1 := by intro i k; simp [z,centerWeights,flat]
  have sa := tangent_size _ _ hh hv p
  have sb := quadratic_size _ _ hh hv p
  have da := tangent_gap _ _ hh hv p
  have db := quadratic_gap _ _ hh hv p
  rw [unit,mul_one] at sa da
  rw [unit,one_pow,mul_one] at sb db
  have a0 : ‖flatten (direction p)‖≤{r(a0)} := by
    rw [direction,along,phaseOf_length]
    have good := Seed0003TangentSpectral.proposal_op (fun j=>p j)
    rw [parameter_length,unit,mul_one] at good
    exact good
  have b0 : ‖flatten (curvature p)‖≤(frameBound:ℝ)*{r(hop)} := by
    rw [←proposal_quadratic_eq]
    have good := HessianTensorTransport.norm_of_spectral proposal _ proposal_op p
    rw [unit,one_pow,mul_one] at good
    exact good
  have var := GenericQuarticVariation.fourth_direction_error W z (A h v p) (B h v p)
    (direction p) (curvature p) {r(w)} {r(a)} {r(beta)} {r(a0)} ((frameBound:ℝ)*{r(hop)})
    {r(da)} (quadraticError:ℝ) (by norm_num)
    (physical_inverse_norm _ _ hh hv) weights sa sb a0 b0 da db
  have cand := RawFourth.proposal_fourth_bound (actualH h v) (all_entries _ _ hh hv) p
  rw [unit,one_pow,mul_one] at cand
  change ‖projected W z (delta (direction p)) (delta (curvature p)) 4 0‖ ≤ _ at cand
  refine ⟨?_, fun t ht => fifth_on_interval W (physical_inverse_norm _ _ hh hv) z weights _ _ sa sb t ht⟩
  let actual := projected W z (delta (A h v p)) (delta (B h v p)) 4 0
  let proposed := projected W z (delta (direction p)) (delta (curvature p)) 4 0
  have tri : ‖actual‖≤‖actual-proposed‖+‖proposed‖ := by
    simpa only [sub_add_cancel] using norm_add_le (actual-proposed) proposed
  exact (tri.trans (add_le_add var cand)).trans (by norm_num [quadraticError,frameBound])

"""+s[end:]
    s=s.replace('import Mathlib.Tactic.NormNum','import Mathlib.Tactic.NormNum\nimport Mathlib.Tactic.GCongr')
    out.mkdir(parents=True,exist_ok=True);dst=out/'SeedAtlasSeed0003UnitJets.lean';dst.write_text(s)
    return dict(module='QatlibOpenQuestions.OpenQuestions.MUB6.'+dst.stem,source_sha256=sha(dst),base_sha256=sha(base),projected_sha256=sha(packet),t3=str(t3),t4=str(t4),l5=str(l5))

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    for x in ('base','packet','template','out'):ap.add_argument(x,type=Path)
    a=ap.parse_args();print(json.dumps(generate(a.base,a.packet,a.template,a.out),indent=2))
