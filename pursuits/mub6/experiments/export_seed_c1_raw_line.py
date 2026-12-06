"""Bind exact ordered coefficient matrices to physical third/fourth jet on a line."""
import argparse,gzip,json
from pathlib import Path
from fractions import Fraction as F
from export_seed_c1_tangent import rational,sha
from export_seed_c1_raw_jets import PREFIX,ROOT

def generate(base,packet,template,out,kind):
    b=json.loads(gzip.decompress(base.read_bytes()));p=json.loads(gzip.decompress(packet.read_bytes()))
    assert p["source"]["base_sha256"]==sha(base) and b["seed"]==p["seed"]
    seed=b["seed"];stage="Third" if kind==3 else "Fourth";d=p[stage.lower()]
    total=F(d["projected"]["bound"])+F(d["round_error"])+F(b["lower"]["W"])*F(d["raw_error"])+F(p["left"]["W_error"])*F(d["raw_bound"])
    stem=f"SeedAtlasSeed{seed:04}Raw{stage}";ns=f"{ROOT}FirstHessian.Seed{seed}.Raw{stage}"
    s=template.read_text()
    s=s.replace("SeedAtlasSeedTwoRawCubicBound",stem+"Bound").replace("Seed2",f"Seed{seed}").replace(".CubicData",f".Raw{stage}").replace("cubicScale","coefficientScale")
    # Include canonical left definition from the actual physical inverse dependency.
    s=s.replace("open NormalGram.Seed0 (length)", "open NormalGram.Seed0 (length canonicalLeft)")
    if "canonicalLeft" not in s.split("noncomputable def direction")[0]:
        s=s.replace("noncomputable def direction","open NormalGram.Seed0 (canonicalLeft)\n\nnoncomputable def direction",1)
    if kind==3:
        s=s.replace("theorem raw_entry (m",'''private theorem cube_indices (a b c : Fin 4) :
    i1 (order (a,(b,c)))=a ∧ i2 (order (a,(b,c)))=b ∧ i3 (order (a,(b,c)))=c := by
  simp [i1,i2,i3]

theorem raw_entry (m''')
        a=s.index("theorem proposal_cubic_bound");z=s.index("#print axioms",a)
        s=s[:a]+f"""theorem proposal_cubic_bound (m : H6)
    (box : ∀ i j, (centerBox (1/2^18) i j).Mem (m i j)) (p : Parameters) :
    ‖cubic (canonicalLeft (ExactCenterGram.normalJac m)) (centerWeights m) (direction p) (curvature p)‖ ≤
      ({rational(total)}:ℝ)*‖p‖^3 := by
  rw [cubic,two,three,←map_smul,←map_neg,←map_sub,norm_project,packed_line,Matrix.mulVec_mulVec]
  have t := physical_projected_operator m box (fun j => cube p j)
  have e : length (fun j => cube p j) = ‖p‖^3 := by
    change Real.sqrt (∑ j, (cube p j)^2) = _
    rw [←EuclideanSpace.real_norm_sq_eq,Real.sqrt_sq (norm_nonneg _),CubicDirections.cube_norm]
  rw [e] at t
  simpa only [Rat.cast_div,Rat.cast_ofNat] using t

"""+s[z:]
    else:
        s=s.replace("open CubicDirections (order cube velocity acceleration)","open CubicDirections (velocity acceleration)\nopen QuarticDirections (order quart)\nopen ProjectedPredictor (projected)")
        a=s.index("theorem raw_entry");z=s.index("private theorem velocity_eq",a)
        s=s[:a]+"""private theorem quart_indices (a b c d : Fin 4) :
    i1 (order (a,(b,(c,d))))=a ∧ i2 (order (a,(b,(c,d))))=b ∧
      i3 (order (a,(b,(c,d))))=c ∧ i4 (order (a,(b,(c,d))))=d := by
  simp [i1,i2,i3,i4]

theorem raw_entry (m : H6) (i : K) (a b c d : Fin 4) :
    rawCoeff m i (order (a,(b,(c,d)))) = ∑ k,
      (secondWeight m i k*(-uPhysical i k a*uPhysical i k b*uPhysical i k c*uPhysical i k d+
        hPhysical i k a b*hPhysical i k c d+hPhysical i k a c*hPhysical i k b d+
        hPhysical i k a d*hPhysical i k b c)-
      weighted m i k*(hPhysical i k a b*uPhysical i k c*uPhysical i k d+
        hPhysical i k a c*uPhysical i k b*uPhysical i k d+
        hPhysical i k a d*uPhysical i k b*uPhysical i k c+
        hPhysical i k b c*uPhysical i k a*uPhysical i k d+
        hPhysical i k b d*uPhysical i k a*uPhysical i k c+
        hPhysical i k c d*uPhysical i k a*uPhysical i k b)) := by
  have e := quart_indices a b c d
  change scaledCoeff m i (order (a,(b,(c,d))))/(coefficientScale:ℝ) = _
  rw [scaledCoeff,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  simp only [mixedNum,pureNum,e.1,e.2.1,e.2.2.1,e.2.2.2,uPhysical,hPhysical,
    coefficientScale,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_add,Int.cast_neg]
  have ne : (uDen:ℝ) ≠ 0 := by norm_num [uDen]
  field_simp; ring

"""+s[z:]
        a=s.index("theorem raw_line");z=s.index("noncomputable def centerWeights",a)
        s=s[:a]+"""theorem raw_line (m : H6) (p : Parameters) (i : K) :
    (rawCoeff m*ᵥ(fun j => quart p j)) i =
      ∑ k, (secondWeight m i k*(-(delta (direction p) (rowIndex i) k)^4+
        3*(delta (curvature p) (rowIndex i) k)^2)-
        6*weighted m i k*delta (curvature p) (rowIndex i) k*(delta (direction p) (rowIndex i) k)^2) := by
  change (∑ j, rawCoeff m i j*quart p j)=_
  rw [←order.sum_comp (fun j => rawCoeff m i j*quart p j),Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,raw_entry,QuarticDirections.quart_entry,Finset.sum_mul]
  have exchange (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 6 → ℝ) :
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ k, f a b c d k) = ∑ k, ∑ a, ∑ b, ∑ c, ∑ d, f a b c d k := by
    calc
      _ = ∑ a, ∑ b, ∑ c, ∑ k, ∑ d, f a b c d k := by
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        apply Finset.sum_congr rfl
        intro c _
        exact Finset.sum_comm
      _ = ∑ a, ∑ b, ∑ k, ∑ c, ∑ d, f a b c d k := by
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        exact Finset.sum_comm
      _ = ∑ a, ∑ k, ∑ b, ∑ c, ∑ d, f a b c d k := by
        apply Finset.sum_congr rfl
        intro a _
        exact Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [exchange]
  apply Finset.sum_congr rfl
  intro k _
  have e := QuarticDirections.contract_coefficients (fun a => p a) (uPhysical i k)
    (hPhysical i k) (secondWeight m i k) (weighted m i k)
  rw [velocity_eq,acceleration_eq] at e
  exact e

"""+s[z:]
        a=s.index("theorem packed_line");z=s.index("#print axioms",a)
        s=s[:a]+f"""theorem packed_line (m : H6) (p : Parameters) :
    pack (mixed (centerWeights m) (direction p) (direction p) [direction p,direction p] -
      (3:ℝ) • mixed (centerWeights m) (curvature p) (curvature p) [] -
      (6:ℝ) • mixed (rotate (centerWeights m)) (direction p) (direction p) [curvature p]) =
       rawCoeff m*ᵥ(fun j => quart p j) := by
  funext i
  rw [raw_line]
  change CubicRow.component (isImag i) _ = _
  simp only [Pi.sub_apply,Pi.smul_apply,mixed,bilinear,GramVariation.factors,
    HigherJets.rotate,mul_one,Complex.ofReal_one]
  rw [Complex.real_smul,Complex.real_smul,Finset.mul_sum,Finset.mul_sum,
    ←Finset.sum_sub_distrib,←Finset.sum_sub_distrib]
  cases e : isImag i <;> simp only [CubicRow.component,ite_true,Bool.false_eq_true,
    ite_false,Complex.re_sum,Complex.im_sum] <;> apply Finset.sum_congr rfl <;> intro k _
  all_goals
    simp [secondWeight,weighted,ExactCenterGram.component,centerWeights,e,
      Complex.mul_re,Complex.mul_im]
    ring

theorem proposal_fourth_bound (m : H6)
    (box : ∀ i j, (centerBox (1/2^18) i j).Mem (m i j)) (p : Parameters) :
    ‖projected (canonicalLeft (ExactCenterGram.normalJac m)) (centerWeights m)
        (delta (direction p)) (delta (curvature p)) 4 0‖ ≤
      ({rational(total)}:ℝ)*‖p‖^4 := by
  have zw : HigherJets.stepWeights (centerWeights m) (direction p) (curvature p) 0 = centerWeights m := by
    funext i k
    simp [HigherJets.stepWeights]
  rw [HigherJets.fourth_formula]
  simp only [zero_smul,add_zero,zw]
  rw [←map_smul,←map_smul,←map_sub,←map_sub,norm_project,packed_line,Matrix.mulVec_mulVec]
  have t := physical_projected_operator m box (fun j => quart p j)
  have e : length (fun j => quart p j) = ‖p‖^4 := by
    change Real.sqrt (∑ j, (quart p j)^2) = _
    rw [←EuclideanSpace.real_norm_sq_eq,Real.sqrt_sq (norm_nonneg _),QuarticDirections.quart_norm]
  rw [e] at t
  simpa only [Rat.cast_div,Rat.cast_ofNat] using t

"""+s[z:]
        s=s.replace("proposal_cubic_bound","proposal_fourth_bound")
    out.mkdir(parents=True,exist_ok=True);f=out/(stem+"Line.lean");f.write_text(s)
    return dict(module=PREFIX+f.stem,source_sha256=sha(f),bound=str(total),template_sha256=sha(template))

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for x in ("base","packet","template","out"):p.add_argument(x,type=Path)
    p.add_argument("--kind",type=int,choices=[3,4],required=True)
    a=p.parse_args();print(json.dumps(generate(a.base,a.packet,a.template,a.out,a.kind),indent=2))
