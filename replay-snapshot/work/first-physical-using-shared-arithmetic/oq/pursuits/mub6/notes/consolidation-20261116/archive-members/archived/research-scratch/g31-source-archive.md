### G31可恢复源码与最终严格复检（选题材料，不改变MUB合同）

本条逐字归档本轮六个Lean文件，避免只留本机路径。全部在固定Lean4.30.0/原Mathlib环境以trust=0、autoImplicit=false、warningAsError=true重新运行exit0；未重跑MUB全库/原生证明，未开展非作者独立审核。

基线HEAD：`626109274c59a4da7d9c39fae949e0195a3d97ce`。每个文件保存为下列同名.lean，并按出现顺序编译，LEAN_PATH包含研究scratch与原固定Mathlib依赖。原始各版本失败日志保留；最终g31-final-probes.log逐条记录真实命令与退出。

科学范围及尚缺的原全系数映射/FFT/Fréchet接口见6105325517。下面不是一般QSP Newton已证，也不是原MATLAB逐语义验收。

<details><summary>C02SineNewton.lean — Git blob 684cbac6c48c507eeba976a784cee7c3c884d48c</summary>


```lean
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Selection test for C02: the exact, undamped scalar Newton trajectory. -/
namespace C02Newton
open Real
open scoped Topology
noncomputable def step (t x : ℝ) : ℝ := x + (t - sin x) / cos x
noncomputable def iterate (t : ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 => step t (iterate t k)

lemma sine_secant (x r : ℝ) (hx : 0 ≤ x) (hxr : x ≤ r) (hr : r < Real.pi/2) :
    cos r * (r-x) ≤ sin r - sin x ∧ sin r - sin x ≤ cos x * (r-x) := by
  rcases hxr.eq_or_lt with h | h
  · subst r; simp
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope sin cos h
    continuous_sin.continuousOn (fun z _ => hasDerivAt_sin z)
  have he' : cos z * (r-x) = sin r-sin x :=
    (eq_div_iff (sub_ne_zero.mpr h.ne')).mp he
  have hz0 : 0 ≤ z := hx.trans hz.1.le
  have h1 := cos_le_cos_of_nonneg_of_le_pi hz0 (by linarith : r ≤ Real.pi) hz.2.le
  have h2 := cos_le_cos_of_nonneg_of_le_pi hx (by linarith [hz.2] : z ≤ Real.pi) hz.1.le
  constructor <;> nlinarith

lemma step_invariant (x r : ℝ) (hx : 0 ≤ x) (hxr : x ≤ r) (hr : r < Real.pi/2) :
    x ≤ step (sin r) x ∧ step (sin r) x ≤ r ∧
      r-step (sin r) x ≤ (1-cos r)*(r-x) := by
  have hpi := pi_pos
  have hc : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith,by linarith⟩
  have hcr : 0 < cos r := cos_pos_of_mem_Ioo ⟨by linarith,hr⟩
  have hs := sine_secant x r hx hxr hr
  have he : 0 ≤ r-x := sub_nonneg.mpr hxr
  have hn : 0 ≤ sin r-sin x := (mul_nonneg hcr.le he).trans hs.1
  have hup : (sin r-sin x)/cos x ≤ r-x := (div_le_iff₀ hc).2 (by simpa [mul_comm] using hs.2)
  have hlo : cos r*(r-x) ≤ (sin r-sin x)/cos x := by
    apply (le_div_iff₀ hc).2
    calc
      _ ≤ cos r*(r-x) := mul_le_of_le_one_right (mul_nonneg hcr.le he) (cos_le_one x)
      _ ≤ _ := hs.1
  dsimp [step]
  exact ⟨le_add_of_nonneg_right (div_nonneg hn hc.le),by linarith,by nlinarith⟩

lemma iterate_invariant (r : ℝ) (hr0 : 0 ≤ r) (hr : r < Real.pi/2) (k : ℕ) :
    0 ≤ iterate (sin r) k ∧ iterate (sin r) k ≤ r := by
  induction k with
  | zero => exact ⟨le_rfl,hr0⟩
  | succ k ih =>
    have h := step_invariant _ r ih.1 ih.2 hr
    exact ⟨ih.1.trans h.1,h.2.1⟩

lemma iterate_error (r : ℝ) (hr0 : 0 ≤ r) (hr : r < Real.pi/2) (k : ℕ) :
    r-iterate (sin r) k ≤ (1-cos r)^k*r := by
  have hp : 0 ≤ 1-cos r := sub_nonneg.mpr (cos_le_one r)
  induction k with
  | zero => simp [iterate]
  | succ k ih =>
    have hi := iterate_invariant r hr0 hr k
    have hs := (step_invariant _ r hi.1 hi.2 hr).2.2
    calc
      _ ≤ (1-cos r)*(r-iterate (sin r) k) := hs
      _ ≤ (1-cos r)*((1-cos r)^k*r) := mul_le_mul_of_nonneg_left ih hp
      _ = _ := by ring

lemma iterate_cos_lower (r : ℝ) (hr0 : 0 ≤ r) (hr : r < Real.pi/2) (k : ℕ) :
    cos r ≤ cos (iterate (sin r) k) := by
  have hi := iterate_invariant r hr0 hr k
  exact cos_le_cos_of_nonneg_of_le_pi hi.1 (by linarith [pi_pos]) hi.2

lemma iterate_neg (t : ℝ) (k : ℕ) : iterate (-t) k = -iterate t k := by
  induction k with
  | zero => simp [iterate]
  | succ k ih =>
    simp only [iterate,step,ih,sin_neg,cos_neg]
    ring

lemma positive_target_bounds (t : ℝ) (ht : 0 ≤ t) (ht1 : t < 1) (k : ℕ) :
    |iterate t k-arcsin t| ≤ (1-cos (arcsin t))^k*|arcsin t| ∧
      cos (arcsin t) ≤ cos (iterate t k) := by
  have hr0 := arcsin_nonneg.mpr ht
  have hr := arcsin_lt_pi_div_two.mpr ht1
  have hs : sin (arcsin t)=t := sin_arcsin (by linarith) ht1.le
  have hi := iterate_invariant (arcsin t) hr0 hr k
  have he := iterate_error (arcsin t) hr0 hr k
  have hc := iterate_cos_lower (arcsin t) hr0 hr k
  rw [hs] at hi he hc
  rw [abs_of_nonpos (sub_nonpos.mpr hi.2),abs_of_nonneg hr0]
  exact ⟨by linarith,hc⟩

lemma signed_target_bounds (t : ℝ) (ht : |t| < 1) (k : ℕ) :
    |iterate t k-arcsin t| ≤ (1-cos (arcsin t))^k*|arcsin t| ∧
      cos (arcsin t) ≤ cos (iterate t k) := by
  rcases le_total 0 t with hp | hn
  · exact positive_target_bounds t hp ((abs_lt.mp ht).2) k
  · have h := positive_target_bounds (-t) (neg_nonneg.mpr hn)
      (by linarith [(abs_lt.mp ht).1]) k
    simpa only [iterate_neg,arcsin_neg,cos_neg,neg_sub_neg,abs_sub_comm,abs_neg] using h

end C02Newton
#print axioms C02Newton.iterate_error
#print axioms C02Newton.signed_target_bounds
```


</details>


<details><summary>C02NewtonMargin.lean — Git blob 59126613521f90449b8a7765d93991b1be06bfff</summary>


```lean
import C02SineNewton
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.GCongr

namespace C02Newton
open Real
open scoped Topology
noncomputable def gap (eta : ℝ) : ℝ := sqrt (2*eta-eta^2)

lemma gap_pos (eta : ℝ) (he : 0 < eta) (he1 : eta ≤ 1) : 0 < gap eta := by
  apply sqrt_pos.mpr
  nlinarith [mul_pos he (show 0 < 2-eta by linarith)]

lemma cos_root_gap (t eta : ℝ) (he1 : eta ≤ 1)
    (ht : |t| ≤ 1-eta) : gap eta ≤ cos (arcsin t) := by
  rw [cos_arcsin]
  apply sqrt_le_sqrt
  have hsq : t^2 ≤ (1-eta)^2 := by
    have ha := abs_nonneg t
    nlinarith [sq_abs t]
  nlinarith

lemma uniform_cos_lower (t eta : ℝ) (he : 0 < eta) (he1 : eta ≤ 1)
    (ht : |t| ≤ 1-eta) (k : ℕ) : gap eta ≤ cos (iterate t k) :=
  (cos_root_gap t eta he1 ht).trans
    (signed_target_bounds t (by linarith) k).2

lemma uniform_error (t eta : ℝ) (he : 0 < eta) (he1 : eta ≤ 1)
    (ht : |t| ≤ 1-eta) (k : ℕ) :
    |iterate t k-arcsin t| ≤ (1-gap eta)^k*(Real.pi/2) := by
  have hc := cos_root_gap t eta he1 ht
  have hr : |arcsin t| ≤ Real.pi/2 := abs_le.mpr (arcsin_mem_Icc t)
  have hb : 0 ≤ 1-cos (arcsin t) := sub_nonneg.mpr (cos_le_one _)
  have hgap : 0 ≤ 1-gap eta := by linarith
  calc
    _ ≤ (1-cos (arcsin t))^k*|arcsin t| :=
      (signed_target_bounds t (by linarith) k).1
    _ ≤ (1-gap eta)^k*(Real.pi/2) := by gcongr

lemma uniform_residual (t eta : ℝ) (he : 0 < eta) (he1 : eta ≤ 1)
    (ht : |t| ≤ 1-eta) (k : ℕ) :
    |sin (iterate t k)-t| ≤ (1-gap eta)^k*(Real.pi/2) := by
  have h := abs_sin_sub_sin_le (iterate t k) (arcsin t)
  rw [sin_arcsin (by linarith [(abs_le.mp ht).1]) (by linarith [(abs_le.mp ht).2])] at h
  exact h.trans (uniform_error t eta he he1 ht k)

lemma converges (t : ℝ) (ht : |t| < 1) :
    Filter.Tendsto (iterate t) Filter.atTop (𝓝 (arcsin t)) := by
  have hp : 0 < cos (arcsin t) := cos_pos_of_mem_Ioo
    ⟨neg_pi_div_two_lt_arcsin.mpr (abs_lt.mp ht).1,arcsin_lt_pi_div_two.mpr (abs_lt.mp ht).2⟩
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one
    (sub_nonneg.mpr (cos_le_one (arcsin t))) (by linarith : 1-cos (arcsin t) < 1)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _) (fun k => by
    simpa only [Real.norm_eq_abs] using (signed_target_bounds t ht k).1)
    (by simpa using hpow.mul_const |arcsin t|)
end C02Newton
```


</details>


<details><summary>C02SparseJacobian.lean — Git blob 4cd3abdd0d1b0d2938dcf251403a0eb75af50ebf</summary>


```lean
import C02NewtonMargin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-! Arbitrary-size reversal operator, with exact endpoint response/derivative.
This is a target-selection probe, not an installed QSPPACK verification. -/
namespace C02Sparse
open Real
abbrev V3 := ℝ × ℝ × ℝ
noncomputable def rot (a : ℝ) (v : V3) : V3 :=
  (cos a*v.1-sin a*v.2.1, sin a*v.1+cos a*v.2.1, v.2.2)
noncomputable def sig (t : ℝ) (v : V3) : V3 :=
  (cos t*v.1-sin t*v.2.2, v.2.1, sin t*v.1+cos t*v.2.2)

lemma sig_add (s t : ℝ) (v : V3) : sig s (sig t v)=sig (s+t) v := by
  rcases v with ⟨x,y,z⟩
  ext <;> simp [sig,sin_add,cos_add] <;> ring

lemma sig_iterate (t : ℝ) (m : ℕ) (v : V3) :
    (sig t)^[m] v=sig ((m : ℝ)*t) v := by
  induction m with
  | zero => simp [sig]
  | succ m ih =>
    rw [Function.iterate_succ_apply',ih,sig_add]
    congr 1
    push_cast
    ring

noncomputable def endpointResponse (a c t : ℝ) (m : ℕ) : ℝ :=
  (rot c ((sig t)^[m] (rot a (1,0,0)))).2.1
lemma endpoint_formula (a c t : ℝ) (m : ℕ) :
    endpointResponse a c t m = sin a*cos c+cos a*sin c*cos ((m : ℝ)*t) := by
  simp [endpointResponse,sig_iterate,rot,sig]
  ring

noncomputable def inserted (a c l r b : ℝ) : ℝ :=
  (rot c (sig r (rot b (sig l (rot a (1,0,0)))))).2.1

lemma inserted_derivative (a c l r : ℝ) :
    HasDerivAt (inserted a c l r)
      (cos a*cos c*cos l-sin a*sin c*cos r) 0 := by
  have hc := hasDerivAt_cos (0 : ℝ)
  have hs := hasDerivAt_sin (0 : ℝ)
  have hd0 := (hc.mul_const (cos l*cos a)).sub (hs.mul_const (sin a))
  have hd := ((hd0.const_mul (cos r)).sub_const (sin r*(sin l*cos a))).const_mul (sin c)
  have he := ((hs.mul_const (cos l*cos a)).add (hc.mul_const (sin a))).const_mul (cos c)
  convert hd.add he using 1
  · ext b
    simp [inserted,rot,sig]
  · simp
    ring

noncomputable def applyJ {ι : Type*} (rev : ι → ι) (A B : ℝ) (x : ι → ℝ) : ι → ℝ :=
  fun i => A*x i-B*x (rev i)
noncomputable def inverseJ {ι : Type*} (rev : ι → ι) (A B : ℝ) (x : ι → ℝ) : ι → ℝ :=
  fun i => (A*x i+B*x (rev i))/(A^2-B^2)

lemma inverse_left {ι : Type*} (rev : ι → ι) (hr : Function.Involutive rev)
    (A B : ℝ) (h : A^2-B^2 ≠ 0) (x : ι → ℝ) :
    inverseJ rev A B (applyJ rev A B x)=x := by
  funext i
  simp only [inverseJ,applyJ]
  rw [hr i]
  field_simp
  ring

lemma inverse_right {ι : Type*} (rev : ι → ι) (hr : Function.Involutive rev)
    (A B : ℝ) (h : A^2-B^2 ≠ 0) (x : ι → ℝ) :
    applyJ rev A B (inverseJ rev A B x)=x := by
  funext i
  simp only [inverseJ,applyJ]
  rw [hr i]
  field_simp
  ring

lemma invertible {ι : Type*} (rev : ι → ι) (hr : Function.Involutive rev)
    (A B : ℝ) (h : A^2-B^2 ≠ 0) : Function.Bijective (applyJ rev A B) :=
  ⟨Function.LeftInverse.injective (inverse_left rev hr A B h),
    Function.RightInverse.surjective (inverse_right rev hr A B h)⟩

lemma denominator (a c : ℝ) :
    (cos a*cos c)^2-(sin a*sin c)^2=cos (a+c)*cos (a-c) := by
  simp [cos_add,cos_sub]
  ring
end C02Sparse
#print axioms C02Sparse.inserted_derivative
#print axioms C02Sparse.invertible
```


</details>


<details><summary>C02SparseTrajectory.lean — Git blob a33d5fe36ef2884e957d8a568c7dbc708b2dd47d</summary>


```lean
import C02SparseJacobian
import Mathlib.Data.Fin.Rev

namespace C02Sparse
open Real C02Newton
noncomputable def leftPhase (alpha beta : ℝ) (k : ℕ) : ℝ :=
  (iterate (alpha+beta) k+iterate (alpha-beta) k)/2
noncomputable def rightPhase (alpha beta : ℝ) (k : ℕ) : ℝ :=
  (iterate (alpha+beta) k-iterate (alpha-beta) k)/2
lemma phase_sum (alpha beta : ℝ) (k : ℕ) :
    leftPhase alpha beta k+rightPhase alpha beta k=iterate (alpha+beta) k := by
  unfold leftPhase rightPhase
  ring
lemma phase_sub (alpha beta : ℝ) (k : ℕ) :
    leftPhase alpha beta k-rightPhase alpha beta k=iterate (alpha-beta) k := by
  unfold leftPhase rightPhase
  ring

lemma targets_bounded (alpha beta eta : ℝ) (h : |alpha|+|beta| ≤ 1-eta) :
    |alpha+beta| ≤ 1-eta ∧ |alpha-beta| ≤ 1-eta :=
  ⟨(abs_add_le _ _).trans h,(abs_sub _ _).trans h⟩

lemma jacobian_nonsingular (alpha beta eta : ℝ) (he : 0 < eta) (he1 : eta ≤ 1)
    (h : |alpha|+|beta| ≤ 1-eta) (k : ℕ) :
    (cos (leftPhase alpha beta k)*cos (rightPhase alpha beta k))^2-
      (sin (leftPhase alpha beta k)*sin (rightPhase alpha beta k))^2 ≠ 0 := by
  rw [denominator,phase_sum,phase_sub]
  have ht := targets_bounded alpha beta eta h
  exact ne_of_gt (mul_pos ((gap_pos eta he he1).trans_le (uniform_cos_lower _ eta he he1 ht.1 k))
    ((gap_pos eta he he1).trans_le (uniform_cos_lower _ eta he he1 ht.2 k)))

noncomputable def boundary (m : ℕ) (a c : ℝ) : Fin (m+2) → ℝ :=
  fun i => (if i=0 then a else 0)+(if i=Fin.last (m+1) then c else 0)
lemma boundary_rev (m : ℕ) (a c : ℝ) (i : Fin (m+2)) :
    boundary m a c i.rev=boundary m c a i := by
  simp [boundary,Fin.rev_eq_iff,add_comm]
lemma applyJ_boundary (m : ℕ) (A B a c : ℝ) :
    applyJ Fin.rev A B (boundary m a c)=boundary m (A*a-B*c) (A*c-B*a) := by
  funext i
  change A*boundary m a c i-B*boundary m a c i.rev= _
  rw [boundary_rev]
  simp only [boundary]
  split_ifs <;> ring

lemma scalar_step_equation (t : ℝ) (ht : |t|<1) (k : ℕ) :
    cos (iterate t k)*(iterate t (k+1)-iterate t k)=t-sin (iterate t k) := by
  have hr : 0 < cos (arcsin t) := cos_pos_of_mem_Ioo
    ⟨neg_pi_div_two_lt_arcsin.mpr (abs_lt.mp ht).1,arcsin_lt_pi_div_two.mpr (abs_lt.mp ht).2⟩
  have hn := (hr.trans_le (signed_target_bounds t ht k).2).ne'
  simp only [iterate,step,add_sub_cancel_left]
  field_simp

lemma modes_to_endpoints (a c da dc alpha beta : ℝ)
    (hp : cos (a+c)*(da+dc)=alpha+beta-sin (a+c))
    (hm : cos (a-c)*(da-dc)=alpha-beta-sin (a-c)) :
    cos a*cos c*da-sin a*sin c*dc=alpha-sin a*cos c ∧
    cos a*cos c*dc-sin a*sin c*da=beta-cos a*sin c := by
  simp only [sin_add,sin_sub,cos_add,cos_sub] at hp hm
  constructor <;> nlinarith only [hp,hm]

lemma endpoint_update (alpha beta : ℝ) (h : |alpha|+|beta|<1) (k : ℕ) :
    let a := leftPhase alpha beta k
    let c := rightPhase alpha beta k
    let da := leftPhase alpha beta (k+1)-a
    let dc := rightPhase alpha beta (k+1)-c
    cos a*cos c*da-sin a*sin c*dc=alpha-sin a*cos c ∧
    cos a*cos c*dc-sin a*sin c*da=beta-cos a*sin c := by
  dsimp only
  apply modes_to_endpoints
  · rw [phase_sum]
    have hp := scalar_step_equation (alpha+beta) ((abs_add_le _ _).trans_lt h) k
    convert hp using 1
    unfold leftPhase rightPhase
    congr 1
    ring
  · rw [phase_sub]
    have hm := scalar_step_equation (alpha-beta) ((abs_sub _ _).trans_lt h) k
    convert hm using 1
    unfold leftPhase rightPhase
    congr 1
    ring

/-- This equation includes every interior coordinate, not just an endpoint 2-by-2 solve. -/
lemma full_update (m : ℕ) (alpha beta : ℝ) (h : |alpha|+|beta|<1) (k : ℕ) :
    let a := leftPhase alpha beta k
    let c := rightPhase alpha beta k
    applyJ Fin.rev (cos a*cos c) (sin a*sin c)
      (boundary m (leftPhase alpha beta (k+1)-a) (rightPhase alpha beta (k+1)-c)) =
        boundary m (alpha-sin a*cos c) (beta-cos a*sin c) := by
  dsimp only
  rw [applyJ_boundary,(endpoint_update alpha beta h k).1,(endpoint_update alpha beta h k).2]
end C02Sparse
```


</details>


<details><summary>C02SparseEndpoint.lean — Git blob aa5f83526c580af36e082aa2907c30b9265486cb</summary>


```lean
import C02SparseTrajectory

namespace C02Sparse
open Real C02Newton
lemma all_coordinates_invertible (m : ℕ) (alpha beta eta : ℝ)
    (he : 0 < eta) (he1 : eta ≤ 1) (h : |alpha|+|beta|≤1-eta) (k : ℕ) :
    Function.Bijective (applyJ (Fin.rev : Fin (m+2) → Fin (m+2))
      (cos (leftPhase alpha beta k)*cos (rightPhase alpha beta k))
      (sin (leftPhase alpha beta k)*sin (rightPhase alpha beta k))) :=
  invertible _ Fin.rev_involutive _ _ (jacobian_nonsingular alpha beta eta he he1 h k)

lemma convex_error (ep em z E : ℝ) (hp : |ep|≤E) (hm : |em|≤E) (hz : |z|≤1) :
    |((1+z)/2)*ep+((1-z)/2)*em|≤E := by
  have hz1 := abs_le.mp hz
  have h1 : 0 ≤ (1+z)/2 := by linarith
  have h2 : 0 ≤ (1-z)/2 := by linarith
  calc
    _ ≤ |((1+z)/2)*ep|+|((1-z)/2)*em| := abs_add_le _ _
    _ = ((1+z)/2)*|ep|+((1-z)/2)*|em| := by
      rw [abs_mul,abs_mul,abs_of_nonneg h1,abs_of_nonneg h2]
    _ ≤ ((1+z)/2)*E+((1-z)/2)*E := add_le_add
      (mul_le_mul_of_nonneg_left hp h1) (mul_le_mul_of_nonneg_left hm h2)
    _ = E := by ring

/-- Uniform error of the actual endpoint rotation product, independent of signal degree. -/
lemma product_uniform_error (m : ℕ) (alpha beta eta theta : ℝ)
    (he : 0 < eta) (he1 : eta ≤ 1) (h : |alpha|+|beta|≤1-eta) (k : ℕ) :
    |endpointResponse (leftPhase alpha beta k) (rightPhase alpha beta k) (2*theta) (m+1)-
      (alpha+beta*cos (((m+1 : ℕ) : ℝ)*(2*theta)))| ≤ (1-gap eta)^k*(Real.pi/2) := by
  have ht := targets_bounded alpha beta eta h
  have hp := uniform_residual (alpha+beta) eta he he1 ht.1 k
  have hm := uniform_residual (alpha-beta) eta he he1 ht.2 k
  have hz := abs_cos_le_one (((m+1 : ℕ) : ℝ)*(2*theta))
  have hd := convex_error _ _ _ _ hp hm hz
  rw [endpoint_formula]
  rw [← phase_sum alpha beta k,← phase_sub alpha beta k] at hd
  convert hd using 1
  congr 1
  simp only [sin_add,sin_sub]
  ring

lemma unique_full_correction (m : ℕ) (alpha beta eta : ℝ)
    (he : 0 < eta) (he1 : eta ≤ 1) (h : |alpha|+|beta|≤1-eta) (k : ℕ) :
    let a := leftPhase alpha beta k
    let c := rightPhase alpha beta k
    ∀ z : Fin (m+2) → ℝ,
      applyJ Fin.rev (cos a*cos c) (sin a*sin c) z =
        boundary m (alpha-sin a*cos c) (beta-cos a*sin c) →
      z=boundary m (leftPhase alpha beta (k+1)-a) (rightPhase alpha beta (k+1)-c) := by
  dsimp only
  intro z hz
  exact (all_coordinates_invertible m alpha beta eta he he1 h k).1
    (hz.trans (full_update m alpha beta (by linarith) k).symm)
end C02Sparse
```


</details>


<details><summary>C02SparseRegression.lean — Git blob 4d579d5495c67aaa07447d5685c034466cc768b8</summary>


```lean
import C02SparseEndpoint

namespace C02SparseTests
open C02Sparse C02Newton
example (t : ℝ) (h : |t|<1) :
    Filter.Tendsto (iterate t) Filter.atTop (nhds (Real.arcsin t)) := converges t h
example (m k : ℕ) : Function.Bijective
    (applyJ (Fin.rev : Fin (m+2) → Fin (m+2))
      (Real.cos (leftPhase (3/8) (1/2) k)*Real.cos (rightPhase (3/8) (1/2) k))
      (Real.sin (leftPhase (3/8) (1/2) k)*Real.sin (rightPhase (3/8) (1/2) k))) := by
  apply all_coordinates_invertible m (3/8) (1/2) (1/8) <;> norm_num
example (m k : ℕ) (theta : ℝ) :
    |endpointResponse (leftPhase (-3/8) (1/2) k) (rightPhase (-3/8) (1/2) k) (2*theta) (m+1)-
      ((-3/8)+1/2*Real.cos (((m+1 : ℕ) : ℝ)*(2*theta)))| ≤
        (1-gap (1/8))^k*(Real.pi/2) := by
  apply product_uniform_error m (-3/8) (1/2) (1/8) theta <;> norm_num
example : (861/1000 : ℝ) < |(3/8 : ℝ)|+|1/2| := by norm_num
#print axioms C02Newton.converges
#print axioms C02Sparse.inserted_derivative
#print axioms C02Sparse.all_coordinates_invertible
#print axioms C02Sparse.full_update
#print axioms C02Sparse.unique_full_correction
#print axioms C02Sparse.product_uniform_error
end C02SparseTests
```


</details>
