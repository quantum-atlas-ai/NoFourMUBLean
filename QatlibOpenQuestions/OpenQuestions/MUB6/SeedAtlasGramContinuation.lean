module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasStoredJacobianGeometry
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSideGram
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasWholeBall
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.ContinuousOn
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.Abel
import Lean.Util.CollectAxioms

/-!
# Continuation of the actual thirty Gram outputs of a six-dimensional phase chart

The source derivative uses phases relative to the first column of each row.
The removed row phase has modulus one and does not change a zero overlap.
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open Metric Set Filter Matrix
open scoped Topology Matrix
namespace QatlibOpenQuestions.MUB6.SeedAtlas.GramContinuation
open StoredJacobian SideGram

abbrev Phase := Matrix (Fin 6) (Fin 6) ℝ
abbrev CM := Matrix (Fin 6) (Fin 6) ℂ

noncomputable def phaseMatrix6 (q : Phase) : CM := Matrix.of fun i k => cis (q i k)
noncomputable def gram (q : Phase) : CM := phaseMatrix6 q * (phaseMatrix6 q)ᴴ
noncomputable def normalized (q : Phase) (p : Fin 15) : ℂ := ∑ k, cis (angle q p k)

/-- The actual source scalar output at the unperturbed phases. -/
noncomputable def residual (q : Phase) (i : Fin 30) : ℝ := gramCurve q i 0 0

theorem residual_formula (q : Phase) (i : Fin 30) :
    residual q i = ∑ k, if isImag i then Real.sin (angle q (rowIndex i) k)
      else Real.cos (angle q (rowIndex i) k) := by
  simp [residual,gramCurve]

private theorem cis_add (x y : ℝ) : cis (x+y)=cis x*cis y := by
  simp [cis,add_mul,Complex.exp_add]

theorem gram_entry (q : Phase) (a b : Fin 6) : gram q a b = ∑ k, cis (q a k-q b k) := by
  simp only [gram,Matrix.mul_apply,Matrix.conjTranspose_apply,phaseMatrix6,Matrix.of_apply,cis_diff]

theorem normalization (q : Phase) (p : Fin 15) :
    normalized q p = cis (q (rows p).2 0 - q (rows p).1 0) * gram q (rows p).1 (rows p).2 := by
  rw [normalized,gram_entry,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [← cis_add]
  congr 1
  unfold angle
  abel

private theorem normalized_zero_iff (q : Phase) (p : Fin 15) :
    normalized q p = 0 ↔ gram q (rows p).1 (rows p).2 = 0 := by
  rw [normalization]
  exact mul_eq_zero.trans (or_iff_right (Complex.exp_ne_zero _))

private theorem observed (q : Phase) (i : Fin 30) :
    residual q i = if isImag i then (normalized q (rowIndex i)).im else (normalized q (rowIndex i)).re := by
  rw [residual_formula]
  by_cases h : isImag i = true
  · simp [h,normalized,Complex.im_sum,cis_im]
  · simp [h,normalized,Complex.re_sum,cis_re]

private theorem both_coordinates (p : Fin 15) :
    ∃ re im : Fin 30, rowIndex re = p ∧ rowIndex im = p ∧ isImag re = false ∧ isImag im = true := by
  have all : ∀ j : Fin 15, ∃ a b : Fin 30, rowIndex a = j ∧ rowIndex b = j ∧
      isImag a = false ∧ isImag b = true := by decide +kernel
  exact all p

theorem gram_iff_thirty (q : Phase) : gram q = (6 : ℂ) • (1 : CM) ↔ ∀ i, residual q i = 0 := by
  constructor
  · intro h i
    have off : gram q (rows (rowIndex i)).1 (rows (rowIndex i)).2 = 0 := by
      rw [h]
      simp [Matrix.smul_apply,different_rows]
    have z := (normalized_zero_iff q _).mpr off
    simp [observed,z]
  · intro h
    have off (p : Fin 15) : gram q (rows p).1 (rows p).2 = 0 := by
      obtain ⟨a,b,aa,bb,ar,bi⟩ := both_coordinates p
      apply (normalized_zero_iff q p).mp
      apply Complex.ext
      · simpa only [observed,aa,ar,Bool.false_eq_true,↓reduceIte,Complex.zero_re] using h a
      · simpa only [observed,bb,bi,↓reduceIte,Complex.zero_im] using h b
    ext a b
    by_cases eqn : a = b
    · subst b
      simp [gram_entry,Matrix.smul_apply,cis]
    have order : ∀ a b : Fin 6, a ≠ b → ∃ p : Fin 15, rows p = (a,b) ∨ rows p = (b,a) := by decide +kernel
    obtain ⟨p,hp | hp⟩ := order a b eqn
    · have v := off p
      rw [hp] at v
      simpa [Matrix.smul_apply,Matrix.one_apply,eqn] using v
    · have v := off p
      rw [hp] at v
      have adj : (gram q)ᴴ = gram q := Matrix.isHermitian_mul_conjTranspose_self (phaseMatrix6 q)
      have sym := congrArg (fun A : CM => A a b) adj
      change star (gram q b a) = gram q a b at sym
      change gram q b a = 0 at v
      rw [v,star_zero] at sym
      simpa [Matrix.smul_apply,Matrix.one_apply,eqn] using sym.symm

section Chart
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem angle_analytic (q : E → Phase) {x : E}
    (h : ∀ i k, AnalyticAt ℝ (fun w => q w i k) x) (p : Fin 15) (k : Fin 6) :
    AnalyticAt ℝ (fun w => angle (q w) p k) x :=
  (((h _ _).sub (h _ _)).sub (h _ _)).add (h _ _)

omit [NormedSpace ℝ E] in
private theorem angle_continuous (q : E → Phase) (s : Set E)
    (h : ∀ i k, ContinuousOn (fun w => q w i k) s) (p : Fin 15) (k : Fin 6) :
    ContinuousOn (fun w => angle (q w) p k) s :=
  (((h _ _).sub (h _ _)).sub (h _ _)).add (h _ _)

/-- The 30 dephased, real Gram components vanish even on the boundary of the original ball. -/
theorem thirty_on_closed_ball (q : E → Phase) (r : ℝ) (hr : 0 < r)
    (analytic : ∀ i k, AnalyticOnNhd ℝ (fun w => q w i k) (ball 0 r))
    (continuous : ∀ i k, ContinuousOn (fun w => q w i k) (closedBall 0 r))
    (matched : ∀ᶠ w in 𝓝 0, gram (q w) = (6:ℂ) • (1:CM)) :
    ∀ w ∈ closedBall 0 r, ∀ i, residual (q w) i = 0 := by
  intro w hw i
  let f := fun x => residual (q x) i
  have local_zero : f =ᶠ[𝓝 0] 0 := by
    filter_upwards [matched] with x hx
    exact (gram_iff_thirty _).mp hx i
  have form : f = fun x => ∑ k, if isImag i then Real.sin (angle (q x) (rowIndex i) k)
      else Real.cos (angle (q x) (rowIndex i) k) := funext (fun x => residual_formula (q x) i)
  have an : AnalyticOnNhd ℝ f (ball 0 r) := by
    rw [form]
    intro x hx
    apply Finset.analyticAt_fun_sum
    intro k _
    have g := angle_analytic q (fun a b => analytic a b x hx) (rowIndex i) k
    by_cases hi : isImag i = true
    · simpa only [hi,↓reduceIte,Function.comp_def] using (Real.analyticAt_sin.comp g)
    · simpa only [hi,Bool.false_eq_true,↓reduceIte,Function.comp_def] using (Real.analyticAt_cos.comp g)
  have ct : ContinuousOn f (closedBall 0 r) := by
    rw [form]
    apply continuousOn_finsetSum
    intro k _
    have g := angle_continuous q _ continuous (rowIndex i) k
    by_cases hi : isImag i = true
    · simpa only [hi,↓reduceIte] using Continuous.comp_continuousOn' Real.continuous_sin g
    · simpa only [hi,Bool.false_eq_true,↓reduceIte] using Continuous.comp_continuousOn' Real.continuous_cos g
  exact WholeBall.vanished_germ_on_closed_ball f r hr local_zero an ct hw

theorem physical_gram_on_closed_ball (q : E → Phase) (r : ℝ) (hr : 0 < r)
    (analytic : ∀ i k, AnalyticOnNhd ℝ (fun w => q w i k) (ball 0 r))
    (continuous : ∀ i k, ContinuousOn (fun w => q w i k) (closedBall 0 r))
    (matched : ∀ᶠ w in 𝓝 0, gram (q w) = (6:ℂ) • (1:CM)) (w : E) (hw : w ∈ closedBall 0 r) :
    (∀ i j, ‖phaseMatrix6 (q w) i j‖ = 1) ∧ gram (q w) = (6:ℂ) • (1:CM) := by
  refine ⟨fun i j => ?_, (gram_iff_thirty _).mpr (thirty_on_closed_ball q r hr analytic continuous matched w hw)⟩
  change ‖Complex.exp ((q w i j:ℂ)*Complex.I)‖ = 1
  rw [Complex.norm_exp]
  simp

end Chart

#print axioms physical_gram_on_closed_ball
run_cmd do
  for n in [``gram_iff_thirty,``thirty_on_closed_ball,``physical_gram_on_closed_ball] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "{n} uses {a}"

end QatlibOpenQuestions.MUB6.SeedAtlas.GramContinuation
