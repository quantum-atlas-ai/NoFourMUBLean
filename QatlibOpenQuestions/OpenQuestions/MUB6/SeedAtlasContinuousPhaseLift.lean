module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasNormalCoordinates
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasGramContinuation
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# A horizontal phase germ from complex Hadamards with four specified cross ratios
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open Matrix Filter Set
open scoped Topology
namespace QatlibOpenQuestions.MUB6.SeedAtlas.ContinuousPhaseLift
open GramContinuation StoredJacobian
open SideGram (cis)
open NormalBasis (horizontal dephase seedCell)

noncomputable def liftEntry (a : ℝ) (z : ℂ) : ℝ := a + (z / cis a).arg
noncomputable def liftMatrix (q : Phase) (H : CM) : Phase := fun i j => liftEntry (q i j) (H i j)

private theorem norm_cis (a : ℝ) : ‖cis a‖ = 1 := by simp [cis,Complex.norm_exp]
private theorem cis_ne (a : ℝ) : cis a ≠ 0 := Complex.exp_ne_zero _
private theorem cis_add (a b : ℝ) : cis (a+b) = cis a * cis b := by simp [cis,add_mul,Complex.exp_add]

theorem liftEntry_at (a : ℝ) : liftEntry a (cis a) = a := by simp [liftEntry,cis,Complex.exp_ne_zero]

theorem liftEntry_continuous (a : ℝ) : ContinuousAt (liftEntry a) (cis a) := by
  have ca : ContinuousAt Complex.arg ((cis a)/(cis a)) := by
    rw [div_self (cis_ne a)]
    exact Complex.continuousAt_arg Complex.one_mem_slitPlane
  have cd : ContinuousAt (fun z : ℂ => z / cis a) (cis a) := continuousAt_id.div_const _
  exact continuousAt_const.add (ca.comp (f := fun z : ℂ => z / cis a) cd)

theorem liftEntry_represents (a : ℝ) (z : ℂ) (hz : ‖z‖=1) : cis (liftEntry a z) = z := by
  have hnorm : ‖z/cis a‖=1 := by rw [norm_div,hz,norm_cis,div_one]
  have ph : cis ((z/cis a).arg) = z/cis a := by
    have e := Complex.norm_mul_exp_arg_mul_I (z/cis a)
    rw [hnorm,Complex.ofReal_one,one_mul] at e
    exact e
  rw [liftEntry,cis_add,ph,mul_comm,div_mul_cancel₀ _ (cis_ne a)]

theorem liftMatrix_at (q : Phase) : liftMatrix q (phaseMatrix6 q) = q := by
  ext i j
  exact liftEntry_at (q i j)

theorem liftMatrix_continuous (q : Phase) : ContinuousAt (liftMatrix q) (phaseMatrix6 q) := by
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  intro j
  have c : ContinuousAt (fun H : CM => H i j) (phaseMatrix6 q) := (continuous_apply_apply i j).continuousAt
  exact (liftEntry_continuous (q i j)).comp (f := fun H : CM => H i j) c

theorem liftMatrix_represents (q : Phase) (H : CM) (h : ∀ i j, ‖H i j‖=1) :
    phaseMatrix6 (liftMatrix q H) = H := by
  ext i j
  exact liftEntry_represents _ _ (h i j)

/-- Removing row and column means preserves the source's thirty real Gram equations. -/
theorem gram_horizontal (q : Phase) : gram (horizontal q) = (6:ℂ) • (1:CM) ↔ gram q = (6:ℂ) • (1:CM) := by
  have angles (p : Fin 15) (k : Fin 6) : angle (horizontal q) p k = angle q p k := by
    simp only [horizontal,angle]
    ring
  rw [gram_iff_thirty,gram_iff_thirty]
  simp only [residual_formula,angles]

/-- The multiplicative form of the dephased seed coordinate is directly observable from four entries. -/
noncomputable def cross (H : CM) (i j : Fin 5) : ℂ :=
  H i.succ j.succ * star (H i.succ 0) * star (H 0 j.succ) * H 0 0

theorem cross_eq_cis (q : Phase) (i j : Fin 5) : cross (phaseMatrix6 q) i j = cis (dephase q i j) := by
  change cis _ * star (cis _) * star (cis _) * cis _ = _
  rw [SideGram.cis_diff,SideGram.cis_diff,← cis_add]
  rfl

variable {D : Type*} [TopologicalSpace D]

/-- Continuous phase representatives with the same value at the center and the same exponential
nearby agree as real phases on a neighborhood of the center. -/
theorem same_real_germ {a b : D → ℝ} {o : D} (ca : ContinuousAt a o) (cb : ContinuousAt b o)
    (at0 : a o=b o) (same : ∀ᶠ v in 𝓝 o, cis (a v)=cis (b v)) : a =ᶠ[𝓝 o] b := by
  let diff := fun v => a v - b v
  have tends : Tendsto diff (𝓝 o) (𝓝 0) := by
    have t := (ca.sub cb).tendsto
    rw [Pi.sub_def] at t
    simpa only [at0,sub_self] using t
  have small : ∀ᶠ v in 𝓝 o, diff v ∈ Ioo (-Real.pi) Real.pi :=
    tends (Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos)
  filter_upwards [small,same] with v hv he
  have one : cis (diff v) = 1 := by
    change cis (a v-b v)=1
    rw [cis,Complex.ofReal_sub,sub_mul,Complex.exp_sub]
    change cis (a v)/cis (b v) = 1
    rw [he,div_self (cis_ne _)]
  have x : ((diff v : ℝ):ℂ)*Complex.I = 0 := by
    apply Complex.exp_inj_of_neg_pi_lt_of_le_pi
    · simpa using hv.1
    · simpa using hv.2.le
    · simpa using neg_lt_zero.mpr Real.pi_pos
    · simpa using Real.pi_pos.le
    · simpa only [Complex.exp_zero,cis] using one
  have e := congrArg Complex.im x
  change a v = b v
  apply sub_eq_zero.mp
  simpa [diff] using e

private theorem horizontal_continuous : Continuous horizontal := by
  unfold horizontal
  fun_prop

/-- A complex Hadamard germ with the four specified dephased cross ratios
has all the local real-phase properties needed to match the unique projected branch. -/
theorem physical_phase_germ (o : D) (H : D → CM) (q : Phase) (pred : D → Phase)
    (hc : ContinuousAt H o) (pc : ContinuousAt pred o)
    (center : H o = phaseMatrix6 q) (pc0 : pred o = horizontal q)
    (fixed : ∀ᶠ v in 𝓝 o, horizontal (pred v) = pred v)
    (physical : ∀ᶠ v in 𝓝 o, (∀ i j, ‖H v i j‖ = 1) ∧ H v * (H v)ᴴ = (6:ℂ) • (1:CM))
    (seeds : ∀ᶠ v in 𝓝 o, ∀ i, cross (H v) (seedCell i).1 (seedCell i).2 =
      cis (dephase (pred v) (seedCell i).1 (seedCell i).2)) :
    ∃ actual : D → Phase, ContinuousAt (fun v => actual v - pred v) o ∧ actual o = pred o ∧
      (∀ᶠ v in 𝓝 o, horizontal (actual v - pred v) = actual v - pred v ∧
        ∀ i, dephase (actual v - pred v) (seedCell i).1 (seedCell i).2 = 0) ∧
      ∀ᶠ v in 𝓝 o, gram (actual v) = (6:ℂ) • (1:CM) := by
  let raw := fun v => liftMatrix q (H v)
  let act := fun v => horizontal (raw v)
  have at0 : raw o = q := by rw [show raw o = liftMatrix q (H o) from rfl,center,liftMatrix_at]
  have ac0 : act o = pred o := by rw [show act o = horizontal (raw o) from rfl,at0,pc0]
  have lc : ContinuousAt (liftMatrix q) (H o) := by rw [center]; exact liftMatrix_continuous q
  have c : ContinuousAt raw o := lc.comp (f := H) hc
  have ac : ContinuousAt act o := horizontal_continuous.continuousAt.comp c
  have get (v : D) (i j : Fin 5) : dephase (act v) i j = dephase (raw v) i j :=
    congrFun (congrFun (NormalBasis.dephase_horizontal _) i) j
  have cdeg (i j : Fin 5) : Continuous (fun A : Phase => dephase A i j) := by
    unfold dephase
    fun_prop
  have eqs (i : Fin 4) : ∀ᶠ v in 𝓝 o,
      dephase (act v) (seedCell i).1 (seedCell i).2 = dephase (pred v) (seedCell i).1 (seedCell i).2 := by
    apply same_real_germ ((cdeg _ _).continuousAt.comp ac) ((cdeg _ _).continuousAt.comp pc)
      (congrArg (fun A : Phase => dephase A (seedCell i).1 (seedCell i).2) ac0)
    filter_upwards [physical,seeds] with v hp hs
    change cis (dephase (act v) (seedCell i).1 (seedCell i).2) = cis (dephase (pred v) (seedCell i).1 (seedCell i).2)
    rw [get,← cross_eq_cis,show phaseMatrix6 (raw v)=H v from liftMatrix_represents _ _ hp.1]
    exact hs i
  have ee : ∀ᶠ v in 𝓝 o, ∀ i, dephase (act v) (seedCell i).1 (seedCell i).2 =
      dephase (pred v) (seedCell i).1 (seedCell i).2 := Filter.eventually_all.mpr eqs
  refine ⟨act,ac.sub pc,ac0,?_,?_⟩
  · filter_upwards [ee,fixed] with v hv hf
    constructor
    · change NormalBasis.horizontalLinear (act v - pred v) = _
      rw [map_sub]
      change horizontal (horizontal (raw v)) - horizontal (pred v) = act v - pred v
      rw [NormalBasis.horizontal_idempotent,hf]
    · intro i
      have e := hv i
      simp only [dephase,Matrix.sub_apply] at e ⊢
      linarith only [e]
  · filter_upwards [physical] with v hp
    apply (gram_horizontal _).mpr
    unfold gram
    rw [show phaseMatrix6 (raw v)=H v from liftMatrix_represents _ _ hp.1]
    exact hp.2

#print axioms physical_phase_germ
run_cmd do
  for n in [``liftEntry_represents,``gram_horizontal,``same_real_germ,``physical_phase_germ] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "{n} uses {a}"

end QatlibOpenQuestions.MUB6.SeedAtlas.ContinuousPhaseLift
