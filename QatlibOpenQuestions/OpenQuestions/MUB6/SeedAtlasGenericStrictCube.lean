module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasAffinePhases
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasStrictPolynomial
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

@[expose] public section
set_option warningAsError true
set_option autoImplicit false
namespace QatlibOpenQuestions.MUB6.SeedAtlas.Affine.GenericStrictCube

structure Input where
  theta : I → ℚ
  frame : I → I → ℚ
  radius : ℚ
  lower : ℚ
  baseC : I → ℚ
  baseS : I → ℚ

def tag (j : Fin 4) : ℚ := (j.val:ℚ)*2-3
def slopes (d : Input) (i j : I) : ℚ := d.frame i j*d.radius/4
def shift (d : Input) (cell : I→Fin 4) (i : I) : ℚ := ∑ j, slopes d i j * tag (cell j)
def cellForms (d : Input) (cell : I→Fin 4) (i : I) (imag : Bool) : Form :=
  if imag then sinForm (d.baseC i) (d.baseS i) (shift d cell i) (slopes d i)
  else cosForm (d.baseC i) (d.baseS i) (shift d cell i) (slopes d i)
def cellSum (d : Input) (cell : I→Fin 4) : Form :=
  polynomial Form.const fun i => (cellForms d cell i false,cellForms d cell i true)
def cellPasses (d : Input) (cell : I→Fin 4) : Bool :=
  decide ((∀ i, |shift d cell i|≤1 ∧ coordRadius (slopes d i)≤1) ∧
    d.lower < (cellSum d cell).c-(cellSum d cell).l1-(cellSum d cell).e)

noncomputable def sourceAngles (d : Input) (w : I→ℝ) (i : I) : ℝ :=
  (d.theta i:ℝ) + ∑ j, (d.frame i j:ℝ)*w j
noncomputable def sourcePhase (d : Input) (w : I→ℝ) (j : I) : ℂ :=
  Complex.exp ((sourceAngles d w j:ℂ)*Complex.I)

def BaseOK (d : Input) : Prop :=
  ∀ i, |Real.cos (d.theta i:ℝ)-(d.baseC i:ℝ)|≤(baseError:ℝ) ∧
    |Real.sin (d.theta i:ℝ)-(d.baseS i:ℝ)|≤(baseError:ℝ) ∧
    |d.baseC i|≤2 ∧ |d.baseS i|≤2

private theorem split_coord (t : ℝ) (ht : |t|≤1) :
    ∃ j : Fin 4, ∃ u : ℝ, |u|≤1 ∧ t = ((tag j:ℝ)+u)/4 := by
  obtain ⟨lo,hi⟩ := abs_le.mp ht
  by_cases h1 : t ≤ -1/2
  · refine ⟨0,4*t+3,abs_le.mpr ⟨by linarith,by linarith⟩,?_⟩
    norm_num [tag]
  by_cases h2 : t ≤ 0
  · refine ⟨1,4*t+1,abs_le.mpr ⟨by linarith,by linarith⟩,?_⟩
    norm_num [tag]
  by_cases h3 : t ≤ 1/2
  · refine ⟨2,4*t-1,abs_le.mpr ⟨by linarith,by linarith⟩,?_⟩
    norm_num [tag]
  · refine ⟨3,4*t-3,abs_le.mpr ⟨by linarith,by linarith⟩,?_⟩
    norm_num [tag]

set_option maxHeartbeats 1200000 in
theorem cell_sound (d : Input) (base : BaseOK d) (cell : I→Fin 4)
    (pass : cellPasses d cell=true) (w u : I→ℝ)
    (hu : ∀ k, |u k|≤1)
    (hw : ∀ k, w k = (d.radius:ℝ)*((tag (cell k):ℝ)+u k)/4) :
    (d.lower:ℝ) < strictR (sourcePhase d w) := by
  simp only [cellPasses,decide_eq_true_eq] at pass
  have phase_decomp (i : I) : sourceAngles d w i = (d.theta i:ℝ) + (shift d cell i:ℝ) +
      perturb (slopes d i) u := by
    simp only [sourceAngles,shift,perturb,Rat.cast_sum,Rat.cast_mul,
      add_assoc,← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [hw]
    simp only [slopes,Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat]
    ring
  have hphase (i : I) (v : Bool) :
      (cellForms d cell i v).Mem u (parts (sourcePhase d w) i v) := by
    obtain ⟨hc, hs, bc, bs⟩ := base i
    have q := phase_forms_mem (d.theta i:ℝ) (d.baseC i) (d.baseS i) (shift d cell i) (slopes d i) u
      hc hs bc bs (pass.1 i).1 (pass.1 i).2 hu
    cases v
    · simpa [parts,sourcePhase,cellForms,Complex.exp_re,phase_decomp] using q.1
    · simpa [parts,sourcePhase,cellForms,Complex.exp_im,phase_decomp] using q.2
  have h := strictExpr.encloses (cellForms d cell) (parts (sourcePhase d w)) u hu hphase
  rw [strictExpr_real,strictExpr_forms] at h
  exact Form.strict_lower (a:=cellSum d cell) (b:=d.lower) hu h pass.2

theorem full_source_cube (d : Input) (base : BaseOK d) (radiusPos : 0 < d.radius)
    (passes : ∀ cell, cellPasses d cell = true) (w : I→ℝ)
    (hw : ∀ k, |w k|≤(d.radius:ℝ)) : (d.lower:ℝ) < strictR (sourcePhase d w) := by
  have rp : (0:ℝ) < d.radius := by exact_mod_cast radiusPos
  have part (k : I) : ∃ j : Fin 4, ∃ u : ℝ, |u|≤1 ∧ w k=(d.radius:ℝ)*((tag j:ℝ)+u)/4 := by
    have h : |w k/(d.radius:ℝ)|≤1 := by
      rw [abs_div,abs_of_pos rp]; exact (div_le_one rp).mpr (hw k)
    obtain ⟨j,u,hu,eq⟩ := split_coord _ h
    refine ⟨j,u,hu,?_⟩
    have t := (div_eq_iff rp.ne').mp eq
    calc _ = _ := t
         _ = _ := by ring
  choose j u hu eq using part
  exact cell_sound d base j (passes j) w u hu eq

theorem full_source_ellipsoid (d : Input) (base : BaseOK d) (radiusPos : 0 < d.radius)
    (passes : ∀ cell, cellPasses d cell = true) (w : I→ℝ)
    (hw : Real.sqrt (∑ j, w j^2) ≤ (d.radius:ℝ)) :
    (d.lower:ℝ) < strictR (sourcePhase d w) := by
  apply full_source_cube d base radiusPos passes w
  intro i
  apply le_trans _ hw
  apply Real.abs_le_sqrt
  exact Finset.single_le_sum (f:=fun k => w k^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

#print axioms full_source_ellipsoid
run_cmd do
  for ax in ← Lean.collectAxioms ``full_source_ellipsoid do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end QatlibOpenQuestions.MUB6.SeedAtlas.Affine.GenericStrictCube
