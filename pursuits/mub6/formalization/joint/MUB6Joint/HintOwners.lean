import MUB6Joint.RefinedTerminal
import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0HintOwner
import KernelAtlas.Bins
import Mathlib.Tactic.FinCases
import Lean.Util.CollectAxioms

/-! The terminal predicate of the full hinted replay, including subdivided parents. -/

set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.HintOwners
open Hadamard6 NoFourMUBs NoFourMUBs.StageC NoFourMUBs.KernelAtlas
open QatlibOpenQuestions.MUB6 StageCRefinedTree
open Seed0Support (label)

noncomputable def ticks (a b c d e' : CT) : Ticks := ![(a.k:ℤ),b.k,c.k,d.k,e'.k]

/-- Read one terminal index after the two low direction-tag bits. -/
noncomputable def hinted : ℕ → LeafFn := fun h _ a b c d e' =>
  decide (h % 4 = 3) && Seed0HintOwner.tagged (h / 4) (ticks a b c d e')

/-- Terminal classification independent of the untrusted hint. -/
noncomputable def allowed : LeafFn := fun _ a b c d e' => Seed0HintOwner.eligible (ticks a b c d e')

theorem hint_ok (h : ℕ) (acc : V12) (a b c d e' : CT)
    (ok : hinted h acc a b c d e' = true) : allowed acc a b c d e' = true :=
  Seed0HintOwner.sound (h / 4) (ticks a b c d e') (Bool.and_eq_true_iff.mp ok).2

private abbrev ix : I6 ≃ Fin 6 := finSumFinEquiv

private theorem zero_ix : ix.symm 0 = j0 := by decide +kernel

private theorem center_zero (s : ℕ) (k : Ticks) : RefinedTerminal.center s k j0 = 0 := by
  simp [RefinedTerminal.center, show (finSumFinEquiv : I6 ≃ Fin 6) j0 = 0 by decide +kernel]

private theorem center_succ (s : ℕ) (k : Ticks) (i : Fin 5) :
    RefinedTerminal.center s k (ix.symm i.succ) = (k i:ℝ)/(192*s) := by
  change ((Fin.cases 0 k (ix (ix.symm i.succ)) : ℤ):ℝ) / _ = _
  rw [ix.apply_symm_apply, Fin.cases_succ]

private theorem u_eq (a b c d e' : CT) :
    uvec a.k b.k c.k d.k e'.k = RefinedTerminal.center 1 (ticks a b c d e') := by
  funext j
  obtain ⟨t,rfl⟩ := ix.symm.surjective j
  refine Fin.cases ?_ (fun i => ?_) t
  · rw [zero_ix,center_zero]
    rfl
  · have reindex : ∀ i : Fin 5, ix.symm i.succ = ![m1,m2,m3,m4,m5] i := by decide +kernel
    rw [center_succ,reindex]
    simp only [Nat.cast_one,mul_one]
    fin_cases i
    · change (a.k : ℝ) / 192 = ((a.k : ℤ) : ℝ) / 192
      norm_num
    · change (b.k : ℝ) / 192 = ((b.k : ℤ) : ℝ) / 192
      norm_num
    · change (c.k : ℝ) / 192 = ((c.k : ℤ) : ℝ) / 192
      norm_num
    · change (d.k : ℝ) / 192 = ((d.k : ℤ) : ℝ) / 192
      norm_num
    · change (e'.k : ℝ) / 192 = ((e'.k : ℤ) : ℝ) / 192
      norm_num

/-- The release's positive alternative for one continuous closed box. -/
def Labelled (u : I6 → ℝ) (a : ℝ) : Prop :=
  ∃ i : Fin 741, ∀ x : I6 → ℝ, ∑ j, x j = 0 → ∑ j, (x j)^2 ≤ 29/6*a^2 →
    InLabel (fun j => StageCTerminal.phase (label i).center (ix j)) (label i).radius (fun j => e (u j + x j))

/-- Choose a child before assigning a label when a terminal parent has multiple physical owners. -/
theorem terminal (k : Ticks) (ok : Seed0HintOwner.eligible k = true) (β : I6 → ℝ) (h0 : β j0 = 0)
    (inside : ∀ j, |β j-RefinedTerminal.center 1 k j| ≤ 1/192) :
    ∃ (u : I6 → ℝ) (a : ℝ), u j0 = 0 ∧ 0 ≤ a ∧ (∀ j, |β j-u j| ≤ a) ∧ Labelled u a := by
  rcases Seed0HintOwner.classify k ok with ⟨i,hi⟩|⟨p,hp,eq⟩
  · refine ⟨_,1/192,center_zero 1 k,by norm_num,inside,i,fun x hx h => ?_⟩
    exact RefinedTerminal.kept 1 k i hi x hx (by simpa only [Nat.cast_one,mul_one] using h)
  · let v := fun i : Fin 5 => β (ix.symm i.succ)
    have root : Inside 1 p.1 v := by
      apply (inside_iff (by decide) p.1 v).mpr
      intro i
      simpa only [v,center_succ,eq,Nat.cast_one,mul_one] using inside (ix.symm i.succ)
    obtain ⟨s,q,i,hs,cover,physical⟩ := RefinedTerminal.physical p hp v root
    refine ⟨RefinedTerminal.center s q,1/(192*(s:ℝ)),center_zero s q,by positivity,?_,i,physical⟩
    intro j
    obtain ⟨t,rfl⟩ := ix.symm.surjective j
    refine Fin.cases ?_ (fun r => ?_) t
    · rw [zero_ix,h0,center_zero,sub_self,abs_zero]
      positivity
    · simpa only [center_succ] using cover r

/-- Convert the original hinted bin-tree conclusion to the continuous disjunction in StageCCert. -/
theorem classified (P : RMat6) (T : Fin 4 → RMat6) (rH n r rF : ℝ) (W : V12) (β : I6 → ℝ)
    (h0 : β j0 = 0) (cov : Covered P T rH n r rF W allowed β) :
    ∃ (u : I6 → ℝ) (a : ℝ), u j0 = 0 ∧ 0 ≤ a ∧ (∀ j, |β j-u j| ≤ a) ∧
      ((∀ δ, Admissible T rH n r rF δ → LeafRej ((1/(2*Real.pi)) • P) δ u a) ∨ Labelled u a) := by
  obtain ⟨u,a,hu,ha,hin,hcase⟩ := cov
  rcases hcase with neg|⟨t1,t2,t3,t4,t5,rfl,rfl,accepted⟩
  · exact ⟨u,a,hu,ha,hin,Or.inl neg⟩
  · rw [u_eq] at hin
    obtain ⟨v,b,hv,hb,cover,owner⟩ := terminal (ticks t1 t2 t3 t4 t5) accepted β h0 hin
    exact ⟨v,b,hv,hb,cover,Or.inr owner⟩

#print axioms classified
run_cmd do
  for ax in ← Lean.collectAxioms ``classified do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end MUB6Joint.HintOwners
