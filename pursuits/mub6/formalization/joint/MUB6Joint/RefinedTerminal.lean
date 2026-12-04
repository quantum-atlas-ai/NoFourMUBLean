import NoFourMUBs.StageC.Cover
import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0HintedLabels
import Mathlib.Logic.Equiv.Fin.Basic
import Lean.Util.CollectAxioms

/-! The original continuous Stage C label alternative on the 14 subdivided terminal boxes. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000

namespace MUB6Joint.RefinedTerminal
open Hadamard6 NoFourMUBs NoFourMUBs.StageC
open QatlibOpenQuestions.MUB6 StageCRefinedTree StageCRefinedLabels
open Seed0Support (label)

attribute [local irreducible] StageCRefinedLabels.accepts

noncomputable def center (s : ℕ) (k : Ticks) (j : I6) : ℝ :=
  ((Fin.cases 0 k ((finSumFinEquiv : I6 ≃ Fin 6) j) : ℤ) : ℝ) / (192*s)

/-- The unchanged source label contains the whole ball of centered phase displacements
about a checked sub-box; windings may differ by coordinate. -/
theorem kept_gen (s : ℕ) (k : Fin 6 → ℤ) (v : ℕ) (r : ℚ)
    (ok : accepts s (defect (offsets s k v)) r = true)
    (x : I6 → ℝ) (zero : ∑ j, x j = 0) (bound : ∑ j, (x j)^2 ≤ 29/6*(1/(192*(s:ℝ)))^2) :
    InLabel (fun j => StageCTerminal.phase v (finSumFinEquiv j)) r
      (fun j => e ((k (finSumFinEquiv j):ℝ)/(192*s) + x j)) := by
  obtain ⟨h,w,m,hw,h0,hr⟩ := geometry s k v r ok
  let ix : I6 ≃ Fin 6 := finSumFinEquiv
  refine inLabel_of_wrap (h := fun j => h (ix j)) (k := fun j => w (ix j))
    (μ := m) (X := Real.sqrt (29/6)/(192*s)) (fun j => hw (ix j)) ?_ ?_ zero ?_
  · rw [ix.sum_comp]
    exact h0
  · unfold vnorm
    rw [ix.sum_comp (fun t => (h t)^2)]
    exact hr
  · apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · calc _ ≤ _ := bound
           _ = _ := by simp only [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 29/6)]; ring

theorem kept (s : ℕ) (k : Ticks) (i : Fin 741) (ok : Seed0RefinedCover.test s k i = true)
    (x : I6 → ℝ) (zero : ∑ j, x j = 0) (bound : ∑ j, (x j)^2 ≤ 29/6*(1/(192*(s:ℝ)))^2) :
    InLabel (fun j => StageCTerminal.phase (label i).center (finSumFinEquiv j)) (label i).radius
      (fun j => e (center s k j + x j)) :=
  kept_gen s (Fin.cases (motive := fun _ => ℤ) 0 k) (label i).center (label i).radius ok x zero bound

/-- The additional terminal assignments from the hinted tree have the complete
continuous positive-leaf property at the original 192-tick midpoints. -/
theorem extra (u : ℕ) (i : Fin 741) (mem : (u,i) ∈ Seed0HintedLabels.catalog)
    (x : I6 → ℝ) (zero : ∑ j, x j = 0) (bound : ∑ j, (x j)^2 ≤ 29/6*(1/192:ℝ)^2) :
    InLabel (fun j => StageCTerminal.phase (label i).center (finSumFinEquiv j)) (label i).radius
      (fun j => e (StageCTerminal.phase u (finSumFinEquiv j) + x j)) := by
  have eq (j : I6) : center 1 (Seed0HintedLabels.ticks u) j = StageCTerminal.phase u (finSumFinEquiv j) := by
    unfold center StageCTerminal.phase
    generalize ((finSumFinEquiv : I6 ≃ Fin 6) j) = t
    refine Fin.cases ?_ (fun k => ?_) t <;> simp [Seed0HintedLabels.ticks,StageCTerminal.digit]
  have h := kept 1 (Seed0HintedLabels.ticks u) i (Seed0HintedLabels.radius_ok (u := u) (i := i) mem) x zero (by simpa using bound)
  simpa only [eq] using h

/-- Every point of each of the fourteen closed parent boxes is covered by an actual
sub-box and its physical label; the owner is chosen after the sub-box. -/
theorem physical (p : Ticks × Tree) (hp : p ∈ Seed0RefinedCover.catalog) (β : Fin 5 → ℝ)
    (root : Inside 1 p.1 β) :
    ∃ (s : ℕ) (k : Ticks) (i : Fin 741), 0 < s ∧
      (∀ j, |β j - (k j:ℝ)/(192*s)| ≤ 1/(192*s)) ∧
      ∀ x : I6 → ℝ, ∑ j, x j = 0 → ∑ j, (x j)^2 ≤ 29/6*(1/(192*(s:ℝ)))^2 →
        InLabel (fun j => StageCTerminal.phase (label i).center (finSumFinEquiv j)) (label i).radius
          (fun j => e (center s k j + x j)) := by
  obtain ⟨s,k,i,inside,ok⟩ := Seed0RefinedCover.covered p hp β root
  have hs : 0 < s := by
    have t := ok
    simp only [accepts,decide_eq_true_eq] at t
    exact t.1
  exact ⟨s,k,i,hs,(inside_iff hs k β).mp inside,kept s k i ok⟩

#print axioms physical
run_cmd do
  for n in #[``physical,``extra] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end MUB6Joint.RefinedTerminal
