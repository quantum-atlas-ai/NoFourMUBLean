module
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFourthSymmetry
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeed0003RawFourthData
import Lean.Util.CollectAxioms
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace QatlibOpenQuestions.MUB6.SeedAtlas.FirstHessian.Seed3.RawFourth
open NormalGram (K)
open NormalBasis (Cell)
open FirstHessian.Seed3
open FourthSymmetry (canonical rep repIndex rep_cover)

private theorem hNum_sym : ∀ (p : Cell) (a b : Fin 4),
    hNum p (pair a b)=hNum p (pair b a) := by decide +kernel

private theorem hDiff_sym (i : K) (k : Fin 6) (a b : Fin 4) :
    hDiff i k (pair a b)=hDiff i k (pair b a) := by
  unfold hDiff
  rw [hNum_sym _ a b,hNum_sym _ a b]

theorem coefficient_sym (i : K) (k : Fin 6) (j : Fin 256) :
    mixedNum i k (canonical j)=mixedNum i k j ∧ pureNum i k (canonical j)=pureNum i k j := by
  have e := FourthSymmetry.canonical_coeff uDen (uDiff i k)
    (fun a b => hDiff i k (pair a b)) (hDiff_sym i k) j
  exact ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩

theorem mid_sym (i : K) (j : Fin 256) : midNum i (canonical j)=midNum i j := by
  unfold midNum
  apply Finset.sum_congr rfl
  intro k _
  rw [(coefficient_sym i k j).1,(coefficient_sym i k j).2]

theorem rad_sym (i : K) (j : Fin 256) : radNum i (canonical j)=radNum i j := by
  unfold radNum
  apply congrArg (fun x : ℤ => 2^13*x)
  apply Finset.sum_congr rfl
  intro k _
  rw [(coefficient_sym i k j).1,(coefficient_sym i k j).2]

/-- The same 256 ordered checks follow from exact literal symmetry, the
35 representatives, and the generic algebraic coefficient invariance. -/
theorem checked_of_rep (i : K)
    (hE : ∀ j, errorNum i j=errorNum i (canonical j))
    (hR : ∀ j, rounded i j=rounded i (canonical j))
    (h : ∀ k : Fin 35, errCheck i (rep k)=true) :
    ∀ j : Fin 256, errCheck i j=true := by
  intro j
  have q := h (repIndex j)
  rw [rep_cover] at q
  unfold errCheck at q ⊢
  rw [hE j,hR j,←mid_sym i j,←rad_sym i j]
  exact q
#print axioms checked_of_rep
run_cmd do
  for ax in ← Lean.collectAxioms ``checked_of_rep do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end QatlibOpenQuestions.MUB6.SeedAtlas.FirstHessian.Seed3.RawFourth
