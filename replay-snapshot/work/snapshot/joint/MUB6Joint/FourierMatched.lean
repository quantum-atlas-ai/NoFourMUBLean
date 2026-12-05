import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFourierCoordinates
import NoFourMUBs.L1.Existence
import NoFourMUBs.SeedAtlas.Seed
import Lean.Util.CollectAxioms

/-! Apply a normalized Fourier lower bound to the actual NoFourMUBS chart and either matched orientation. -/
set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.FourierMatched
open Hadamard6 NoFourMUBs NoFourMUBs.Side NoFourMUBs.Step2 NoFourMUBs.SeedAtlas
open QatlibOpenQuestions.MUB6.SeedAtlas

private theorem same_strict (x : Fin 4 → ℝ) : seedR (seedOf x) =
    Affine.strictR (fun j => Complex.exp ((x j:ℂ)*Complex.I)) := by
  change Affine.strictR (fun i => (seedOf x i:ℂ)) = _
  simp only [seedOf, Circle.coe_exp]

/-- A lower bound on the unit ball after scaling the frame is a lower bound on the original radius-r ellipsoid. -/
theorem original (θ : Fin 4 → ℝ) (M : Matrix (Fin 4) (Fin 4) ℝ) {r : ℝ} (hr : 0 < r)
    (cert : ∀ u : Fin 4 → ℝ, ∑ j, (u j)^2 ≤ 1 →
      (1:ℝ)/2 < Affine.strictR (fun j => Complex.exp
        ((Laurent.chart θ (fun a b => r*M a b) u j:ℂ)*Complex.I)))
    (w : Fin 4 → ℝ) (hw : wnorm w ≤ r) :
    (1:ℝ)/2 < seedR (seedOf (θ + M.mulVec w)) := by
  let u := fun j => w j/r
  have hu : ∑ j, (u j)^2 ≤ 1 := by
    simp only [u,div_pow,← Finset.sum_div]
    apply (div_le_one (sq_pos_of_pos hr)).mpr
    exact (Real.sqrt_le_left hr.le).mp hw
  have chart_eq : Laurent.chart θ (fun a b => r*M a b) u = θ+M.mulVec w := by
    funext j
    change θ j + ∑ b, r*M j b*(w b/r) = θ j + ∑ b, M j b*w b
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    calc r*M j i*(w i/r) = M j i*(w i*r/r) := by ring
         _ = _ := by rw [mul_div_cancel_right₀ _ hr.ne']
  rw [same_strict,← chart_eq]
  exact cert u hu

/-- For either orientation the seed has a matched Hadamard completion at every parameter of the chart. -/
theorem both (o : ℤˣ) {p : Seed} (hp : (1:ℝ)/2 < seedR p) : ∃ H : Had6, MatchedO o p H.1 := by
  have pos : 0 < seedR p := lt_trans (by norm_num) hp
  rcases Int.units_eq_one_or o with rfl | rfl
  · have conjugate : 0 < seedR (L1.conjSeed p) := by rwa [L1.seedR_conj]
    obtain ⟨K,hK⟩ := L1.matchedExistence ⟨L1.conjSeed p,conjugate⟩
    refine ⟨⟨conjM K.1,isHadamard_conjM K.2⟩,?_⟩
    simpa only [neg_neg,conjSeed_conjSeed] using conj_matchedO ((matchedO_neg_iff conjugate K).2 hK)
  · obtain ⟨K,hK⟩ := L1.matchedExistence ⟨p,pos⟩
    exact ⟨K,(matchedO_neg_iff pos K).2 hK⟩

#print axioms original
#print axioms both
run_cmd do
  for n in #[``original,``both] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end MUB6Joint.FourierMatched
