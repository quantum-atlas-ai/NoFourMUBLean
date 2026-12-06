import MUB6Joint.Seed3BallShell
import MUB6Joint.SeedThreeC1Audit
import Mathlib.Tactic.NormNum
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
namespace MUB6Joint.Seed3BallShellAudit
open Matrix Hadamard6 NoFourMUBs NoFourMUBs.Step2 NoFourMUBs.SeedAtlas NoFourMUBs.StageC
open QatlibOpenQuestions.MUB6.SeedAtlas
open QatlibOpenQuestions.MUB6.SeedSide (rationalPoint)
open NormalGram (lift)
open MUB6Joint.GenericSeedC1 (convertMatrix)
open MUB6Joint.Seed3BallShell (ball)

/-- The remaining exclusion is on the released affine chart with its original scaled frame norms. -/
abbrev PublishedMethod := Mixed.LocalMethod
  (convertMatrix (lift SourceData.Seed3.storedPhase))
  (fun k => convertMatrix (lift (SourceData.Seed3.storedU k)))
  (SourceData.Seed3.radius : ℝ) (SourceData.Seed3.budget : ℝ)
  (((326310653658633664 : ℤ) : ℝ) / ((576460752303423488 : ℕ) : ℝ))
  (((576460752304000256 : ℤ) : ℝ) / ((576460752303423488 : ℕ) : ℝ))

/-- All fields name the original source independently of the shell constructor. -/
theorem source_exact (method : PublishedMethod) :
    (ball method).theta0 = rationalPoint SourceData.Seed3.theta ∧
    (ball method).Mth = lift SourceData.Seed3.frame ∧
    (ball method).r = (SourceData.Seed3.radius : ℝ) ∧
    (ball method).n = (SourceData.Seed3.budget : ℝ) ∧
    (ball method).P = convertMatrix (lift SourceData.Seed3.storedPhase) ∧
    (ball method).U = (fun k => convertMatrix (lift (SourceData.Seed3.storedU k))) ∧
    (ball method).o = 1 ∧
    (ball method).t = (5098603963416151 : ℝ) / 9007199254740992 ∧
    (ball method).lamF = (2251799813687501 : ℝ) / 2251799813685248 ∧
    (ball method).method = method := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_,rfl⟩
  · change ((326310653658633664 : ℤ) : ℝ) / ((576460752303423488 : ℕ) : ℝ) = _
    norm_num
  · change ((576460752304000256 : ℤ) : ℝ) / ((576460752303423488 : ℕ) : ℝ) = _
    norm_num

/-- The checked norm inequalities on the actual stored directions use the original rational bounds. -/
theorem source_norms (method : PublishedMethod) :
    (∀ (w : Fin 4 → ℝ) (i : I6), colnorm
      (tang (fun k => convertMatrix (lift (SourceData.Seed3.storedU k))) w) i ≤
        ((5098603963416151 : ℝ) / 9007199254740992) * wnorm w) ∧
    (∀ w : Fin 4 → ℝ, frob
      (tang (fun k => convertMatrix (lift (SourceData.Seed3.storedU k))) w) ≤
        ((2251799813687501 : ℝ) / 2251799813685248) * wnorm w) := by
  obtain ⟨_, _, _, _, _, _, _, ht, hF, _⟩ := source_exact method
  constructor
  · intro w i
    have h := (ball method).hcol w i
    rw [ht] at h
    exact h
  · intro w
    have h := (ball method).hfrob w
    rw [hF] at h
    exact h

/-- Apply the shell at an original matched matrix; this consumes its explicit local method. -/
theorem source_excludes (method : PublishedMethod) {K : Mat6}
    (hK : Hadamard6.IsHadamard K) (w : Fin 4 → ℝ) (hw : wnorm w ≤ (SourceData.Seed3.radius : ℝ))
    (hm : MatchedO 1 (seedOf (rationalPoint SourceData.Seed3.theta +
      lift SourceData.Seed3.frame *ᵥ w)) K) : ¬ QuartetEdge K :=
  (ball method).excludes ⟨hK, w, hw, hm⟩

#print axioms source_exact
#print axioms source_norms
#print axioms source_excludes
run_cmd do
  for n in [``source_exact, ``source_norms, ``source_excludes, ``MUB6Joint.Seed3BallShell.ball,
      ``MUB6Joint.SeedThreeC1Audit.source_exact] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {n}"
end MUB6Joint.Seed3BallShellAudit
