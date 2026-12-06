import MUB6Joint.Mixed.Core
import MUB6Joint.SeedBallFrame
import MUB6Joint.SeedThreeC1
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeed0003BallFrame
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace MUB6Joint.Seed3BallShell
open Matrix Hadamard6 NoFourMUBs NoFourMUBs.Step2 NoFourMUBs.SeedAtlas
open QatlibOpenQuestions.MUB6.SeedAtlas
open QatlibOpenQuestions.MUB6.TangentGram
open MUB6Joint.GenericSeedC1 (convertMatrix)
open MUB6Joint.GenericSeedC1.Seed3
open BallFrame.Seed3 (frame checked)

noncomputable def P : RMat6 := convertMatrix sourcePhase
noncomputable def U : Fin 4 → RMat6 := fun k => convertMatrix (sourceDirections k)
noncomputable def t : ℝ := (frame.t:ℝ)/frame.den
noncomputable def lamF : ℝ := (frame.lam:ℝ)/frame.den

theorem frame_entries (k : Fin 4) (i j : I6) : U k i j =
    (frame.u (finSumFinEquiv i) (finSumFinEquiv j) k:ℝ)/frame.den := by
  let e : I6 ≃ Fin 6 := finSumFinEquiv
  have h := congrArg (fun x : ℚ => (x:ℝ)) (BallFrame.Seed3.source_entries (e i) (e j) k)
  change (SourceData.Seed3.storedU k (e i) (e j):ℝ) = _
  simpa only [Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast] using h

/-- The actual original seed ball, with all source and C1 fields checked.
The remaining local exclusion method is an explicit parameter. -/
noncomputable def ball
    (method : Mixed.LocalMethod P U (SourceData.Seed3.radius:ℝ) (SourceData.Seed3.budget:ℝ) t lamF) :
    Mixed.SeedBallCert where
  theta0 := sourceTheta
  Mth := sourceMatrix
  r := SourceData.Seed3.radius
  o := 1
  P := P
  U := U
  n := SourceData.Seed3.budget
  t := t
  lamF := lamF
  hMth := BallFrame.Seed3.invertible
  ht0 := (SeedBallFrame.bounds frame checked U frame_entries).1
  hF0 := (SeedBallFrame.bounds frame checked U frame_entries).2.1
  hcol := (SeedBallFrame.bounds frame checked U frame_entries).2.2.1
  hfrob := (SeedBallFrame.bounds frame checked U frame_entries).2.2.2
  hC1 := hC1
  method := method

#print axioms ball
run_cmd do
  for ax in ← Lean.collectAxioms ``ball do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end MUB6Joint.Seed3BallShell
