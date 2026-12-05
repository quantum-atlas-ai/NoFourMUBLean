import MUB6Joint.SideSigns.Native
import MUB6Joint.SideSigns.Pilot
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.SideSigns.Pilot
open NoFourMUBs NoFourMUBs.SeedAtlas NoFourMUBs.Step2 Hadamard6
open QatlibOpenQuestions.MUB6.FourierSeedReuse

/-- Original matchedness and strictness of every dephased Hadamard representative having
the prescribed corner and lying inside one of the four original published phase enclosures. -/
theorem matches_in_tube (i : Fin 4) (Q : RMat6) (N : Matrix I6 I6 ℤ) (w : Fin 4 → ℝ)
    (hw : wnorm w ≤ ((Group00.records.get i).2.val.radius:ℝ))
    (hn : frob (Q - MixedFourier.center (Group00.records.get i).2.val -
      tang (MixedFourier.dirs (Group00.records.get i).2.val) w - wind N) ≤
      ((Group00.records.get i).2.val.normal:ℝ))
    {D : Mat6} {p : Seed} (had : Hadamard6.IsHadamard D) (deph : Dephased D)
    (lead : leadingBlock D = seedCorner p) (eqv : RowColEquiv D (phaseMat Q)) :
    0 < seedR p ∧ RepO 1 p (phaseMat Q) := by
  let s := (Group00.records.get i).2.val
  let ν := Q - MixedFourier.center s - tang (MixedFourier.dirs s) w - wind N
  let Y := MixedFourier.center s + tang (MixedFourier.dirs s) w + ν
  have eq : Q = Y + wind N := by dsimp [Y,ν]; abel
  have phase : phaseMat Q = phaseMat Y := by rw [eq, wind, phaseMat_add_winding]
  apply matched_from_physical had deph lead eqv
  · have h := raw_side s false w ν hw hn (signs i false)
    change (1:ℝ)/20 < 1*(psi (rightBlock (phaseMat Y))).im at h
    rw [phase]
    linarith only [h]
  · have h := raw_side s true w ν hw hn (signs i true)
    change (1:ℝ)/20 < -1*(psi (lowerBlock (phaseMat Y))).im at h
    rw [phase]
    linarith only [h]

#print axioms matches_in_tube
run_cmd do
  for ax in ← Lean.collectAxioms ``matches_in_tube do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end MUB6Joint.SideSigns.Pilot
