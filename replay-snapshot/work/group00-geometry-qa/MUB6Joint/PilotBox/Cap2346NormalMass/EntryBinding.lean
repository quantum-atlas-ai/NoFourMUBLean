import MUB6Joint.PilotBox.Cap2346NormalMass.Channel00
import MUB6Joint.PilotBox.Cap2346NormalMass.Channel01
import MUB6Joint.PilotBox.Cap2346NormalMass.Channel02
import MUB6Joint.PilotBox.Cap2346NormalMass.Channel03
import MUB6Joint.PilotBox.Cap2346NormalMass.Channel04
import MUB6Joint.PilotBox.Cap2346NormalMass.Channel05
import MUB6Joint.PilotBox.Cap2346NormalMass.Channel06
import MUB6Joint.PilotBox.Cap2346NormalMass.Channel07
import MUB6Joint.PilotBox.Cap2346NormalMass.Channel08
import MUB6Joint.PilotBox.Cap2346NormalMass.Channel09
import MUB6Joint.PilotBox.Cap2346NormalMass.Channel10
import MUB6Joint.PilotBox.Cap2346NormalMass.Channel11
import MUB6Joint.PilotBox.Cap2346NormalMass.Channel12
import MUB6Joint.PilotBox.Cap2346NormalMass.Channel13
import MUB6Joint.PilotBox.Cap2346NormalMass.Channel14
import MUB6Joint.PilotBox.Cap2346NormalMass.Channel15
import MUB6Joint.PilotBox.Cap2346NormalMass.Channel16
import MUB6Joint.PilotBox.Cap2346NormalMass.Channel17
import MUB6Joint.PilotBox.Cap2346NormalMass.Channel18
import MUB6Joint.PilotBox.Cap2346NormalMass.Channel19
import MUB6Joint.PilotBox.Cap2346NormalMass.Channel20
import MUB6Joint.PilotBox.Cap2346NormalMass.Channel21
import MUB6Joint.PilotBox.Cap2346NormalMass.Channel22
import MUB6Joint.PilotBox.Cap2346NormalMass.Channel23
import MUB6Joint.PilotBox.Cap2346NormalMass.Channel24
import MUB6Joint.PilotBox.Cap2346NormalMass.Channel25
import MUB6Joint.PilotBox.Cap2346NormalMass.Channel26
import MUB6Joint.PilotBox.Cap2346NormalMass.Channel27
import MUB6Joint.PilotBox.Cap2346NormalMass.Channel28
import MUB6Joint.PilotBox.Cap2346NormalMass.Channel29
import MUB6Joint.PilotBox.Cap2346NormalMass.Projection00
import MUB6Joint.PilotBox.Cap2346NormalMass.Projection01
import MUB6Joint.PilotBox.Cap2346NormalMass.Projection02
import MUB6Joint.PilotBox.Cap2346NormalMass.Projection03
import MUB6Joint.PilotBox.Cap2346NormalMass.Projection04
import MUB6Joint.PilotBox.Cap2346NormalMass.Projection05
import MUB6Joint.PilotBox.Cap2346NormalMass.Projection06
import MUB6Joint.PilotBox.Cap2346NormalMass.Projection07
import MUB6Joint.PilotBox.Cap2346NormalMass.Projection08
import MUB6Joint.PilotBox.Cap2346NormalMass.Projection09
import MUB6Joint.PilotBox.Cap2346NormalMass.Projection10
import MUB6Joint.PilotBox.Cap2346NormalMass.Projection11
import MUB6Joint.PilotBox.Cap2346NormalMass.Projection12
import MUB6Joint.PilotBox.Cap2346NormalMass.Projection13
import MUB6Joint.PilotBox.Cap2346NormalMass.Projection14
import MUB6Joint.PilotBox.Cap2346NormalMass.Projection15
import MUB6Joint.PilotBox.Cap2346NormalMass.Projection16
import MUB6Joint.PilotBox.Cap2346NormalMass.Projection17
import MUB6Joint.PilotBox.Cap2346NormalMass.Projection18
import MUB6Joint.PilotBox.Cap2346NormalMass.Projection19
import MUB6Joint.PilotBox.Cap2346NormalMass.Projection20
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346NormalMass
open scoped BigOperators

open MixedCoefficient (quarter)

private theorem channels (b : Fin 21) : ∀ p : Fin 30, ChannelBlock p b = true := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  exact ⟨channel00 b, channel01 b, channel02 b, channel03 b,
    channel04 b, channel05 b, channel06 b, channel07 b,
    channel08 b, channel09 b, channel10 b, channel11 b,
    channel12 b, channel13 b, channel14 b, channel15 b,
    channel16 b, channel17 b, channel18 b, channel19 b,
    channel20 b, channel21 b, channel22 b, channel23 b,
    channel24 b, channel25 b, channel26 b, channel27 b,
    channel28 b, channel29 b, True.intro⟩

private theorem projection (b : Fin 21) : ∀ i : Fin 21, ProjectBlock i b = true := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  exact ⟨projection00 b, projection01 b, projection02 b, projection03 b,
    projection04 b, projection05 b, projection06 b, projection07 b,
    projection08 b, projection09 b, projection10 b, projection11 b,
    projection12 b, projection13 b, projection14 b, projection15 b,
    projection16 b, projection17 b, projection18 b, projection19 b,
    projection20 b, True.intro⟩

/-- Exact midpoint and width binding of the physical normal Hessian at the published center. -/
theorem entry_checked (i : Fin 21) (j : Fin 441) : entryMatches i j := by
  obtain ⟨⟨b,k⟩,rfl⟩ := (MixedTensor.order 21 21).surjective j
  have pc (p : Fin 30) :
      ProjectionChannels.rowMid centerTables gridProducts quarter p (MixedTensor.order 21 21 (b,k)) =
        atEntry channelMids p.val (MixedTensor.order 21 21 (b,k)).val ∧
      ProjectionChannels.rowWidth centerTables gridProducts quarter p (MixedTensor.order 21 21 (b,k)) =
        atEntry channelWidths p.val (MixedTensor.order 21 21 (b,k)).val := by
    have h : ChannelMatches p (MixedTensor.order 21 21 (b,k)) :=
      of_decide_eq_true ((List.all_eq_true.mp (channels b p)) k (List.mem_ofFn.mpr ⟨k,rfl⟩))
    exact original_channels h
  have cert : ProjectMatches i (MixedTensor.order 21 21 (b,k)) :=
    of_decide_eq_true ((List.all_eq_true.mp (projection b i)) k (List.mem_ofFn.mpr ⟨k,rfl⟩))
  unfold entryMatches
  rw [ProjectionChannels.midpoint, ProjectionChannels.width]
  simpa only [fun p => (pc p).1, fun p => (pc p).2] using cert

#print axioms entry_checked
run_cmd do
  for ax in ← Lean.collectAxioms ``entry_checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.Cap2346NormalMass
