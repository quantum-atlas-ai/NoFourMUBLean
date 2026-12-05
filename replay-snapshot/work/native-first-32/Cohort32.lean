import MUB6Joint.Seed0Native.Slab00_00
import MUB6Joint.Seed0Native.Slab00_01
import MUB6Joint.Seed0Native.Slab00_02
import MUB6Joint.Seed0Native.Slab00_03
import MUB6Joint.Seed0Native.Slab00_04
import MUB6Joint.Seed0Native.Slab00_05
import MUB6Joint.Seed0Native.Slab00_06
import MUB6Joint.Seed0Native.Slab00_07
import MUB6Joint.Seed0Native.Slab00_08
import MUB6Joint.Seed0Native.Slab00_09
import MUB6Joint.Seed0Native.Slab00_10
import MUB6Joint.Seed0Native.Slab00_11
import MUB6Joint.Seed0Native.Slab01_00
import MUB6Joint.Seed0Native.Slab01_03
import MUB6Joint.Seed0Native.Slab01_04
import MUB6Joint.Seed0Native.Slab01_06
import MUB6Joint.Seed0Native.Slab02_05
import MUB6Joint.Seed0Native.Slab02_06
import MUB6Joint.Seed0Native.Slab04_00
import MUB6Joint.Seed0Native.Slab04_01
import MUB6Joint.Seed0Native.Slab05_01
import MUB6Joint.Seed0Native.Slab05_02
import MUB6Joint.Seed0Native.Slab06_03
import MUB6Joint.Seed0Native.Slab07_04
import MUB6Joint.Seed0Native.Slab08_05
import MUB6Joint.Seed0Native.Slab08_07
import MUB6Joint.Seed0Native.Slab10_00
import MUB6Joint.Seed0Native.Slab10_05
import MUB6Joint.Seed0Native.Slab10_10
import MUB6Joint.Seed0Native.Slab11_00
import MUB6Joint.Seed0Native.Slab11_01
import MUB6Joint.Seed0Native.Slab11_02
import MUB6Joint.HintCover
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Cohort32
open Hadamard6 NoFourMUBs NoFourMUBs.StageC
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

/-- Root coordinates together with the full packed first-seed sub-tree replay. -/
structure Window where
  first : Fin L1.length
  second : Fin L2.length
  checked : ∃ hs, subL cfg t2cfg HintOwners.hinted (L1.get first) (L2.get second) L3 L4 L5 hs = true

/-- Thirty-two independently compiled pairs of original coarse roots. -/
noncomputable def windows : List Window :=
  [⟨⟨0, by change 0 < 12; decide⟩, ⟨0, by change 0 < 12; decide⟩, ⟨_, Slab00_00.checked⟩⟩,
   ⟨⟨0, by change 0 < 12; decide⟩, ⟨1, by change 1 < 12; decide⟩, ⟨_, Slab00_01.checked⟩⟩,
   ⟨⟨0, by change 0 < 12; decide⟩, ⟨2, by change 2 < 12; decide⟩, ⟨_, Slab00_02.checked⟩⟩,
   ⟨⟨0, by change 0 < 12; decide⟩, ⟨3, by change 3 < 12; decide⟩, ⟨_, Slab00_03.checked⟩⟩,
   ⟨⟨0, by change 0 < 12; decide⟩, ⟨4, by change 4 < 12; decide⟩, ⟨_, Slab00_04.checked⟩⟩,
   ⟨⟨0, by change 0 < 12; decide⟩, ⟨5, by change 5 < 12; decide⟩, ⟨_, Slab00_05.checked⟩⟩,
   ⟨⟨0, by change 0 < 12; decide⟩, ⟨6, by change 6 < 12; decide⟩, ⟨_, Slab00_06.checked⟩⟩,
   ⟨⟨0, by change 0 < 12; decide⟩, ⟨7, by change 7 < 12; decide⟩, ⟨_, Slab00_07.checked⟩⟩,
   ⟨⟨0, by change 0 < 12; decide⟩, ⟨8, by change 8 < 12; decide⟩, ⟨_, Slab00_08.checked⟩⟩,
   ⟨⟨0, by change 0 < 12; decide⟩, ⟨9, by change 9 < 12; decide⟩, ⟨_, Slab00_09.checked⟩⟩,
   ⟨⟨0, by change 0 < 12; decide⟩, ⟨10, by change 10 < 12; decide⟩, ⟨_, Slab00_10.checked⟩⟩,
   ⟨⟨0, by change 0 < 12; decide⟩, ⟨11, by change 11 < 12; decide⟩, ⟨_, Slab00_11.checked⟩⟩,
   ⟨⟨1, by change 1 < 12; decide⟩, ⟨0, by change 0 < 12; decide⟩, ⟨_, Slab01_00.checked⟩⟩,
   ⟨⟨1, by change 1 < 12; decide⟩, ⟨3, by change 3 < 12; decide⟩, ⟨_, Slab01_03.checked⟩⟩,
   ⟨⟨1, by change 1 < 12; decide⟩, ⟨4, by change 4 < 12; decide⟩, ⟨_, Slab01_04.checked⟩⟩,
   ⟨⟨1, by change 1 < 12; decide⟩, ⟨6, by change 6 < 12; decide⟩, ⟨_, Slab01_06.checked⟩⟩,
   ⟨⟨2, by change 2 < 12; decide⟩, ⟨5, by change 5 < 12; decide⟩, ⟨_, Slab02_05.checked⟩⟩,
   ⟨⟨2, by change 2 < 12; decide⟩, ⟨6, by change 6 < 12; decide⟩, ⟨_, Slab02_06.checked⟩⟩,
   ⟨⟨4, by change 4 < 12; decide⟩, ⟨0, by change 0 < 12; decide⟩, ⟨_, Slab04_00.checked⟩⟩,
   ⟨⟨4, by change 4 < 12; decide⟩, ⟨1, by change 1 < 12; decide⟩, ⟨_, Slab04_01.checked⟩⟩,
   ⟨⟨5, by change 5 < 12; decide⟩, ⟨1, by change 1 < 12; decide⟩, ⟨_, Slab05_01.checked⟩⟩,
   ⟨⟨5, by change 5 < 12; decide⟩, ⟨2, by change 2 < 12; decide⟩, ⟨_, Slab05_02.checked⟩⟩,
   ⟨⟨6, by change 6 < 12; decide⟩, ⟨3, by change 3 < 12; decide⟩, ⟨_, Slab06_03.checked⟩⟩,
   ⟨⟨7, by change 7 < 12; decide⟩, ⟨4, by change 4 < 12; decide⟩, ⟨_, Slab07_04.checked⟩⟩,
   ⟨⟨8, by change 8 < 12; decide⟩, ⟨5, by change 5 < 12; decide⟩, ⟨_, Slab08_05.checked⟩⟩,
   ⟨⟨8, by change 8 < 12; decide⟩, ⟨7, by change 7 < 12; decide⟩, ⟨_, Slab08_07.checked⟩⟩,
   ⟨⟨10, by change 10 < 12; decide⟩, ⟨0, by change 0 < 12; decide⟩, ⟨_, Slab10_00.checked⟩⟩,
   ⟨⟨10, by change 10 < 12; decide⟩, ⟨5, by change 5 < 12; decide⟩, ⟨_, Slab10_05.checked⟩⟩,
   ⟨⟨10, by change 10 < 12; decide⟩, ⟨10, by change 10 < 12; decide⟩, ⟨_, Slab10_10.checked⟩⟩,
   ⟨⟨11, by change 11 < 12; decide⟩, ⟨0, by change 0 < 12; decide⟩, ⟨_, Slab11_00.checked⟩⟩,
   ⟨⟨11, by change 11 < 12; decide⟩, ⟨1, by change 1 < 12; decide⟩, ⟨_, Slab11_01.checked⟩⟩,
   ⟨⟨11, by change 11 < 12; decide⟩, ⟨2, by change 2 < 12; decide⟩, ⟨_, Slab11_02.checked⟩⟩]

/-- Original two-dimensional coordinates in the order of the admitted windows. -/
noncomputable def positions := windows.map (fun w => (w.first, w.second))

/-- Exactly 112 published pairs of phase roots still lie outside this cohort. -/
theorem remaining_count : (((List.finRange L1.length).flatMap (fun i =>
    (List.finRange L2.length).map (fun j => (i,j)))).filter (fun p => !(positions.contains p))).length = 112 := by
  decide +kernel

/-- The exact arithmetic still required by the original finite tree. -/
def Remaining : Prop := ∀ (i : Fin L1.length) (j : Fin L2.length), (i,j) ∉ positions →
  ∃ hs, subL cfg t2cfg HintOwners.hinted (L1.get i) (L2.get j) L3 L4 L5 hs = true

/-- All original coarse windows are covered by the retained proofs and the 112 additional sub-tree decisions. -/
theorem all_checks (rest : Remaining) : HintCover.Checks := by
  intro a ha b hb
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ha
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hb
  by_cases h : (i,j) ∈ positions
  · obtain ⟨v, _, hv⟩ := List.mem_map.mp h
    have hi := congrArg Prod.fst hv
    have hj := congrArg Prod.snd hv
    change v.first = i at hi
    change v.second = j at hj
    rw [← hi, ← hj]
    exact v.checked
  · exact rest i j h

/-- Continuous ray classification at the four published bounds on every real phase vector of a retained window. -/
theorem classified (i : Fin windows.length) (β : I6 → ℝ) (h0 : β j0 = 0)
    (h1 : |β m1 - (L1.get (windows.get i).first).k/192| ≤ 2^3/192)
    (h2 : |β m2 - (L2.get (windows.get i).second).k/192| ≤ 2^3/192)
    (cube : ∀ j, 0 ≤ β j ∧ β j ≤ 1) :
    ∃ (u : I6 → ℝ) (a : ℝ), u j0 = 0 ∧ 0 ≤ a ∧ (∀ j, |β j-u j| ≤ a) ∧
      ((∀ δ, Admissible (Tmat tcfg2 tq2) tq2.rHbar tq2.nbar pq.rbar pq.rFbar δ →
        LeafRej ((1/(2*Real.pi)) • Pmat tab.pq) δ u a) ∨ HintOwners.Labelled u a) := by
  obtain ⟨hs, ok⟩ := (windows.get i).checked
  exact HintCover.closed_sub _ _ (List.get_mem _ _) (List.get_mem _ _) hs ok β h0 h1 h2 cube

#print axioms remaining_count
#print axioms all_checks
#print axioms classified
run_cmd do
  for decl in #[``remaining_count, ``all_checks, ``classified] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end MUB6Joint.Seed0Native.Cohort32
