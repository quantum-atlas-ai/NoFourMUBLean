import MUB6Joint.FirstArithmetic.Parts.Slab09_06.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab09_06
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_9.v).add T2_6.v).add v.v) T1_9 T2_6 v L4 L5

noncomputable def run_root_0 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_9.v).add T2_6.v).add T3_0.v).add v.v) T1_9 T2_6 T3_0 v L5

theorem ok_root_0_0 : run_root_0 T4_0 suffix0 = some suffix0 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix0
  | decide +kernel

theorem ok_root_0_1 : run_root_0 T4_1 suffix0 = some suffix0 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix0
  | decide +kernel

theorem ok_root_0_2 : run_root_0 T4_2 suffix0 = some suffix0 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix0
  | decide +kernel

theorem ok_root_0_3 : run_root_0 T4_3 suffix0 = some suffix0 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix0
  | decide +kernel

theorem ok_root_0_4 : run_root_0 T4_4 suffix0 = some suffix0 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix0
  | decide +kernel

theorem ok_root_0_5 : run_root_0 T4_5 suffix0 = some suffix0 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix0
  | decide +kernel

theorem ok_root_0_6 : run_root_0 T4_6 suffix0 = some suffix0 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix0
  | decide +kernel

theorem ok_root_0_7 : run_root_0 T4_7 suffix0 = some suffix2 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_7 ([0, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2
  | decide +kernel

noncomputable def run_root_0_8 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_9.v).add T2_6.v).add T3_0.v).add T4_8.v).add v.v) T1_9 T2_6 T3_0 T4_8 v

theorem ok_root_0_8_0 : run_root_0_8 T5_0 suffix2 = some suffix2 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_8 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2
  | decide +kernel

theorem ok_root_0_8_1 : run_root_0_8 T5_1 suffix2 = some suffix2 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_8 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2
  | decide +kernel

theorem ok_root_0_8_2 : run_root_0_8 T5_2 suffix2 = some suffix2 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_8 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2
  | decide +kernel

theorem ok_root_0_8_3 : run_root_0_8 T5_3 suffix2 = some suffix2 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_8 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2
  | decide +kernel

theorem ok_root_0_8_4 : run_root_0_8 T5_4 suffix2 = some suffix2 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_8 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2
  | decide +kernel

theorem ok_root_0_8_5 : run_root_0_8 T5_5 suffix2 = some suffix2 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_8 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2
  | decide +kernel

theorem ok_root_0_8_6 : run_root_0_8 T5_6 suffix2 = some suffix2 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_8 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2
  | decide +kernel

theorem ok_root_0_8_7 : run_root_0_8 T5_7 suffix2 = some suffix3 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_8 T5_7 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3
  | decide +kernel

theorem ok_root_0_8_8_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_6.l.v).add T3_0.l.v).add T4_8.l.v).add T5_8.l.v) T1_9.l T2_6.l T3_0.l T4_8.l T5_8.l suffix4 = some suffix5 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_6.l.v).add T3_0.l.v).add T4_8.l.v).add T5_8.l.v) T1_9.l T2_6.l T3_0.l T4_8.l T5_8.l ([1124317314471274194] ++ tail) = some tail from by
      intro tail
      rfl) suffix5
  | decide +kernel

theorem ok_root_0_8_8_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_6.l.v).add T3_0.l.v).add T4_8.l.v).add T5_8.r.v) T1_9.l T2_6.l T3_0.l T4_8.l T5_8.r suffix5 = some suffix6 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_6.l.v).add T3_0.l.v).add T4_8.l.v).add T5_8.r.v) T1_9.l T2_6.l T3_0.l T4_8.l T5_8.r ([1597080427919542250] ++ tail) = some tail from by
      intro tail
      rfl) suffix6
  | decide +kernel

theorem ok_root_0_8_8_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_6.l.v).add T3_0.l.v).add T4_8.r.v).add T5_8.l.v) T1_9.l T2_6.l T3_0.l T4_8.r T5_8.l suffix6 = some suffix7 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_6.l.v).add T3_0.l.v).add T4_8.r.v).add T5_8.l.v) T1_9.l T2_6.l T3_0.l T4_8.r T5_8.l ([7654090677258314] ++ tail) = some tail from by
      intro tail
      rfl) suffix7
  | decide +kernel

theorem ok_root_0_8_8_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_6.l.v).add T3_0.l.v).add T4_8.r.v).add T5_8.r.v) T1_9.l T2_6.l T3_0.l T4_8.r T5_8.r suffix7 = some suffix8 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_6.l.v).add T3_0.l.v).add T4_8.r.v).add T5_8.r.v) T1_9.l T2_6.l T3_0.l T4_8.r T5_8.r ([322429592892722846] ++ tail) = some tail from by
      intro tail
      rfl) suffix8
  | decide +kernel

theorem ok_root_0_8_8_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_6.l.v).add T3_0.r.v).add T4_8.l.v).add T5_8.l.v) T1_9.l T2_6.l T3_0.r T4_8.l T5_8.l suffix8 = some suffix8 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_6.l.v).add T3_0.r.v).add T4_8.l.v).add T5_8.l.v) T1_9.l T2_6.l T3_0.r T4_8.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8
  | decide +kernel

theorem ok_root_0_8_8_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_6.l.v).add T3_0.r.v).add T4_8.l.v).add T5_8.r.v) T1_9.l T2_6.l T3_0.r T4_8.l T5_8.r suffix8 = some suffix8 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_6.l.v).add T3_0.r.v).add T4_8.l.v).add T5_8.r.v) T1_9.l T2_6.l T3_0.r T4_8.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8
  | decide +kernel

theorem ok_root_0_8_8_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_6.l.v).add T3_0.r.v).add T4_8.r.v).add T5_8.l.v) T1_9.l T2_6.l T3_0.r T4_8.r T5_8.l suffix8 = some suffix8 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_6.l.v).add T3_0.r.v).add T4_8.r.v).add T5_8.l.v) T1_9.l T2_6.l T3_0.r T4_8.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8
  | decide +kernel

theorem ok_root_0_8_8_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_6.l.v).add T3_0.r.v).add T4_8.r.v).add T5_8.r.v) T1_9.l T2_6.l T3_0.r T4_8.r T5_8.r suffix8 = some suffix9 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_6.l.v).add T3_0.r.v).add T4_8.r.v).add T5_8.r.v) T1_9.l T2_6.l T3_0.r T4_8.r T5_8.r ([1282241671579085194] ++ tail) = some tail from by
      intro tail
      rfl) suffix9
  | decide +kernel

theorem ok_root_0_8_8_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_6.r.v).add T3_0.l.v).add T4_8.l.v).add T5_8.l.v) T1_9.l T2_6.r T3_0.l T4_8.l T5_8.l suffix9 = some suffix9 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_6.r.v).add T3_0.l.v).add T4_8.l.v).add T5_8.l.v) T1_9.l T2_6.r T3_0.l T4_8.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9
  | decide +kernel

theorem ok_root_0_8_8_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_6.r.v).add T3_0.l.v).add T4_8.l.v).add T5_8.r.v) T1_9.l T2_6.r T3_0.l T4_8.l T5_8.r suffix9 = some suffix9 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_6.r.v).add T3_0.l.v).add T4_8.l.v).add T5_8.r.v) T1_9.l T2_6.r T3_0.l T4_8.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9
  | decide +kernel

theorem ok_root_0_8_8_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_6.r.v).add T3_0.l.v).add T4_8.r.v).add T5_8.l.v) T1_9.l T2_6.r T3_0.l T4_8.r T5_8.l suffix9 = some suffix9 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_6.r.v).add T3_0.l.v).add T4_8.r.v).add T5_8.l.v) T1_9.l T2_6.r T3_0.l T4_8.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9
  | decide +kernel

theorem ok_root_0_8_8_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_6.r.v).add T3_0.l.v).add T4_8.r.v).add T5_8.r.v) T1_9.l T2_6.r T3_0.l T4_8.r T5_8.r suffix9 = some suffix9 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_6.r.v).add T3_0.l.v).add T4_8.r.v).add T5_8.r.v) T1_9.l T2_6.r T3_0.l T4_8.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9
  | decide +kernel

theorem ok_root_0_8_8_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_6.r.v).add T3_0.r.v).add T4_8.l.v).add T5_8.l.v) T1_9.l T2_6.r T3_0.r T4_8.l T5_8.l suffix9 = some suffix9 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_6.r.v).add T3_0.r.v).add T4_8.l.v).add T5_8.l.v) T1_9.l T2_6.r T3_0.r T4_8.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9
  | decide +kernel

theorem ok_root_0_8_8_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_6.r.v).add T3_0.r.v).add T4_8.l.v).add T5_8.r.v) T1_9.l T2_6.r T3_0.r T4_8.l T5_8.r suffix9 = some suffix9 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_6.r.v).add T3_0.r.v).add T4_8.l.v).add T5_8.r.v) T1_9.l T2_6.r T3_0.r T4_8.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9
  | decide +kernel

theorem ok_root_0_8_8_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_6.r.v).add T3_0.r.v).add T4_8.r.v).add T5_8.l.v) T1_9.l T2_6.r T3_0.r T4_8.r T5_8.l suffix9 = some suffix9 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_6.r.v).add T3_0.r.v).add T4_8.r.v).add T5_8.l.v) T1_9.l T2_6.r T3_0.r T4_8.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9
  | decide +kernel

theorem ok_root_0_8_8_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_6.r.v).add T3_0.r.v).add T4_8.r.v).add T5_8.r.v) T1_9.l T2_6.r T3_0.r T4_8.r T5_8.r suffix9 = some suffix9 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_6.r.v).add T3_0.r.v).add T4_8.r.v).add T5_8.r.v) T1_9.l T2_6.r T3_0.r T4_8.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9
  | decide +kernel

theorem ok_root_0_8_8_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_6.l.v).add T3_0.l.v).add T4_8.l.v).add T5_8.l.v) T1_9.r T2_6.l T3_0.l T4_8.l T5_8.l suffix9 = some suffix12 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_6.l.v).add T3_0.l.v).add T4_8.l.v).add T5_8.l.v) T1_9.r T2_6.l T3_0.l T4_8.l T5_8.l ([0, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix12
  | decide +kernel

theorem ok_root_0_8_8_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_6.l.v).add T3_0.l.v).add T4_8.l.v).add T5_8.r.v) T1_9.r T2_6.l T3_0.l T4_8.l T5_8.r suffix12 = some suffix20 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_6.l.v).add T3_0.l.v).add T4_8.l.v).add T5_8.r.v) T1_9.r T2_6.l T3_0.l T4_8.l T5_8.r ([0, 9, 1821565895896565690, 13, 9, 2711981670841689858, 2298578441398387518, 3189709628702225914] ++ tail) = some tail from by
      intro tail
      rfl) suffix20
  | decide +kernel

theorem ok_root_0_8_8_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_6.l.v).add T3_0.l.v).add T4_8.r.v).add T5_8.l.v) T1_9.r T2_6.l T3_0.l T4_8.r T5_8.l suffix20 = some suffix30 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_6.l.v).add T3_0.l.v).add T4_8.r.v).add T5_8.l.v) T1_9.r T2_6.l T3_0.l T4_8.r T5_8.l ([0, 574632973133997506, 21, 574940320994272338, 7601537667393002, 1271785338702062722, 519798945277363626, 1344132774313648718, 357897679154500334, 230745318385989146] ++ tail) = some tail from by
      intro tail
      rfl) suffix30
  | decide +kernel

theorem ok_root_0_8_8_b19_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_6.l.l.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_9.r.l T2_6.l.l T3_0.l.l T4_8.r.l T5_8.r.l suffix31 = some suffix32 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_6.l.l.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_9.r.l T2_6.l.l T3_0.l.l T4_8.r.l T5_8.r.l ([235309159224257594] ++ tail) = some tail from by
      intro tail
      rfl) suffix32
  | decide +kernel

theorem ok_root_0_8_8_b19_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_6.l.l.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_9.r.l T2_6.l.l T3_0.l.l T4_8.r.l T5_8.r.r suffix32 = some suffix47 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_6.l.l.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_9.r.l T2_6.l.l T3_0.l.l T4_8.r.l T5_8.r.r ([0, 9, 178781780379928850, 124614593440541966, 35101187160492170, 13, 9, 9, 637392770429381090, 1307592802516217854, 1016133865743877874, 13, 502776293371529514, 1758523720200621542, 439373651006688050] ++ tail) = some tail from by
      intro tail
      rfl) suffix47
  | decide +kernel

theorem ok_root_0_8_8_b19_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_6.l.l.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_9.r.l T2_6.l.l T3_0.l.l T4_8.r.r T5_8.r.l suffix47 = some suffix60 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_6.l.l.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_9.r.l T2_6.l.l T3_0.l.l T4_8.r.r T5_8.r.l ([0, 21, 7939818015229858, 21, 21, 196383673050114146, 21, 160785661251495338, 25633322598115202, 21, 7504900810164530, 7390010796083402, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix60
  | decide +kernel

theorem ok_root_0_8_8_b19_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_6.l.l.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_9.r.l T2_6.l.l T3_0.l.l T4_8.r.r T5_8.r.r suffix60 = some suffix76 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_6.l.l.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_9.r.l T2_6.l.l T3_0.l.l T4_8.r.r T5_8.r.r ([0, 7610084768664202, 7948059822688794, 377044534806515294, 7812084966402954, 1, 33849131177938166, 1, 6740009873710886, 7354212000296046, 1722381251830280190, 7196487089745646, 1794404378252120062, 6949222153195094, 1, 105905963636330494] ++ tail) = some tail from by
      intro tail
      rfl) suffix76
  | decide +kernel

theorem ok_root_0_8_8_b19_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_6.l.l.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_9.r.l T2_6.l.l T3_0.l.r T4_8.r.l T5_8.r.l suffix76 = some suffix77 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_6.l.l.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_9.r.l T2_6.l.l T3_0.l.r T4_8.r.l T5_8.r.l ([872062726852855314] ++ tail) = some tail from by
      intro tail
      rfl) suffix77
  | decide +kernel

theorem ok_root_0_8_8_b19_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_6.l.l.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_9.r.l T2_6.l.l T3_0.l.r T4_8.r.l T5_8.r.r suffix77 = some suffix78 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_6.l.l.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_9.r.l T2_6.l.l T3_0.l.r T4_8.r.l T5_8.r.r ([1902981956282124722] ++ tail) = some tail from by
      intro tail
      rfl) suffix78
  | decide +kernel

theorem ok_root_0_8_8_b19_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_6.l.l.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_9.r.l T2_6.l.l T3_0.l.r T4_8.r.r T5_8.r.l suffix78 = some suffix97 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_6.l.l.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_9.r.l T2_6.l.l T3_0.l.r T4_8.r.r T5_8.r.l ([0, 21, 8229560687068922, 21, 13, 5, 89039873249821842, 8044800010577498, 21, 7882488322484306, 5, 215596646132094226, 5, 8343471189800746, 5, 7776287094376434, 7635995753933202, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix97
  | decide +kernel

theorem ok_root_0_8_8_b19_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_6.l.l.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_9.r.l T2_6.l.l T3_0.l.r T4_8.r.r T5_8.r.r suffix97 = some suffix120 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_6.l.l.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_9.r.l T2_6.l.l T3_0.l.r T4_8.r.r T5_8.r.r ([0, 89381507062172050, 13, 8193963088161602, 890472483288698526, 13, 521674293729622586, 13, 692243732114774682, 2101069969431273070, 52829341405544110, 2055911428575801342, 1453360864545954034, 13, 1160688460814195554, 2407473072697843406, 907985505418943442, 13, 394575147353538374, 2118706693770555390, 13, 1281925010914147390, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix120
  | decide +kernel

theorem ok_root_0_8_8_b19_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_6.l.r.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_9.r.l T2_6.l.r T3_0.l.l T4_8.r.l T5_8.r.l suffix120 = some suffix120 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_6.l.r.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_9.r.l T2_6.l.r T3_0.l.l T4_8.r.l T5_8.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix120
  | decide +kernel

theorem ok_root_0_8_8_b19_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_6.l.r.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_9.r.l T2_6.l.r T3_0.l.l T4_8.r.l T5_8.r.r suffix120 = some suffix120 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_6.l.r.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_9.r.l T2_6.l.r T3_0.l.l T4_8.r.l T5_8.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix120
  | decide +kernel

theorem ok_root_0_8_8_b19_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_6.l.r.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_9.r.l T2_6.l.r T3_0.l.l T4_8.r.r T5_8.r.l suffix120 = some suffix120 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_6.l.r.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_9.r.l T2_6.l.r T3_0.l.l T4_8.r.r T5_8.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix120
  | decide +kernel

theorem ok_root_0_8_8_b19_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_6.l.r.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_9.r.l T2_6.l.r T3_0.l.l T4_8.r.r T5_8.r.r suffix120 = some suffix120 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_6.l.r.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_9.r.l T2_6.l.r T3_0.l.l T4_8.r.r T5_8.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix120
  | decide +kernel

theorem ok_root_0_8_8_b19_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_6.l.r.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_9.r.l T2_6.l.r T3_0.l.r T4_8.r.l T5_8.r.l suffix120 = some suffix120 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_6.l.r.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_9.r.l T2_6.l.r T3_0.l.r T4_8.r.l T5_8.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix120
  | decide +kernel

theorem ok_root_0_8_8_b19_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_6.l.r.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_9.r.l T2_6.l.r T3_0.l.r T4_8.r.l T5_8.r.r suffix120 = some suffix120 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_6.l.r.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_9.r.l T2_6.l.r T3_0.l.r T4_8.r.l T5_8.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix120
  | decide +kernel

theorem ok_root_0_8_8_b19_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_6.l.r.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_9.r.l T2_6.l.r T3_0.l.r T4_8.r.r T5_8.r.l suffix120 = some suffix121 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_6.l.r.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_9.r.l T2_6.l.r T3_0.l.r T4_8.r.r T5_8.r.l ([6843849359391410] ++ tail) = some tail from by
      intro tail
      rfl) suffix121
  | decide +kernel

theorem ok_root_0_8_8_b19_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_6.l.r.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_9.r.l T2_6.l.r T3_0.l.r T4_8.r.r T5_8.r.r suffix121 = some suffix122 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_6.l.r.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_9.r.l T2_6.l.r T3_0.l.r T4_8.r.r T5_8.r.r ([1443007862949740094] ++ tail) = some tail from by
      intro tail
      rfl) suffix122
  | decide +kernel

theorem ok_root_0_8_8_b19_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_6.l.l.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_9.r.r T2_6.l.l T3_0.l.l T4_8.r.l T5_8.r.l suffix122 = some suffix147 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_6.l.l.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_9.r.r T2_6.l.l T3_0.l.l T4_8.r.l T5_8.r.l ([0, 9, 9, 9, 9, 9, 9, 9, 1211755220757027422, 17, 9, 9, 9, 9, 17, 17, 17, 9, 9, 9, 2094180139933616210, 17, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix147
  | decide +kernel

theorem ok_root_0_8_8_b19_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_6.l.l.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_9.r.r T2_6.l.l T3_0.l.l T4_8.r.l T5_8.r.r suffix147 = some suffix171 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_6.l.l.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_9.r.r T2_6.l.l T3_0.l.l T4_8.r.l T5_8.r.r ([0, 9, 9, 1541108384052480818, 2963497990386708478, 1965162166024316570, 3499758712282598582, 1954566962649226606, 3414111909507960830, 17, 9, 1603576144822566430, 3233959128186195966, 17, 17, 17, 17, 3377705668468909682, 4057749236105087826, 2742698056484219470, 3985692053813251462, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix171
  | decide +kernel

theorem ok_root_0_8_8_b19_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_6.l.l.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_9.r.r T2_6.l.l T3_0.l.l T4_8.r.r T5_8.r.l suffix171 = some suffix195 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_6.l.l.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_9.r.r T2_6.l.l T3_0.l.l T4_8.r.r T5_8.r.l ([0, 9, 744987722737944722, 21, 222429866560805650, 592612599588046098, 2399, 196304877580371522, 2383, 9, 447722814160644410, 21, 6264883798461426, 17, 17, 17, 1163875307591844946, 2399, 817010518951200178, 2399, 17, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix195
  | decide +kernel

theorem ok_root_0_8_8_b19_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_6.l.l.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_9.r.r T2_6.l.l T3_0.l.l T4_8.r.r T5_8.r.r suffix195 = some suffix221 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_6.l.l.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_9.r.r T2_6.l.l T3_0.l.l T4_8.r.r T5_8.r.r ([0, 1157836849575034878, 2738819832409722878, 1397064413659955198, 1, 2383, 2103819729350017022, 2383, 2811352131110252542, 17, 1594921934798589950, 2964104490076426238, 1658368865976995838, 1, 17, 17, 17, 17, 2399, 3904627620790013846, 2383, 3571722128511938558, 17, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix221
  | decide +kernel

theorem ok_root_0_8_8_b19_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_6.l.l.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_9.r.r T2_6.l.l T3_0.l.r T4_8.r.l T5_8.r.l suffix221 = some suffix246 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_6.l.l.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_9.r.r T2_6.l.l T3_0.l.r T4_8.r.l T5_8.r.l ([0, 9, 1443861893452087982, 908145404236268238, 1599710532342904754, 5, 5, 1282241672574226870, 5, 5, 952652531122820490, 5, 9, 2253569095397085454, 1461472818438341022, 2467978015745574302, 5, 2488204305098240006, 5, 2398009115633733638, 17, 9, 2054491249489458266, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix246
  | decide +kernel

theorem ok_root_0_8_8_b19_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_6.l.l.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_9.r.r T2_6.l.l T3_0.l.r T4_8.r.l T5_8.r.r suffix246 = some suffix271 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_6.l.l.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_9.r.r T2_6.l.l T3_0.l.r T4_8.r.l T5_8.r.r ([0, 2298999656676767098, 13, 2405968943789713914, 3608526799005719974, 13, 2515462708656862946, 13, 13, 2217363116519889506, 13, 13, 3985971765644882918, 4607345822084299426, 3337172197972396098, 4607214365252369782, 3617894871387337738, 13, 3752756792187156082, 4607908693642320818, 17, 3607388504771328698, 4300943112201797174, 3608346840379947226, 4607556617867582814] ++ tail) = some tail from by
      intro tail
      rfl) suffix271
  | decide +kernel

theorem ok_root_0_8_8_b19_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_6.l.l.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_9.r.r T2_6.l.l T3_0.l.r T4_8.r.r T5_8.r.l suffix271 = some suffix304 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_6.l.l.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_9.r.r T2_6.l.l T3_0.l.r T4_8.r.r T5_8.r.l ([0, 547910390993281950, 2399, 52585015474955450, 2383, 5, 809469281703031630, 8001373655347926, 2407, 412599860104611050, 259045437719500746, 7293709056443978, 6747667785849554, 5, 5, 5, 574710543101720810, 1164191520264659574, 2399, 2411, 2399, 1209631544104308742, 2399, 897388588528825682, 2407, 1060283041465312262, 1612355861361588042, 582796228495345002, 1279028671175285714, 5, 2208233476539282866, 5, 1189541154547300774] ++ tail) = some tail from by
      intro tail
      rfl) suffix304
  | decide +kernel

theorem ok_root_0_8_8_b19_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_6.l.l.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_9.r.r T2_6.l.l T3_0.l.r T4_8.r.r T5_8.r.r suffix304 = some suffix337 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_6.l.l.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_9.r.r T2_6.l.l T3_0.l.r T4_8.r.r T5_8.r.r ([0, 2383, 2383, 2383, 2383, 2407, 3672043488712351246, 2383, 3289308748122881622, 2018870480676208246, 3315613181391560702, 1919871363564265470, 3063601332296110078, 2442947716993407770, 13, 2325695933636935214, 3289079877905792790, 2399, 2399, 2383, 2383, 2399, 2407, 2407, 2407, 3440755880494267774, 4183867530192818174, 1495201160845258298, 3769932600960446462, 3680114411663522730, 4076475639575985630, 1734040563889470682, 3725424009440914982] ++ tail) = some tail from by
      intro tail
      rfl) suffix337
  | decide +kernel

theorem ok_root_0_8_8_b19_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_6.l.r.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_9.r.r T2_6.l.r T3_0.l.l T4_8.r.l T5_8.r.l suffix337 = some suffix338 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_6.l.r.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_9.r.r T2_6.l.r T3_0.l.l T4_8.r.l T5_8.r.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix338
  | decide +kernel

theorem ok_root_0_8_8_b19_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_6.l.r.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_9.r.r T2_6.l.r T3_0.l.l T4_8.r.l T5_8.r.r suffix338 = some suffix339 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_6.l.r.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_9.r.r T2_6.l.r T3_0.l.l T4_8.r.l T5_8.r.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix339
  | decide +kernel

theorem ok_root_0_8_8_b19_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_6.l.r.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_9.r.r T2_6.l.r T3_0.l.l T4_8.r.r T5_8.r.l suffix339 = some suffix340 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_6.l.r.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_9.r.r T2_6.l.r T3_0.l.l T4_8.r.r T5_8.r.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix340
  | decide +kernel

theorem ok_root_0_8_8_b19_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_6.l.r.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_9.r.r T2_6.l.r T3_0.l.l T4_8.r.r T5_8.r.r suffix340 = some suffix341 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_6.l.r.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_9.r.r T2_6.l.r T3_0.l.l T4_8.r.r T5_8.r.r ([2377906721737280990] ++ tail) = some tail from by
      intro tail
      rfl) suffix341
  | decide +kernel

theorem ok_root_0_8_8_b19_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_6.l.r.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_9.r.r T2_6.l.r T3_0.l.r T4_8.r.l T5_8.r.l suffix341 = some suffix342 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_6.l.r.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_9.r.r T2_6.l.r T3_0.l.r T4_8.r.l T5_8.r.l ([1864829436478363482] ++ tail) = some tail from by
      intro tail
      rfl) suffix342
  | decide +kernel

theorem ok_root_0_8_8_b19_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_6.l.r.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_9.r.r T2_6.l.r T3_0.l.r T4_8.r.l T5_8.r.r suffix342 = some suffix343 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_6.l.r.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_9.r.r T2_6.l.r T3_0.l.r T4_8.r.l T5_8.r.r ([3116495450257701882] ++ tail) = some tail from by
      intro tail
      rfl) suffix343
  | decide +kernel

theorem ok_root_0_8_8_b19_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_6.l.r.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_9.r.r T2_6.l.r T3_0.l.r T4_8.r.r T5_8.r.l suffix343 = some suffix344 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_6.l.r.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_9.r.r T2_6.l.r T3_0.l.r T4_8.r.r T5_8.r.l ([1324292575552600642] ++ tail) = some tail from by
      intro tail
      rfl) suffix344
  | decide +kernel

theorem ok_root_0_8_8_b19_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_6.l.r.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_9.r.r T2_6.l.r T3_0.l.r T4_8.r.r T5_8.r.r suffix344 = some suffix345 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_6.l.r.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_9.r.r T2_6.l.r T3_0.l.r T4_8.r.r T5_8.r.r ([2927345054781308574] ++ tail) = some tail from by
      intro tail
      rfl) suffix345
  | decide +kernel

theorem ok_root_0_8_8_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_6.l.v).add T3_0.l.v).add T4_8.r.v).add T5_8.r.v) T1_9.r T2_6.l T3_0.l T4_8.r T5_8.r suffix30 = some suffix345 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_9.r T2_6.l T3_0.l T4_8.r T5_8.r suffix31 = some suffix345
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix122)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix120)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix76)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix47)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix32)
            · exact ok_root_0_8_8_b19_b0
            · exact ok_root_0_8_8_b19_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix60)
            · exact ok_root_0_8_8_b19_b2
            · exact ok_root_0_8_8_b19_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix78)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix77)
            · exact ok_root_0_8_8_b19_b4
            · exact ok_root_0_8_8_b19_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix97)
            · exact ok_root_0_8_8_b19_b6
            · exact ok_root_0_8_8_b19_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix120)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix120)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix120)
            · exact ok_root_0_8_8_b19_b8
            · exact ok_root_0_8_8_b19_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix120)
            · exact ok_root_0_8_8_b19_b10
            · exact ok_root_0_8_8_b19_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix120)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix120)
            · exact ok_root_0_8_8_b19_b12
            · exact ok_root_0_8_8_b19_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix121)
            · exact ok_root_0_8_8_b19_b14
            · exact ok_root_0_8_8_b19_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix337)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix221)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix171)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix147)
            · exact ok_root_0_8_8_b19_b16
            · exact ok_root_0_8_8_b19_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix195)
            · exact ok_root_0_8_8_b19_b18
            · exact ok_root_0_8_8_b19_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix271)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix246)
            · exact ok_root_0_8_8_b19_b20
            · exact ok_root_0_8_8_b19_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix304)
            · exact ok_root_0_8_8_b19_b22
            · exact ok_root_0_8_8_b19_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix341)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix339)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix338)
            · exact ok_root_0_8_8_b19_b24
            · exact ok_root_0_8_8_b19_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix340)
            · exact ok_root_0_8_8_b19_b26
            · exact ok_root_0_8_8_b19_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix343)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix342)
            · exact ok_root_0_8_8_b19_b28
            · exact ok_root_0_8_8_b19_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix344)
            · exact ok_root_0_8_8_b19_b30
            · exact ok_root_0_8_8_b19_b31

theorem ok_root_0_8_8_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_6.l.v).add T3_0.r.v).add T4_8.l.v).add T5_8.l.v) T1_9.r T2_6.l T3_0.r T4_8.l T5_8.l suffix345 = some suffix345 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_6.l.v).add T3_0.r.v).add T4_8.l.v).add T5_8.l.v) T1_9.r T2_6.l T3_0.r T4_8.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix345
  | decide +kernel

theorem ok_root_0_8_8_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_6.l.v).add T3_0.r.v).add T4_8.l.v).add T5_8.r.v) T1_9.r T2_6.l T3_0.r T4_8.l T5_8.r suffix345 = some suffix346 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_6.l.v).add T3_0.r.v).add T4_8.l.v).add T5_8.r.v) T1_9.r T2_6.l T3_0.r T4_8.l T5_8.r ([2668611485888365922] ++ tail) = some tail from by
      intro tail
      rfl) suffix346
  | decide +kernel

theorem ok_root_0_8_8_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_6.l.v).add T3_0.r.v).add T4_8.r.v).add T5_8.l.v) T1_9.r T2_6.l T3_0.r T4_8.r T5_8.l suffix346 = some suffix349 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_6.l.v).add T3_0.r.v).add T4_8.r.v).add T5_8.l.v) T1_9.r T2_6.l T3_0.r T4_8.r T5_8.l ([0, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix349
  | decide +kernel

theorem ok_root_0_8_8_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_6.l.v).add T3_0.r.v).add T4_8.r.v).add T5_8.r.v) T1_9.r T2_6.l T3_0.r T4_8.r T5_8.r suffix349 = some suffix403 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_6.l.v).add T3_0.r.v).add T4_8.r.v).add T5_8.r.v) T1_9.r T2_6.l T3_0.r T4_8.r T5_8.r ([0, 5, 5, 2218427442274171802, 2452043222675878414, 3572972991580862506, 0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 2407, 5, 5, 5, 5, 5, 0, 2695782691948722162, 13, 2641651775349717522, 3352675587506846854, 5, 5, 13, 5, 5, 13, 5, 3609151974164920266, 4032138812438641490, 2407, 3698960851914611718, 5, 13, 5, 3690217337882286834, 5, 3995898771748289606, 3509659485612276618, 3698784792615337142, 5, 5, 5, 5, 3474228883031587170, 5, 3162482015341640790] ++ tail) = some tail from by
      intro tail
      rfl) suffix403
  | decide +kernel

theorem ok_root_0_8_8_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_6.r.v).add T3_0.l.v).add T4_8.l.v).add T5_8.l.v) T1_9.r T2_6.r T3_0.l T4_8.l T5_8.l suffix403 = some suffix403 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_6.r.v).add T3_0.l.v).add T4_8.l.v).add T5_8.l.v) T1_9.r T2_6.r T3_0.l T4_8.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix403
  | decide +kernel

theorem ok_root_0_8_8_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_6.r.v).add T3_0.l.v).add T4_8.l.v).add T5_8.r.v) T1_9.r T2_6.r T3_0.l T4_8.l T5_8.r suffix403 = some suffix403 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_6.r.v).add T3_0.l.v).add T4_8.l.v).add T5_8.r.v) T1_9.r T2_6.r T3_0.l T4_8.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix403
  | decide +kernel

theorem ok_root_0_8_8_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_6.r.v).add T3_0.l.v).add T4_8.r.v).add T5_8.l.v) T1_9.r T2_6.r T3_0.l T4_8.r T5_8.l suffix403 = some suffix403 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_6.r.v).add T3_0.l.v).add T4_8.r.v).add T5_8.l.v) T1_9.r T2_6.r T3_0.l T4_8.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix403
  | decide +kernel

theorem ok_root_0_8_8_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_6.r.v).add T3_0.l.v).add T4_8.r.v).add T5_8.r.v) T1_9.r T2_6.r T3_0.l T4_8.r T5_8.r suffix403 = some suffix404 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_6.r.v).add T3_0.l.v).add T4_8.r.v).add T5_8.r.v) T1_9.r T2_6.r T3_0.l T4_8.r T5_8.r ([1828466928125434754] ++ tail) = some tail from by
      intro tail
      rfl) suffix404
  | decide +kernel

theorem ok_root_0_8_8_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_6.r.v).add T3_0.r.v).add T4_8.l.v).add T5_8.l.v) T1_9.r T2_6.r T3_0.r T4_8.l T5_8.l suffix404 = some suffix404 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_6.r.v).add T3_0.r.v).add T4_8.l.v).add T5_8.l.v) T1_9.r T2_6.r T3_0.r T4_8.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix404
  | decide +kernel

theorem ok_root_0_8_8_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_6.r.v).add T3_0.r.v).add T4_8.l.v).add T5_8.r.v) T1_9.r T2_6.r T3_0.r T4_8.l T5_8.r suffix404 = some suffix404 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_6.r.v).add T3_0.r.v).add T4_8.l.v).add T5_8.r.v) T1_9.r T2_6.r T3_0.r T4_8.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix404
  | decide +kernel

theorem ok_root_0_8_8_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_6.r.v).add T3_0.r.v).add T4_8.r.v).add T5_8.l.v) T1_9.r T2_6.r T3_0.r T4_8.r T5_8.l suffix404 = some suffix404 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_6.r.v).add T3_0.r.v).add T4_8.r.v).add T5_8.l.v) T1_9.r T2_6.r T3_0.r T4_8.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix404
  | decide +kernel

theorem ok_root_0_8_8_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_6.r.v).add T3_0.r.v).add T4_8.r.v).add T5_8.r.v) T1_9.r T2_6.r T3_0.r T4_8.r T5_8.r suffix404 = some suffix405 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_6.r.v).add T3_0.r.v).add T4_8.r.v).add T5_8.r.v) T1_9.r T2_6.r T3_0.r T4_8.r T5_8.r ([2225583348665809722] ++ tail) = some tail from by
      intro tail
      rfl) suffix405
  | decide +kernel

theorem ok_root_0_8_8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_9.v).add T2_6.v).add T3_0.v).add T4_8.v).add T5_8.v) T1_9 T2_6 T3_0 T4_8 T5_8 suffix3 = some suffix405 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_9 T2_6 T3_0 T4_8 T5_8 suffix4 = some suffix405
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix9)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix9)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix8)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix6)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5)
            · exact ok_root_0_8_8_b0
            · exact ok_root_0_8_8_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix7)
            · exact ok_root_0_8_8_b2
            · exact ok_root_0_8_8_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix8)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix8)
            · exact ok_root_0_8_8_b4
            · exact ok_root_0_8_8_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix8)
            · exact ok_root_0_8_8_b6
            · exact ok_root_0_8_8_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix9)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix9)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix9)
            · exact ok_root_0_8_8_b8
            · exact ok_root_0_8_8_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix9)
            · exact ok_root_0_8_8_b10
            · exact ok_root_0_8_8_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix9)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix9)
            · exact ok_root_0_8_8_b12
            · exact ok_root_0_8_8_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix9)
            · exact ok_root_0_8_8_b14
            · exact ok_root_0_8_8_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix403)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix345)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix20)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix12)
            · exact ok_root_0_8_8_b16
            · exact ok_root_0_8_8_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix30)
            · exact ok_root_0_8_8_b18
            · exact ok_root_0_8_8_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix346)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix345)
            · exact ok_root_0_8_8_b20
            · exact ok_root_0_8_8_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix349)
            · exact ok_root_0_8_8_b22
            · exact ok_root_0_8_8_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix404)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix403)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix403)
            · exact ok_root_0_8_8_b24
            · exact ok_root_0_8_8_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix403)
            · exact ok_root_0_8_8_b26
            · exact ok_root_0_8_8_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix404)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix404)
            · exact ok_root_0_8_8_b28
            · exact ok_root_0_8_8_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix404)
            · exact ok_root_0_8_8_b30
            · exact ok_root_0_8_8_b31

theorem ok_root_0_8_9 : run_root_0_8 T5_9 suffix405 = some suffix453 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_8 T5_9 ([0, 1759297776562261078, 3118030266227108378, 0, 2523695852344561238, 2343675887601176574, 2893316672606523390, 13, 3931647798140858150, 3508890777447026686, 3815425711114481662, 4508565026880298838, 0, 3824590749889679358, 3923670147816525758, 3545530755946328038, 1, 13, 3518851948112326198, 3635857706342583878, 3734404352390844414, 1, 3527709502116679318, 4130431600022753014, 4076511592746184430, 3842412579211472654, 3860506133968170734, 4004770323050073462, 3977775225233894854, 3761703761398574510, 3788725410702290398, 4094253140573581142, 3833264522209480534, 1, 3986615092563086830, 3761576114970676742, 3788624178323246598, 3923824036494724958, 3778921344867254270, 4059318208180383742, 0, 13, 13, 3653968604177759470, 13, 13, 13, 3062452374719372990] ++ tail) = some tail from by
      intro tail
      rfl) suffix453
  | decide +kernel


end MUB6Joint.Seed0Native.Slab09_06
