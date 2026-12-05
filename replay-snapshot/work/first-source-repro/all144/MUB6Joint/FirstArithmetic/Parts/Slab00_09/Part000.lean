import MUB6Joint.FirstArithmetic.Parts.Slab00_09.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab00_09
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_0.v).add T2_9.v).add v.v) T1_0 T2_9 v L4 L5

noncomputable def run_root_0 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_0.v).add T2_9.v).add T3_0.v).add v.v) T1_0 T2_9 T3_0 v L5

theorem ok_root_0_0 : run_root_0 T4_0 suffix0 = some suffix1 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_0 ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1
  | decide +kernel

theorem ok_root_0_1 : run_root_0 T4_1 suffix1 = some suffix1 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1
  | decide +kernel

theorem ok_root_0_2 : run_root_0 T4_2 suffix1 = some suffix1 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1
  | decide +kernel

theorem ok_root_0_3 : run_root_0 T4_3 suffix1 = some suffix1 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1
  | decide +kernel

theorem ok_root_0_4 : run_root_0 T4_4 suffix1 = some suffix1 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1
  | decide +kernel

theorem ok_root_0_5 : run_root_0 T4_5 suffix1 = some suffix3 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_5 ([3263834301810698898, 3011148938199296674] ++ tail) = some tail from by
      intro tail
      rfl) suffix3
  | decide +kernel

theorem ok_root_0_6 : run_root_0 T4_6 suffix3 = some suffix5 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_6 ([13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix5
  | decide +kernel

theorem ok_root_0_7 : run_root_0 T4_7 suffix5 = some suffix7 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_7 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix7
  | decide +kernel

noncomputable def run_root_0_8 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_0.v).add T2_9.v).add T3_0.v).add T4_8.v).add v.v) T1_0 T2_9 T3_0 T4_8 v

theorem ok_root_0_8_0 : run_root_0_8 T5_0 suffix7 = some suffix7 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_8 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7
  | decide +kernel

theorem ok_root_0_8_1 : run_root_0_8 T5_1 suffix7 = some suffix7 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_8 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7
  | decide +kernel

theorem ok_root_0_8_2 : run_root_0_8 T5_2 suffix7 = some suffix7 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_8 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7
  | decide +kernel

theorem ok_root_0_8_3 : run_root_0_8 T5_3 suffix7 = some suffix7 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_8 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7
  | decide +kernel

theorem ok_root_0_8_4 : run_root_0_8 T5_4 suffix7 = some suffix7 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_8 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7
  | decide +kernel

theorem ok_root_0_8_5 : run_root_0_8 T5_5 suffix7 = some suffix7 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_8 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7
  | decide +kernel

theorem ok_root_0_8_6 : run_root_0_8 T5_6 suffix7 = some suffix7 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_8 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7
  | decide +kernel

theorem ok_root_0_8_7 : run_root_0_8 T5_7 suffix7 = some suffix8 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_8 T5_7 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix8
  | decide +kernel

theorem ok_root_0_8_8_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_0.l.v).add T4_8.l.v).add T5_8.l.v) T1_0.l T2_9.l T3_0.l T4_8.l T5_8.l suffix9 = some suffix10 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_0.l.v).add T4_8.l.v).add T5_8.l.v) T1_0.l T2_9.l T3_0.l T4_8.l T5_8.l ([1061248631214606666] ++ tail) = some tail from by
      intro tail
      rfl) suffix10
  | decide +kernel

theorem ok_root_0_8_8_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_0.l.v).add T4_8.l.v).add T5_8.r.v) T1_0.l T2_9.l T3_0.l T4_8.l T5_8.r suffix10 = some suffix13 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_0.l.v).add T4_8.l.v).add T5_8.r.v) T1_0.l T2_9.l T3_0.l T4_8.l T5_8.r ([0, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix13
  | decide +kernel

theorem ok_root_0_8_8_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_0.l.v).add T4_8.r.v).add T5_8.l.v) T1_0.l T2_9.l T3_0.l T4_8.r T5_8.l suffix13 = some suffix14 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_0.l.v).add T4_8.r.v).add T5_8.l.v) T1_0.l T2_9.l T3_0.l T4_8.r T5_8.l ([493338386206231122] ++ tail) = some tail from by
      intro tail
      rfl) suffix14
  | decide +kernel

theorem ok_root_0_8_8_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_0.l.v).add T4_8.r.v).add T5_8.r.v) T1_0.l T2_9.l T3_0.l T4_8.r T5_8.r suffix14 = some suffix18 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_0.l.v).add T4_8.r.v).add T5_8.r.v) T1_0.l T2_9.l T3_0.l T4_8.r T5_8.r ([0, 232225660442430614, 1479142213922868798, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix18
  | decide +kernel

theorem ok_root_0_8_8_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_0.r.v).add T4_8.l.v).add T5_8.l.v) T1_0.l T2_9.l T3_0.r T4_8.l T5_8.l suffix18 = some suffix18 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_0.r.v).add T4_8.l.v).add T5_8.l.v) T1_0.l T2_9.l T3_0.r T4_8.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix18
  | decide +kernel

theorem ok_root_0_8_8_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_0.r.v).add T4_8.l.v).add T5_8.r.v) T1_0.l T2_9.l T3_0.r T4_8.l T5_8.r suffix18 = some suffix18 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_0.r.v).add T4_8.l.v).add T5_8.r.v) T1_0.l T2_9.l T3_0.r T4_8.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix18
  | decide +kernel

theorem ok_root_0_8_8_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_0.r.v).add T4_8.r.v).add T5_8.l.v) T1_0.l T2_9.l T3_0.r T4_8.r T5_8.l suffix18 = some suffix18 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_0.r.v).add T4_8.r.v).add T5_8.l.v) T1_0.l T2_9.l T3_0.r T4_8.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix18
  | decide +kernel

theorem ok_root_0_8_8_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_0.r.v).add T4_8.r.v).add T5_8.r.v) T1_0.l T2_9.l T3_0.r T4_8.r T5_8.r suffix18 = some suffix19 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_0.r.v).add T4_8.r.v).add T5_8.r.v) T1_0.l T2_9.l T3_0.r T4_8.r T5_8.r ([2722056547015174666] ++ tail) = some tail from by
      intro tail
      rfl) suffix19
  | decide +kernel

theorem ok_root_0_8_8_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_0.l.v).add T4_8.l.v).add T5_8.l.v) T1_0.l T2_9.r T3_0.l T4_8.l T5_8.l suffix19 = some suffix19 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_0.l.v).add T4_8.l.v).add T5_8.l.v) T1_0.l T2_9.r T3_0.l T4_8.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix19
  | decide +kernel

theorem ok_root_0_8_8_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_0.l.v).add T4_8.l.v).add T5_8.r.v) T1_0.l T2_9.r T3_0.l T4_8.l T5_8.r suffix19 = some suffix19 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_0.l.v).add T4_8.l.v).add T5_8.r.v) T1_0.l T2_9.r T3_0.l T4_8.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix19
  | decide +kernel

theorem ok_root_0_8_8_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_0.l.v).add T4_8.r.v).add T5_8.l.v) T1_0.l T2_9.r T3_0.l T4_8.r T5_8.l suffix19 = some suffix19 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_0.l.v).add T4_8.r.v).add T5_8.l.v) T1_0.l T2_9.r T3_0.l T4_8.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix19
  | decide +kernel

theorem ok_root_0_8_8_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_0.l.v).add T4_8.r.v).add T5_8.r.v) T1_0.l T2_9.r T3_0.l T4_8.r T5_8.r suffix19 = some suffix19 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_0.l.v).add T4_8.r.v).add T5_8.r.v) T1_0.l T2_9.r T3_0.l T4_8.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix19
  | decide +kernel

theorem ok_root_0_8_8_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_0.r.v).add T4_8.l.v).add T5_8.l.v) T1_0.l T2_9.r T3_0.r T4_8.l T5_8.l suffix19 = some suffix19 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_0.r.v).add T4_8.l.v).add T5_8.l.v) T1_0.l T2_9.r T3_0.r T4_8.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix19
  | decide +kernel

theorem ok_root_0_8_8_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_0.r.v).add T4_8.l.v).add T5_8.r.v) T1_0.l T2_9.r T3_0.r T4_8.l T5_8.r suffix19 = some suffix19 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_0.r.v).add T4_8.l.v).add T5_8.r.v) T1_0.l T2_9.r T3_0.r T4_8.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix19
  | decide +kernel

theorem ok_root_0_8_8_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_0.r.v).add T4_8.r.v).add T5_8.l.v) T1_0.l T2_9.r T3_0.r T4_8.r T5_8.l suffix19 = some suffix19 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_0.r.v).add T4_8.r.v).add T5_8.l.v) T1_0.l T2_9.r T3_0.r T4_8.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix19
  | decide +kernel

theorem ok_root_0_8_8_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_0.r.v).add T4_8.r.v).add T5_8.r.v) T1_0.l T2_9.r T3_0.r T4_8.r T5_8.r suffix19 = some suffix19 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_0.r.v).add T4_8.r.v).add T5_8.r.v) T1_0.l T2_9.r T3_0.r T4_8.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix19
  | decide +kernel

theorem ok_root_0_8_8_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_0.l.v).add T4_8.l.v).add T5_8.l.v) T1_0.r T2_9.l T3_0.l T4_8.l T5_8.l suffix19 = some suffix20 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_0.l.v).add T4_8.l.v).add T5_8.l.v) T1_0.r T2_9.l T3_0.l T4_8.l T5_8.l ([1426704306062853850] ++ tail) = some tail from by
      intro tail
      rfl) suffix20
  | decide +kernel

theorem ok_root_0_8_8_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_0.l.v).add T4_8.l.v).add T5_8.r.v) T1_0.r T2_9.l T3_0.l T4_8.l T5_8.r suffix20 = some suffix60 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_0.l.v).add T4_8.l.v).add T5_8.r.v) T1_0.r T2_9.l T3_0.l T4_8.l T5_8.r ([0, 1273340025507629394, 0, 13, 13, 13, 1732636817480620802, 13, 13, 13, 0, 13, 81060738607383626, 855362879081154330, 558301226722210502, 13, 13, 1044830971820320098, 1490423203266425750, 0, 13, 13, 1886062669802355274, 2867271243104787830, 13, 13, 13, 13, 2363734501004695378, 3182910244870814314, 2093676853111871810, 3110659428826807454, 2372539390748735218, 3200678353387723314, 1571197724088367586, 13, 13, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix60
  | decide +kernel

theorem ok_root_0_8_8_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_0.l.v).add T4_8.r.v).add T5_8.l.v) T1_0.r T2_9.l T3_0.l T4_8.r T5_8.l suffix60 = some suffix61 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_0.l.v).add T4_8.r.v).add T5_8.l.v) T1_0.r T2_9.l T3_0.l T4_8.r T5_8.l ([386787385827243734] ++ tail) = some tail from by
      intro tail
      rfl) suffix61
  | decide +kernel

theorem ok_root_0_8_8_b19_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.l.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_0.r.l T2_9.l.l T3_0.l.l T4_8.r.l T5_8.r.l suffix62 = some suffix63 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.l.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_0.r.l T2_9.l.l T3_0.l.l T4_8.r.l T5_8.r.l ([124812170211941662] ++ tail) = some tail from by
      intro tail
      rfl) suffix63
  | decide +kernel

theorem ok_root_0_8_8_b19_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.l.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_0.r.l T2_9.l.l T3_0.l.l T4_8.r.l T5_8.r.r suffix63 = some suffix85 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.l.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_0.r.l T2_9.l.l T3_0.l.l T4_8.r.l T5_8.r.r ([0, 1133244651162832446, 2226995068712882174, 916571273824169982, 13, 13, 1042680078219464406, 2235518646722490366, 1228110514222616118, 2443326317633654782, 1060888978071744510, 2280766646465163262, 1705307357081070346, 13, 1133015953557204702, 2469837923133165566, 926681600658984198, 13, 350067200639307774, 1, 836350124012948838, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix85
  | decide +kernel

theorem ok_root_0_8_8_b19_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.l.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_0.r.l T2_9.l.l T3_0.l.l T4_8.r.r T5_8.r.l suffix85 = some suffix86 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.l.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_0.r.l T2_9.l.l T3_0.l.l T4_8.r.r T5_8.r.l ([709511773908909326] ++ tail) = some tail from by
      intro tail
      rfl) suffix86
  | decide +kernel

theorem ok_root_0_8_8_b19_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.l.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_0.r.l T2_9.l.l T3_0.l.l T4_8.r.r T5_8.r.r suffix86 = some suffix87 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.l.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_0.r.l T2_9.l.l T3_0.l.l T4_8.r.r T5_8.r.r ([1722240876371845118] ++ tail) = some tail from by
      intro tail
      rfl) suffix87
  | decide +kernel

theorem ok_root_0_8_8_b19_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.l.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_0.r.l T2_9.l.l T3_0.l.r T4_8.r.l T5_8.r.l suffix87 = some suffix88 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.l.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_0.r.l T2_9.l.l T3_0.l.r T4_8.r.l T5_8.r.l ([1632950697460959506] ++ tail) = some tail from by
      intro tail
      rfl) suffix88
  | decide +kernel

theorem ok_root_0_8_8_b19_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.l.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_0.r.l T2_9.l.l T3_0.l.r T4_8.r.l T5_8.r.r suffix88 = some suffix89 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.l.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_0.r.l T2_9.l.l T3_0.l.r T4_8.r.l T5_8.r.r ([2416146023104932634] ++ tail) = some tail from by
      intro tail
      rfl) suffix89
  | decide +kernel

theorem ok_root_0_8_8_b19_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.l.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_0.r.l T2_9.l.l T3_0.l.r T4_8.r.r T5_8.r.l suffix89 = some suffix90 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.l.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_0.r.l T2_9.l.l T3_0.l.r T4_8.r.r T5_8.r.l ([1524328629727070786] ++ tail) = some tail from by
      intro tail
      rfl) suffix90
  | decide +kernel

theorem ok_root_0_8_8_b19_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.l.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_0.r.l T2_9.l.l T3_0.l.r T4_8.r.r T5_8.r.r suffix90 = some suffix91 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.l.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_0.r.l T2_9.l.l T3_0.l.r T4_8.r.r T5_8.r.r ([2235148818147798574] ++ tail) = some tail from by
      intro tail
      rfl) suffix91
  | decide +kernel

theorem ok_root_0_8_8_b19_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.r.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_0.r.l T2_9.l.r T3_0.l.l T4_8.r.l T5_8.r.l suffix91 = some suffix92 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.r.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_0.r.l T2_9.l.r T3_0.l.l T4_8.r.l T5_8.r.l ([350291218260962486] ++ tail) = some tail from by
      intro tail
      rfl) suffix92
  | decide +kernel

theorem ok_root_0_8_8_b19_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.r.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_0.r.l T2_9.l.r T3_0.l.l T4_8.r.l T5_8.r.r suffix92 = some suffix93 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.r.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_0.r.l T2_9.l.r T3_0.l.l T4_8.r.l T5_8.r.r ([1354211304216374750] ++ tail) = some tail from by
      intro tail
      rfl) suffix93
  | decide +kernel

theorem ok_root_0_8_8_b19_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.r.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_0.r.l T2_9.l.r T3_0.l.l T4_8.r.r T5_8.r.l suffix93 = some suffix93 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.r.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_0.r.l T2_9.l.r T3_0.l.l T4_8.r.r T5_8.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix93
  | decide +kernel

theorem ok_root_0_8_8_b19_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.r.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_0.r.l T2_9.l.r T3_0.l.l T4_8.r.r T5_8.r.r suffix93 = some suffix94 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.r.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_0.r.l T2_9.l.r T3_0.l.l T4_8.r.r T5_8.r.r ([998154650485305342] ++ tail) = some tail from by
      intro tail
      rfl) suffix94
  | decide +kernel

theorem ok_root_0_8_8_b19_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.r.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_0.r.l T2_9.l.r T3_0.l.r T4_8.r.l T5_8.r.l suffix94 = some suffix94 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.r.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_0.r.l T2_9.l.r T3_0.l.r T4_8.r.l T5_8.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix94
  | decide +kernel

theorem ok_root_0_8_8_b19_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.r.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_0.r.l T2_9.l.r T3_0.l.r T4_8.r.l T5_8.r.r suffix94 = some suffix94 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.r.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_0.r.l T2_9.l.r T3_0.l.r T4_8.r.l T5_8.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix94
  | decide +kernel

theorem ok_root_0_8_8_b19_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.r.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_0.r.l T2_9.l.r T3_0.l.r T4_8.r.r T5_8.r.l suffix94 = some suffix95 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.r.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_0.r.l T2_9.l.r T3_0.l.r T4_8.r.r T5_8.r.l ([809055865857002566] ++ tail) = some tail from by
      intro tail
      rfl) suffix95
  | decide +kernel

theorem ok_root_0_8_8_b19_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.r.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_0.r.l T2_9.l.r T3_0.l.r T4_8.r.r T5_8.r.r suffix95 = some suffix96 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.r.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_0.r.l T2_9.l.r T3_0.l.r T4_8.r.r T5_8.r.r ([1650833154029358430] ++ tail) = some tail from by
      intro tail
      rfl) suffix96
  | decide +kernel

theorem ok_root_0_8_8_b19_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.l.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_0.r.r T2_9.l.l T3_0.l.l T4_8.r.l T5_8.r.l suffix96 = some suffix126 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.l.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_0.r.r T2_9.l.l T3_0.l.l T4_8.r.l T5_8.r.l ([0, 8520154205799986, 8818366208854370, 125086726309914610, 8045508644600746, 467772619146683538, 756072581914232490, 539320782817904210, 512360160704284874, 8502282419365826, 8747842451958338, 8151035824081138, 8229757952461730, 13, 26332092302157722, 8448956381932058, 161871549242664098, 432342007304316794, 323394944142997194, 53548127528999538, 675088044824527630, 855679685519270986, 737620187378148634, 782840437748573962, 153118366282967330, 8371127253731362, 8546627829746434, 621342824791050002, 206590688599033482, 8853740045486314] ++ tail) = some tail from by
      intro tail
      rfl) suffix126
  | decide +kernel

theorem ok_root_0_8_8_b19_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.l.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_0.r.r T2_9.l.l T3_0.l.l T4_8.r.l T5_8.r.r suffix126 = some suffix159 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.l.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_0.r.r T2_9.l.l T3_0.l.l T4_8.r.l T5_8.r.r ([0, 223, 2713753555757920254, 223, 223, 223, 2902913012693110174, 223, 223, 972016663952698598, 1966753628440743790, 440416433207848958, 1849185942923784190, 13, 13, 863675186977787198, 1948396182978211838, 231, 231, 223, 231, 231, 231, 223, 231, 1017483668608117926, 2174240268267106262, 521886069999857662, 2029506055819055102, 1535001801930729930, 13, 891180569882979574, 2173848980408995838] ++ tail) = some tail from by
      intro tail
      rfl) suffix159
  | decide +kernel

theorem ok_root_0_8_8_b19_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.l.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_0.r.r T2_9.l.l T3_0.l.l T4_8.r.r T5_8.r.l suffix159 = some suffix183 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.l.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_0.r.r T2_9.l.l T3_0.l.l T4_8.r.r T5_8.r.l ([0, 304769517815830874, 403602375836703926, 5, 9, 691832262589225578, 9, 9, 7777519621807334, 9, 25918920742378378, 9, 5, 5, 5, 9, 935229321973496106, 5, 5, 8037287959067806, 5, 9, 233269556561918594, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix183
  | decide +kernel

theorem ok_root_0_8_8_b19_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.l.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_0.r.r T2_9.l.l T3_0.l.l T4_8.r.r T5_8.r.r suffix183 = some suffix213 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.l.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_0.r.r T2_9.l.l T3_0.l.l T4_8.r.r T5_8.r.r ([0, 1335240438231228414, 2361612456831082494, 5, 1699661292912726014, 2541606461886222334, 1604999294446739006, 2424179333423071230, 673905454296547326, 1, 1, 457942941521805310, 1866804724067905534, 718484363729256446, 1704729430766657070, 2559903056557211646, 5, 5, 223, 223, 5, 2631521130116030350, 800235242878312446, 1965999050680287230, 5, 1, 521376241329250302, 2056123261675122686, 5, 2010639481119784958] ++ tail) = some tail from by
      intro tail
      rfl) suffix213
  | decide +kernel

theorem ok_root_0_8_8_b19_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.l.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_0.r.r T2_9.l.l T3_0.l.r T4_8.r.l T5_8.r.l suffix213 = some suffix233 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.l.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_0.r.r T2_9.l.l T3_0.l.r T4_8.r.l T5_8.r.l ([0, 13, 13, 9, 1043639386062775930, 9, 13, 9, 13, 1089269367723983310, 1472206495443337902, 9, 1291553239214064826, 13, 9, 1669710111601632022, 13, 9, 603091035595294378, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix233
  | decide +kernel

theorem ok_root_0_8_8_b19_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.l.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_0.r.r T2_9.l.l T3_0.l.r T4_8.r.l T5_8.r.r suffix233 = some suffix253 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.l.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_0.r.r T2_9.l.l T3_0.l.r T4_8.r.l T5_8.r.r ([0, 13, 13, 223, 3365917360817970306, 13, 13, 13, 13, 2390289907205408354, 13, 235, 231, 13, 3565126878167320238, 13, 13, 1507751506485701018, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix253
  | decide +kernel

theorem ok_root_0_8_8_b19_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.l.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_0.r.r T2_9.l.l T3_0.l.r T4_8.r.r T5_8.r.l suffix253 = some suffix279 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.l.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_0.r.r T2_9.l.l T3_0.l.r T4_8.r.r T5_8.r.l ([0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 1317955644427237082, 9, 9, 9, 9, 9, 9, 9, 701511555506980954, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix279
  | decide +kernel

theorem ok_root_0_8_8_b19_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.l.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_0.r.r T2_9.l.l T3_0.l.r T4_8.r.r T5_8.r.r suffix279 = some suffix312 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.l.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_0.r.r T2_9.l.l T3_0.l.r T4_8.r.r T5_8.r.r ([0, 2388460321473789570, 2847612930656464894, 1595780525891526094, 2631032225869119486, 1956708734082025850, 3171748005579689462, 9, 2999781213579591678, 746198967621520790, 1965909376805695486, 709502857556418302, 1902341159633502206, 13, 13, 9, 2019293046664138750, 223, 223, 1983459890076588930, 2901442095447285606, 3551066324288415914, 3842889903215504734, 2163532957233895786, 3472773961840861014, 764684000375438630, 2218348596369387518, 1079000792247049606, 2109656542327791614, 1480391260049819978, 13, 1398729406440839898, 2298701122003173374] ++ tail) = some tail from by
      intro tail
      rfl) suffix312
  | decide +kernel

theorem ok_root_0_8_8_b19_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.r.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_0.r.r T2_9.l.r T3_0.l.l T4_8.r.l T5_8.r.l suffix312 = some suffix313 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.r.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_0.r.r T2_9.l.r T3_0.l.l T4_8.r.l T5_8.r.l ([521973361767173326] ++ tail) = some tail from by
      intro tail
      rfl) suffix313
  | decide +kernel

theorem ok_root_0_8_8_b19_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.r.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_0.r.r T2_9.l.r T3_0.l.l T4_8.r.l T5_8.r.r suffix313 = some suffix314 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.r.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_0.r.r T2_9.l.r T3_0.l.l T4_8.r.l T5_8.r.r ([1669916276544949894] ++ tail) = some tail from by
      intro tail
      rfl) suffix314
  | decide +kernel

theorem ok_root_0_8_8_b19_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.r.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_0.r.r T2_9.l.r T3_0.l.l T4_8.r.r T5_8.r.l suffix314 = some suffix315 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.r.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_0.r.r T2_9.l.r T3_0.l.l T4_8.r.r T5_8.r.l ([8440418119319478] ++ tail) = some tail from by
      intro tail
      rfl) suffix315
  | decide +kernel

theorem ok_root_0_8_8_b19_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.r.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_0.r.r T2_9.l.r T3_0.l.l T4_8.r.r T5_8.r.r suffix315 = some suffix316 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.r.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_0.r.r T2_9.l.r T3_0.l.l T4_8.r.r T5_8.r.r ([1498415174959882238] ++ tail) = some tail from by
      intro tail
      rfl) suffix316
  | decide +kernel

theorem ok_root_0_8_8_b19_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.r.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_0.r.r T2_9.l.r T3_0.l.r T4_8.r.l T5_8.r.l suffix316 = some suffix317 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.r.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_0.r.r T2_9.l.r T3_0.l.r T4_8.r.l T5_8.r.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix317
  | decide +kernel

theorem ok_root_0_8_8_b19_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.r.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_0.r.r T2_9.l.r T3_0.l.r T4_8.r.l T5_8.r.r suffix317 = some suffix318 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.r.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_0.r.r T2_9.l.r T3_0.l.r T4_8.r.l T5_8.r.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix318
  | decide +kernel

theorem ok_root_0_8_8_b19_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.r.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_0.r.r T2_9.l.r T3_0.l.r T4_8.r.r T5_8.r.l suffix318 = some suffix319 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.r.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_0.r.r T2_9.l.r T3_0.l.r T4_8.r.r T5_8.r.l ([1133702195968998370] ++ tail) = some tail from by
      intro tail
      rfl) suffix319
  | decide +kernel

theorem ok_root_0_8_8_b19_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.r.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_0.r.r T2_9.l.r T3_0.l.r T4_8.r.r T5_8.r.r suffix319 = some suffix320 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.r.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_0.r.r T2_9.l.r T3_0.l.r T4_8.r.r T5_8.r.r ([1984504146598931910] ++ tail) = some tail from by
      intro tail
      rfl) suffix320
  | decide +kernel

theorem ok_root_0_8_8_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_0.l.v).add T4_8.r.v).add T5_8.r.v) T1_0.r T2_9.l T3_0.l T4_8.r T5_8.r suffix61 = some suffix320 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_0.r T2_9.l T3_0.l T4_8.r T5_8.r suffix62 = some suffix320
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix96)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix91)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix87)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix85)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix63)
            · exact ok_root_0_8_8_b19_b0
            · exact ok_root_0_8_8_b19_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix86)
            · exact ok_root_0_8_8_b19_b2
            · exact ok_root_0_8_8_b19_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix89)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix88)
            · exact ok_root_0_8_8_b19_b4
            · exact ok_root_0_8_8_b19_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix90)
            · exact ok_root_0_8_8_b19_b6
            · exact ok_root_0_8_8_b19_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix94)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix93)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix92)
            · exact ok_root_0_8_8_b19_b8
            · exact ok_root_0_8_8_b19_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix93)
            · exact ok_root_0_8_8_b19_b10
            · exact ok_root_0_8_8_b19_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix94)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix94)
            · exact ok_root_0_8_8_b19_b12
            · exact ok_root_0_8_8_b19_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix95)
            · exact ok_root_0_8_8_b19_b14
            · exact ok_root_0_8_8_b19_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix312)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix213)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix159)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix126)
            · exact ok_root_0_8_8_b19_b16
            · exact ok_root_0_8_8_b19_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix183)
            · exact ok_root_0_8_8_b19_b18
            · exact ok_root_0_8_8_b19_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix253)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix233)
            · exact ok_root_0_8_8_b19_b20
            · exact ok_root_0_8_8_b19_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix279)
            · exact ok_root_0_8_8_b19_b22
            · exact ok_root_0_8_8_b19_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix316)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix314)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix313)
            · exact ok_root_0_8_8_b19_b24
            · exact ok_root_0_8_8_b19_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix315)
            · exact ok_root_0_8_8_b19_b26
            · exact ok_root_0_8_8_b19_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix318)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix317)
            · exact ok_root_0_8_8_b19_b28
            · exact ok_root_0_8_8_b19_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix319)
            · exact ok_root_0_8_8_b19_b30
            · exact ok_root_0_8_8_b19_b31

theorem ok_root_0_8_8_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_0.r.v).add T4_8.l.v).add T5_8.l.v) T1_0.r T2_9.l T3_0.r T4_8.l T5_8.l suffix320 = some suffix320 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_0.r.v).add T4_8.l.v).add T5_8.l.v) T1_0.r T2_9.l T3_0.r T4_8.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix320
  | decide +kernel

theorem ok_root_0_8_8_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_0.r.v).add T4_8.l.v).add T5_8.r.v) T1_0.r T2_9.l T3_0.r T4_8.l T5_8.r suffix320 = some suffix321 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_0.r.v).add T4_8.l.v).add T5_8.r.v) T1_0.r T2_9.l T3_0.r T4_8.l T5_8.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix321
  | decide +kernel

theorem ok_root_0_8_8_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_0.r.v).add T4_8.r.v).add T5_8.l.v) T1_0.r T2_9.l T3_0.r T4_8.r T5_8.l suffix321 = some suffix322 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_0.r.v).add T4_8.r.v).add T5_8.l.v) T1_0.r T2_9.l T3_0.r T4_8.r T5_8.l ([2641625072830711842] ++ tail) = some tail from by
      intro tail
      rfl) suffix322
  | decide +kernel

theorem ok_root_0_8_8_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_0.r.v).add T4_8.r.v).add T5_8.r.v) T1_0.r T2_9.l T3_0.r T4_8.r T5_8.r suffix322 = some suffix334 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_0.r.v).add T4_8.r.v).add T5_8.r.v) T1_0.r T2_9.l T3_0.r T4_8.r T5_8.r ([0, 13, 9, 2640463988426500786, 13, 13, 9, 3109251766061255114, 9, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix334
  | decide +kernel

theorem ok_root_0_8_8_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_0.l.v).add T4_8.l.v).add T5_8.l.v) T1_0.r T2_9.r T3_0.l T4_8.l T5_8.l suffix334 = some suffix334 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_0.l.v).add T4_8.l.v).add T5_8.l.v) T1_0.r T2_9.r T3_0.l T4_8.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix334
  | decide +kernel

theorem ok_root_0_8_8_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_0.l.v).add T4_8.l.v).add T5_8.r.v) T1_0.r T2_9.r T3_0.l T4_8.l T5_8.r suffix334 = some suffix334 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_0.l.v).add T4_8.l.v).add T5_8.r.v) T1_0.r T2_9.r T3_0.l T4_8.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix334
  | decide +kernel

theorem ok_root_0_8_8_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_0.l.v).add T4_8.r.v).add T5_8.l.v) T1_0.r T2_9.r T3_0.l T4_8.r T5_8.l suffix334 = some suffix334 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_0.l.v).add T4_8.r.v).add T5_8.l.v) T1_0.r T2_9.r T3_0.l T4_8.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix334
  | decide +kernel

theorem ok_root_0_8_8_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_0.l.v).add T4_8.r.v).add T5_8.r.v) T1_0.r T2_9.r T3_0.l T4_8.r T5_8.r suffix334 = some suffix335 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_0.l.v).add T4_8.r.v).add T5_8.r.v) T1_0.r T2_9.r T3_0.l T4_8.r T5_8.r ([1894775201365085446] ++ tail) = some tail from by
      intro tail
      rfl) suffix335
  | decide +kernel

theorem ok_root_0_8_8_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_0.r.v).add T4_8.l.v).add T5_8.l.v) T1_0.r T2_9.r T3_0.r T4_8.l T5_8.l suffix335 = some suffix335 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_0.r.v).add T4_8.l.v).add T5_8.l.v) T1_0.r T2_9.r T3_0.r T4_8.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix335
  | decide +kernel

theorem ok_root_0_8_8_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_0.r.v).add T4_8.l.v).add T5_8.r.v) T1_0.r T2_9.r T3_0.r T4_8.l T5_8.r suffix335 = some suffix335 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_0.r.v).add T4_8.l.v).add T5_8.r.v) T1_0.r T2_9.r T3_0.r T4_8.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix335
  | decide +kernel

theorem ok_root_0_8_8_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_0.r.v).add T4_8.r.v).add T5_8.l.v) T1_0.r T2_9.r T3_0.r T4_8.r T5_8.l suffix335 = some suffix335 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_0.r.v).add T4_8.r.v).add T5_8.l.v) T1_0.r T2_9.r T3_0.r T4_8.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix335
  | decide +kernel

theorem ok_root_0_8_8_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_0.r.v).add T4_8.r.v).add T5_8.r.v) T1_0.r T2_9.r T3_0.r T4_8.r T5_8.r suffix335 = some suffix336 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_0.r.v).add T4_8.r.v).add T5_8.r.v) T1_0.r T2_9.r T3_0.r T4_8.r T5_8.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix336
  | decide +kernel

theorem ok_root_0_8_8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_0.v).add T2_9.v).add T3_0.v).add T4_8.v).add T5_8.v) T1_0 T2_9 T3_0 T4_8 T5_8 suffix8 = some suffix336 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_0 T2_9 T3_0 T4_8 T5_8 suffix9 = some suffix336
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix19)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix19)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix18)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix13)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix10)
            · exact ok_root_0_8_8_b0
            · exact ok_root_0_8_8_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix14)
            · exact ok_root_0_8_8_b2
            · exact ok_root_0_8_8_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix18)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix18)
            · exact ok_root_0_8_8_b4
            · exact ok_root_0_8_8_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix18)
            · exact ok_root_0_8_8_b6
            · exact ok_root_0_8_8_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix19)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix19)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix19)
            · exact ok_root_0_8_8_b8
            · exact ok_root_0_8_8_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix19)
            · exact ok_root_0_8_8_b10
            · exact ok_root_0_8_8_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix19)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix19)
            · exact ok_root_0_8_8_b12
            · exact ok_root_0_8_8_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix19)
            · exact ok_root_0_8_8_b14
            · exact ok_root_0_8_8_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix334)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix320)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix60)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix20)
            · exact ok_root_0_8_8_b16
            · exact ok_root_0_8_8_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix61)
            · exact ok_root_0_8_8_b18
            · exact ok_root_0_8_8_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix321)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix320)
            · exact ok_root_0_8_8_b20
            · exact ok_root_0_8_8_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix322)
            · exact ok_root_0_8_8_b22
            · exact ok_root_0_8_8_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix335)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix334)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix334)
            · exact ok_root_0_8_8_b24
            · exact ok_root_0_8_8_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix334)
            · exact ok_root_0_8_8_b26
            · exact ok_root_0_8_8_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix335)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix335)
            · exact ok_root_0_8_8_b28
            · exact ok_root_0_8_8_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix335)
            · exact ok_root_0_8_8_b30
            · exact ok_root_0_8_8_b31

theorem ok_root_0_8_9 : run_root_0_8 T5_9 suffix336 = some suffix361 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_8 T5_9 ([0, 2703452809531166094, 0, 13, 3547297391959477750, 13, 0, 2965339288853778430, 2721635599656529918, 13, 3189371149806694398, 3389232124889026558, 3591490084288900870, 3064472395714379774, 3618659898627280206, 3689952679994253310, 2606256074056896510, 2407649932171317246, 13, 2749729054165110614, 0, 13, 3707764322493697110, 13, 2687320774189272430] ++ tail) = some tail from by
      intro tail
      rfl) suffix361
  | decide +kernel

theorem ok_root_0_8_10 : run_root_0_8 T5_10 suffix361 = some suffix361 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_8 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix361
  | decide +kernel

theorem ok_root_0_8_11 : run_root_0_8 T5_11 suffix361 = some suffix361 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_8 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix361
  | decide +kernel

theorem ok_root_0_8 : run_root_0 T4_8 suffix7 = some suffix361 := by
  have h12 : allH [] run_root_0_8 suffix361 = some suffix361 := rfl
  have h11 := prepend (f := run_root_0_8) ok_root_0_8_11 h12
  have h10 := prepend (f := run_root_0_8) ok_root_0_8_10 h11
  have h9 := prepend (f := run_root_0_8) ok_root_0_8_9 h10
  have h8 := prepend (f := run_root_0_8) ok_root_0_8_8 h9
  have h7 := prepend (f := run_root_0_8) ok_root_0_8_7 h8
  have h6 := prepend (f := run_root_0_8) ok_root_0_8_6 h7
  have h5 := prepend (f := run_root_0_8) ok_root_0_8_5 h6
  have h4 := prepend (f := run_root_0_8) ok_root_0_8_4 h5
  have h3 := prepend (f := run_root_0_8) ok_root_0_8_3 h4
  have h2 := prepend (f := run_root_0_8) ok_root_0_8_2 h3
  have h1 := prepend (f := run_root_0_8) ok_root_0_8_1 h2
  have h0 := prepend (f := run_root_0_8) ok_root_0_8_0 h1
  exact h0


end MUB6Joint.Seed0Native.Slab00_09
