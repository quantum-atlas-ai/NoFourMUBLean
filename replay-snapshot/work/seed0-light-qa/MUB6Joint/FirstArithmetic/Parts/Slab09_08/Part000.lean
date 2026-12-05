import MUB6Joint.FirstArithmetic.Parts.Slab09_08.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab09_08
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_9.v).add T2_8.v).add v.v) T1_9 T2_8 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix0 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix0
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix0 = some suffix1 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([166640508308696150] ++ tail) = some tail from by
      intro tail
      rfl) suffix1
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix1 = some suffix1 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix1 = some suffix1 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix1 = some suffix1 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix1 = some suffix3 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([4463185985197255026, 4192856534435387162] ++ tail) = some tail from by
      intro tail
      rfl) suffix3
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix3 = some suffix13 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([2550482640443392006, 2999403797495621226, 2350886241608525162, 2188757501433430766, 3968858751320803450, 0, 17, 0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix13
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix13 = some suffix37 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([113797178224173054, 7055680077827582, 746366092228160870, 0, 0, 1567883923142963454, 5618465209407226, 0, 0, 0, 0, 2468499510832463878, 0, 1459173902414366042, 454871124970396082, 1783433371332970634, 17, 0, 0, 3527171694714163598, 2522024002379540226, 0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix37
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix37 = some suffix59 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([0, 0, 0, 4179056317586882566, 6721883985861670, 7512506422185222, 5143955112844958, 6599099393436806, 0, 21, 0, 0, 0, 5931748636723426, 6476624541666066, 212117782665288734, 5373612724563350, 5482382613212482, 806267426235760638, 1170943250737900870, 0, 4273942432389281674] ++ tail) = some tail from by
      intro tail
      rfl) suffix59
  | decide +kernel

noncomputable def run_root_9 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_9.v).add T2_8.v).add T3_9.v).add v.v) T1_9 T2_8 T3_9 v L5

noncomputable def run_root_9_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_9.v).add T2_8.v).add T3_9.v).add T4_0.v).add v.v) T1_9 T2_8 T3_9 T4_0 v

theorem ok_root_9_0_0 : run_root_9_0 T5_0 suffix59 = some suffix59 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_0 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix59
  | decide +kernel

theorem ok_root_9_0_1 : run_root_9_0 T5_1 suffix59 = some suffix59 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_0 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix59
  | decide +kernel

theorem ok_root_9_0_2 : run_root_9_0 T5_2 suffix59 = some suffix59 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_0 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix59
  | decide +kernel

theorem ok_root_9_0_3 : run_root_9_0 T5_3 suffix59 = some suffix62 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_0 T5_3 ([0, 3173033069897004882, 3047309730647062330] ++ tail) = some tail from by
      intro tail
      rfl) suffix62
  | decide +kernel

theorem ok_root_9_0_4_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_9.l.v).add T4_0.l.v).add T5_4.l.v) T1_9.l T2_8.l T3_9.l T4_0.l T5_4.l suffix63 = some suffix64 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_9.l.v).add T4_0.l.v).add T5_4.l.v) T1_9.l T2_8.l T3_9.l T4_0.l T5_4.l ([4608894587964266702] ++ tail) = some tail from by
      intro tail
      rfl) suffix64
  | decide +kernel

theorem ok_root_9_0_4_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_9.l.v).add T4_0.l.v).add T5_4.r.v) T1_9.l T2_8.l T3_9.l T4_0.l T5_4.r suffix64 = some suffix65 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_9.l.v).add T4_0.l.v).add T5_4.r.v) T1_9.l T2_8.l T3_9.l T4_0.l T5_4.r ([4607259474000430114] ++ tail) = some tail from by
      intro tail
      rfl) suffix65
  | decide +kernel

theorem ok_root_9_0_4_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_9.l.v).add T4_0.r.v).add T5_4.l.v) T1_9.l T2_8.l T3_9.l T4_0.r T5_4.l suffix65 = some suffix66 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_9.l.v).add T4_0.r.v).add T5_4.l.v) T1_9.l T2_8.l T3_9.l T4_0.r T5_4.l ([4609302354038719406] ++ tail) = some tail from by
      intro tail
      rfl) suffix66
  | decide +kernel

theorem ok_root_9_0_4_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_9.l.v).add T4_0.r.v).add T5_4.r.v) T1_9.l T2_8.l T3_9.l T4_0.r T5_4.r suffix66 = some suffix67 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_9.l.v).add T4_0.r.v).add T5_4.r.v) T1_9.l T2_8.l T3_9.l T4_0.r T5_4.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix67
  | decide +kernel

theorem ok_root_9_0_4_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_9.r.v).add T4_0.l.v).add T5_4.l.v) T1_9.l T2_8.l T3_9.r T4_0.l T5_4.l suffix67 = some suffix68 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_9.r.v).add T4_0.l.v).add T5_4.l.v) T1_9.l T2_8.l T3_9.r T4_0.l T5_4.l ([4076554327661512378] ++ tail) = some tail from by
      intro tail
      rfl) suffix68
  | decide +kernel

theorem ok_root_9_0_4_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_9.r.v).add T4_0.l.v).add T5_4.r.v) T1_9.l T2_8.l T3_9.r T4_0.l T5_4.r suffix68 = some suffix69 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_9.r.v).add T4_0.l.v).add T5_4.r.v) T1_9.l T2_8.l T3_9.r T4_0.l T5_4.r ([3922641437700777794] ++ tail) = some tail from by
      intro tail
      rfl) suffix69
  | decide +kernel

theorem ok_root_9_0_4_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_9.r.v).add T4_0.r.v).add T5_4.l.v) T1_9.l T2_8.l T3_9.r T4_0.r T5_4.l suffix69 = some suffix70 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_9.r.v).add T4_0.r.v).add T5_4.l.v) T1_9.l T2_8.l T3_9.r T4_0.r T5_4.l ([3573210487906895626] ++ tail) = some tail from by
      intro tail
      rfl) suffix70
  | decide +kernel

theorem ok_root_9_0_4_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_9.r.v).add T4_0.r.v).add T5_4.r.v) T1_9.l T2_8.l T3_9.r T4_0.r T5_4.r suffix70 = some suffix71 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_9.r.v).add T4_0.r.v).add T5_4.r.v) T1_9.l T2_8.l T3_9.r T4_0.r T5_4.r ([4607661984483554970] ++ tail) = some tail from by
      intro tail
      rfl) suffix71
  | decide +kernel

theorem ok_root_9_0_4_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_9.l.v).add T4_0.l.v).add T5_4.l.v) T1_9.l T2_8.r T3_9.l T4_0.l T5_4.l suffix71 = some suffix71 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_9.l.v).add T4_0.l.v).add T5_4.l.v) T1_9.l T2_8.r T3_9.l T4_0.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix71
  | decide +kernel

theorem ok_root_9_0_4_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_9.l.v).add T4_0.l.v).add T5_4.r.v) T1_9.l T2_8.r T3_9.l T4_0.l T5_4.r suffix71 = some suffix71 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_9.l.v).add T4_0.l.v).add T5_4.r.v) T1_9.l T2_8.r T3_9.l T4_0.l T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix71
  | decide +kernel

theorem ok_root_9_0_4_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_9.l.v).add T4_0.r.v).add T5_4.l.v) T1_9.l T2_8.r T3_9.l T4_0.r T5_4.l suffix71 = some suffix71 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_9.l.v).add T4_0.r.v).add T5_4.l.v) T1_9.l T2_8.r T3_9.l T4_0.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix71
  | decide +kernel

theorem ok_root_9_0_4_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_9.l.v).add T4_0.r.v).add T5_4.r.v) T1_9.l T2_8.r T3_9.l T4_0.r T5_4.r suffix71 = some suffix71 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_9.l.v).add T4_0.r.v).add T5_4.r.v) T1_9.l T2_8.r T3_9.l T4_0.r T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix71
  | decide +kernel

theorem ok_root_9_0_4_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_9.r.v).add T4_0.l.v).add T5_4.l.v) T1_9.l T2_8.r T3_9.r T4_0.l T5_4.l suffix71 = some suffix71 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_9.r.v).add T4_0.l.v).add T5_4.l.v) T1_9.l T2_8.r T3_9.r T4_0.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix71
  | decide +kernel

theorem ok_root_9_0_4_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_9.r.v).add T4_0.l.v).add T5_4.r.v) T1_9.l T2_8.r T3_9.r T4_0.l T5_4.r suffix71 = some suffix71 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_9.r.v).add T4_0.l.v).add T5_4.r.v) T1_9.l T2_8.r T3_9.r T4_0.l T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix71
  | decide +kernel

theorem ok_root_9_0_4_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_9.r.v).add T4_0.r.v).add T5_4.l.v) T1_9.l T2_8.r T3_9.r T4_0.r T5_4.l suffix71 = some suffix71 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_9.r.v).add T4_0.r.v).add T5_4.l.v) T1_9.l T2_8.r T3_9.r T4_0.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix71
  | decide +kernel

theorem ok_root_9_0_4_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_9.r.v).add T4_0.r.v).add T5_4.r.v) T1_9.l T2_8.r T3_9.r T4_0.r T5_4.r suffix71 = some suffix71 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_9.r.v).add T4_0.r.v).add T5_4.r.v) T1_9.l T2_8.r T3_9.r T4_0.r T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix71
  | decide +kernel

theorem ok_root_9_0_4_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.l.v).add T4_0.l.v).add T5_4.l.v) T1_9.r T2_8.l T3_9.l T4_0.l T5_4.l suffix71 = some suffix77 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.l.v).add T4_0.l.v).add T5_4.l.v) T1_9.r T2_8.l T3_9.l T4_0.l T5_4.l ([0, 21, 21, 5, 5, 3690473647786432066] ++ tail) = some tail from by
      intro tail
      rfl) suffix77
  | decide +kernel

theorem ok_root_9_0_4_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.l.v).add T4_0.l.v).add T5_4.r.v) T1_9.r T2_8.l T3_9.l T4_0.l T5_4.r suffix77 = some suffix87 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.l.v).add T4_0.l.v).add T5_4.r.v) T1_9.r T2_8.l T3_9.l T4_0.l T5_4.r ([0, 21, 21, 21, 3941813691116164522, 4607357464164176846, 4293481532758168618, 4608113952856650350, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix87
  | decide +kernel

theorem ok_root_9_0_4_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.l.v).add T4_0.r.v).add T5_4.l.v) T1_9.r T2_8.l T3_9.l T4_0.r T5_4.l suffix87 = some suffix101 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.l.v).add T4_0.r.v).add T5_4.l.v) T1_9.r T2_8.l T3_9.l T4_0.r T5_4.l ([0, 21, 4610208478519387274, 3520066267543246626, 0, 21, 21, 4159365809749104922, 21, 5, 3281121199077201762, 3128807613513341258, 3291601751026702218, 3873092570600531266] ++ tail) = some tail from by
      intro tail
      rfl) suffix101
  | decide +kernel

theorem ok_root_9_0_4_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.l.v).add T4_0.r.v).add T5_4.r.v) T1_9.r T2_8.l T3_9.l T4_0.r T5_4.r suffix101 = some suffix111 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.l.v).add T4_0.r.v).add T5_4.r.v) T1_9.r T2_8.l T3_9.l T4_0.r T5_4.r ([0, 21, 21, 21, 4609920848743912038, 4609516970140885190, 3237250287046165786, 9, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix111
  | decide +kernel

theorem ok_root_9_0_4_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.r.v).add T4_0.l.v).add T5_4.l.v) T1_9.r T2_8.l T3_9.r T4_0.l T5_4.l suffix111 = some suffix179 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.r.v).add T4_0.l.v).add T5_4.l.v) T1_9.r T2_8.l T3_9.r T4_0.l T5_4.l ([0, 4094288595517945586, 3914983847032706986, 4292675153555035778, 3886814831576029210, 3662548711873935586, 3977123644325505050, 3590646728451168162, 3352711810812745802, 0, 5, 3851446317058406242, 3788830993612281946, 4040702856922142546, 3779423606744889458, 3797244628647073706, 3923635251196246226, 3968425128664299474, 21, 21, 4040491458556336490, 3986944795271502514, 4256813353168542290, 5, 5, 3343432576709695418, 5, 3432967947889416178, 3298325842442066178, 3415199710976153634, 5, 5, 5, 3492015621460204082, 3450546639356524762, 3154262563869620690, 0, 3725230714426579130, 3734035749570942970, 3842394304115235146, 3869160986980808786, 3662030614263593234, 3661819662650128466, 3752154936692644298, 3760889637452642522, 4067266559666772418, 4220775292072893330, 4436534718061755162, 1, 13, 4310240130981493658, 3396912444830914826, 3459703509631473730, 3361112097013373346, 3491386804769151162, 3369666357858842994, 3351449812418861218, 3351814291933256306, 2435, 5, 3572508695004715498, 3473948051431758666, 3608818623142959874, 3698235384656829074, 3581752542595390566, 3770521114271292494, 3699462532986051098, 3798065873000864918] ++ tail) = some tail from by
      intro tail
      rfl) suffix179
  | decide +kernel

theorem ok_root_9_0_4_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.r.v).add T4_0.l.v).add T5_4.r.v) T1_9.r T2_8.l T3_9.r T4_0.l T5_4.r suffix179 = some suffix381 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.r.v).add T4_0.l.v).add T5_4.r.v) T1_9.r T2_8.l T3_9.r T4_0.l T5_4.r ([0, 4192857914430379538, 17, 4607206259975996698, 4174843558074680578, 17, 3985691566791223090, 3706468887523714754, 21, 21, 4445057993949047522, 3976684400835340802, 4049218230848329322, 4039736325720167842, 0, 3878248158526232178, 3905023628894909810, 4166495998014961138, 4274213210863399994, 3806032071605425874, 3814793143464613346, 4031185458536543890, 4084868246179759378, 21, 21, 21, 21, 4184263719372601546, 4238008002357409786, 4607592824286828962, 4607285201381972082, 3473518254490654402, 3644299090889569618, 3500830148867921498, 3788652005220684774, 3545254671142672114, 3527011771783443914, 2435, 2455, 5, 3644619726790858738, 3537139973595601170, 3771089917413693482, 3599557007356467442, 3788334538342537274, 3662915067474614698, 2463, 0, 3940762335233127514, 4246901608141898390, 3949664195491955166, 3796541405020775666, 17, 3904627727107015670, 3670440717922304838, 21, 21, 21, 4102785827326523194, 17, 4373001546843285322, 4075764220151309930, 3653025055686153198, 13, 4049280950323286070, 3508998459096653830, 3517732108393772170, 3490367703520305966, 2455, 3490315403343609862, 3878389359468091122, 4282974892514612578, 4211981358471321226, 4607630305271477230, 4039982230162962218, 3940656953730635298, 2463, 4265313463805941550, 3661503699085752314, 3472282385923737418, 0, 3733815993274545962, 3733578653382075978, 3895883715151140642, 3868598466441061858, 3661599914943661954, 17, 3769597975703422906, 3607389498924377770, 4094024420669470986, 4084771093968861258, 4544225448141748786, 4318957844818880754, 4012792321221081434, 3877605382126962834, 4273921311900662418, 4003705716167125330, 3441486972781467474, 3423235277329225274, 2435, 2435, 3333224488065775538, 3296949589421090474, 2435, 2435, 3734282168881387874, 3850980115538417818, 3842614489463659154, 2463, 3715968480013711826, 3715669601829845234, 3986131036852591586, 2463, 0, 17, 3643418716682536186, 17, 3431749353715467722, 17, 17, 17, 4039734976799434714, 3796540837129717514, 17, 3769518844488370258, 17, 3386933998995457298, 17, 2463, 2467, 3251649899335665050, 17, 2467, 2467, 3868651681168766866, 3652426285404210874, 2463, 2463, 3616397102014257146, 17, 2463, 2467, 3842641624655993162, 4310075242052589914, 0, 21, 21, 21, 21, 21, 21, 21, 5, 3761677634304481858, 3690252954687773642, 3915195553121573834, 21, 0, 21, 17, 21, 21, 21, 21, 21, 3986457539561658882, 4346103618449971642, 4320084276038081514, 4607787195469052786, 21, 21, 3994919218226141970, 3742498105573808730, 4472502121912082038, 0, 4192857295627868618, 17, 4535130304122399570, 4219878669169723978, 17, 4192856629371841346, 17, 21, 21, 1, 4382007512448830894, 4238043143502568098, 4066757038570011074, 2463, 2463, 4021720613042797250, 17, 2463, 2467, 4121538547171728550, 4454206862631378214, 4392215695841148926, 4454918829239754750, 1, 1, 4202734348992651262, 4265362702816325630] ++ tail) = some tail from by
      intro tail
      rfl) suffix381
  | decide +kernel

theorem ok_root_9_0_4_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.r.v).add T4_0.r.v).add T5_4.l.v) T1_9.r T2_8.l T3_9.r T4_0.r T5_4.l suffix381 = some suffix502 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.r.v).add T4_0.r.v).add T5_4.l.v) T1_9.r T2_8.l T3_9.r T4_0.r T5_4.l ([0, 4185647330202744794, 0, 13, 21, 21, 21, 21, 4608475692857776490, 21, 4454680826038933794, 4607451498481264626, 13, 4590008054746949882, 21, 21, 3664056535076349874, 3833733171155929274, 13, 3474985488090142898, 0, 3969256075508586730, 2443, 4510417070768265906, 2443, 4230077306497931738, 2443, 4185902346951965658, 2443, 21, 21, 4284524649129188510, 4608493516769909854, 13, 3979141382871150022, 3217885596974323986, 2443, 3146847962248780434, 2443, 3262754149850159594, 2435, 3147018682870275334, 2443, 5, 3443285230889212634, 3602726805670207262, 3407097623495056406, 3555698878965619726, 3345282120552767486, 3282566079432105982, 3030267246885071306, 0, 3619992506111642638, 3354403787856783834, 3110676730040642678, 2451, 2156209273501653634, 3029836321933512182, 17, 3602876559395288086, 17, 2085162998290271614, 2443, 17, 1679083482597456418, 2408833533249424390, 2255614096838134966, 17, 2947922623747250978, 0, 4184763752350374618, 2435, 3582305647407426598, 2447, 4031412202745273306, 2435, 13, 2447, 13, 4518126382752619838, 3537577513282669966, 4013723224286498062, 13, 3307569737294158658, 2435, 2804691441111744374, 2435, 3343219362260590046, 2435, 2290854472938458878, 2435, 3501531915708538286, 3726588665741188654, 3011720821339037694, 2876802025077133310, 3546373607821320150, 3600188104721825766, 13, 2525208778243239934, 13, 0, 13, 2451, 13, 13, 13, 1742677925182549630, 2443, 13, 1525890554724195010, 13, 2447, 1381731222974659410, 13, 2075373084137475422, 13, 13, 4331231746742820230, 2976286085570989246, 3290363319219973670, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix502
  | decide +kernel

theorem ok_root_9_0_4_b23_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_9.r.l T2_8.l.l T3_9.r.l T4_0.r.l T5_4.r.l suffix503 = some suffix520 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_9.r.l T2_8.l.l T3_9.r.l T4_0.r.l T5_4.r.l ([0, 21, 21, 21, 21, 21, 21, 21, 21, 4598180673949910666, 4309950671049917794, 4607758844962801458, 4607442502981195026, 21, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix520
  | decide +kernel

theorem ok_root_9_0_4_b23_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_9.r.l T2_8.l.l T3_9.r.l T4_0.r.l T5_4.r.r suffix520 = some suffix521 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_9.r.l T2_8.l.l T3_9.r.l T4_0.r.l T5_4.r.r ([4607531713343681510] ++ tail) = some tail from by
      intro tail
      rfl) suffix521
  | decide +kernel

theorem ok_root_9_0_4_b23_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_9.r.l T2_8.l.l T3_9.r.l T4_0.r.r T5_4.r.l suffix521 = some suffix522 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_9.r.l T2_8.l.l T3_9.r.l T4_0.r.r T5_4.r.l ([3952172895622395458] ++ tail) = some tail from by
      intro tail
      rfl) suffix522
  | decide +kernel

theorem ok_root_9_0_4_b23_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_9.r.l T2_8.l.l T3_9.r.l T4_0.r.r T5_4.r.r suffix522 = some suffix523 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_9.r.l T2_8.l.l T3_9.r.l T4_0.r.r T5_4.r.r ([3388942665201481226] ++ tail) = some tail from by
      intro tail
      rfl) suffix523
  | decide +kernel

theorem ok_root_9_0_4_b23_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_9.r.l T2_8.l.l T3_9.r.r T4_0.r.l T5_4.r.l suffix523 = some suffix524 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_9.r.l T2_8.l.l T3_9.r.r T4_0.r.l T5_4.r.l ([4571158044564625290] ++ tail) = some tail from by
      intro tail
      rfl) suffix524
  | decide +kernel

theorem ok_root_9_0_4_b23_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_9.r.l T2_8.l.l T3_9.r.r T4_0.r.l T5_4.r.r suffix524 = some suffix525 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_9.r.l T2_8.l.l T3_9.r.r T4_0.r.l T5_4.r.r ([4039734563163362986] ++ tail) = some tail from by
      intro tail
      rfl) suffix525
  | decide +kernel

theorem ok_root_9_0_4_b23_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_9.r.l T2_8.l.l T3_9.r.r T4_0.r.r T5_4.r.l suffix525 = some suffix526 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_9.r.l T2_8.l.l T3_9.r.r T4_0.r.r T5_4.r.l ([3136739699574438162] ++ tail) = some tail from by
      intro tail
      rfl) suffix526
  | decide +kernel

theorem ok_root_9_0_4_b23_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_9.r.l T2_8.l.l T3_9.r.r T4_0.r.r T5_4.r.r suffix526 = some suffix527 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_9.r.l T2_8.l.l T3_9.r.r T4_0.r.r T5_4.r.r ([2902342473181296698] ++ tail) = some tail from by
      intro tail
      rfl) suffix527
  | decide +kernel

theorem ok_root_9_0_4_b23_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_9.r.l T2_8.l.r T3_9.r.l T4_0.r.l T5_4.r.l suffix527 = some suffix528 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_9.r.l T2_8.l.r T3_9.r.l T4_0.r.l T5_4.r.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix528
  | decide +kernel

theorem ok_root_9_0_4_b23_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_9.r.l T2_8.l.r T3_9.r.l T4_0.r.l T5_4.r.r suffix528 = some suffix529 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_9.r.l T2_8.l.r T3_9.r.l T4_0.r.l T5_4.r.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix529
  | decide +kernel

theorem ok_root_9_0_4_b23_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_9.r.l T2_8.l.r T3_9.r.l T4_0.r.r T5_4.r.l suffix529 = some suffix529 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_9.r.l T2_8.l.r T3_9.r.l T4_0.r.r T5_4.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix529
  | decide +kernel

theorem ok_root_9_0_4_b23_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_9.r.l T2_8.l.r T3_9.r.l T4_0.r.r T5_4.r.r suffix529 = some suffix529 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_9.r.l T2_8.l.r T3_9.r.l T4_0.r.r T5_4.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix529
  | decide +kernel

theorem ok_root_9_0_4_b23_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_9.r.l T2_8.l.r T3_9.r.r T4_0.r.l T5_4.r.l suffix529 = some suffix530 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_9.r.l T2_8.l.r T3_9.r.r T4_0.r.l T5_4.r.l ([3986943517710216246] ++ tail) = some tail from by
      intro tail
      rfl) suffix530
  | decide +kernel

theorem ok_root_9_0_4_b23_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_9.r.l T2_8.l.r T3_9.r.r T4_0.r.l T5_4.r.r suffix530 = some suffix531 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_9.r.l T2_8.l.r T3_9.r.r T4_0.r.l T5_4.r.r ([4607371608443313622] ++ tail) = some tail from by
      intro tail
      rfl) suffix531
  | decide +kernel

theorem ok_root_9_0_4_b23_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_9.r.l T2_8.l.r T3_9.r.r T4_0.r.r T5_4.r.l suffix531 = some suffix532 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_9.r.l T2_8.l.r T3_9.r.r T4_0.r.r T5_4.r.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix532
  | decide +kernel

theorem ok_root_9_0_4_b23_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_9.r.l T2_8.l.r T3_9.r.r T4_0.r.r T5_4.r.r suffix532 = some suffix533 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_9.r.l T2_8.l.r T3_9.r.r T4_0.r.r T5_4.r.r ([2830706829044579242] ++ tail) = some tail from by
      intro tail
      rfl) suffix533
  | decide +kernel

theorem ok_root_9_0_4_b23_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_9.r.r T2_8.l.l T3_9.r.l T4_0.r.l T5_4.r.l suffix533 = some suffix566 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_9.r.r T2_8.l.l T3_9.r.l T4_0.r.l T5_4.r.l ([0, 2455, 2455, 2455, 2455, 2455, 2455, 2455, 2455, 21, 21, 21, 21, 4608269490936634146, 2455, 4132228585020968270, 2455, 2455, 2455, 2455, 2455, 2435, 2455, 2443, 2455, 3673030590359149154, 4609889829613643274, 3084400106151406562, 4610527107969569966, 2463, 2455, 2471, 2455] ++ tail) = some tail from by
      intro tail
      rfl) suffix566
  | decide +kernel

theorem ok_root_9_0_4_b23_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_9.r.r T2_8.l.l T3_9.r.l T4_0.r.l T5_4.r.r suffix566 = some suffix599 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_9.r.r T2_8.l.l T3_9.r.l T4_0.r.l T5_4.r.r ([0, 4454427855398952966, 3815136807569674246, 3325752461045527022, 9, 2455, 3778527150919594134, 2455, 2676978916748424174, 21, 21, 21, 21, 2455, 4598181380092245538, 2455, 3028540551776393162, 4460503165767930218, 2803213035574853638, 2219143175886852742, 9, 2455, 2658587519720280070, 2455, 1903319181382644582, 4609894969867441730, 9, 9, 9, 2455, 2463, 2455, 2218737688024291250] ++ tail) = some tail from by
      intro tail
      rfl) suffix599
  | decide +kernel

theorem ok_root_9_0_4_b23_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_9.r.r T2_8.l.l T3_9.r.l T4_0.r.r T5_4.r.l suffix599 = some suffix628 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_9.r.r T2_8.l.l T3_9.r.l T4_0.r.r T5_4.r.l ([0, 4610847096367710806, 2552153121585083946, 2201149161292159074, 1, 2451, 2371868089806485306, 2047969393198659890, 1975797759189219378, 21, 21, 2732383972392795090, 2552082125775264346, 2237093991700241138, 2155932724852283922, 4012704545856295354, 1922137923851105946, 1787082359400749154, 1, 2443, 2455, 1651912626129950994, 1624785672818112562, 2264472406756698746, 9, 2129293817263418146, 2039063778509720050, 1895027600652270226, 1858911040271718858] ++ tail) = some tail from by
      intro tail
      rfl) suffix628
  | decide +kernel

theorem ok_root_9_0_4_b23_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_9.r.r T2_8.l.l T3_9.r.l T4_0.r.r T5_4.r.r suffix628 = some suffix648 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_9.r.r T2_8.l.l T3_9.r.l T4_0.r.r T5_4.r.r ([0, 1, 2236575769755121234, 2155379258514470346, 1, 21, 2416851326659475778, 9, 9, 1, 1687708824900425330, 1660555440359888314, 1, 1, 9, 9, 1975886055126284546, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix648
  | decide +kernel

theorem ok_root_9_0_4_b23_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_9.r.r T2_8.l.l T3_9.r.r T4_0.r.l T5_4.r.l suffix648 = some suffix681 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_9.r.r T2_8.l.l T3_9.r.r T4_0.r.l T5_4.r.l ([0, 2435, 2455, 2451, 2455, 2435, 2459, 2447, 2459, 4607837924217801782, 2463, 3591515155133500726, 4607807316948671102, 4184393817108802710, 4309949377572989850, 3208542061266373934, 3208322158383840446, 2435, 2435, 2435, 2455, 2435, 2435, 2435, 2459, 2435, 2463, 2475, 2463, 2435, 2463, 2475, 2459] ++ tail) = some tail from by
      intro tail
      rfl) suffix681
  | decide +kernel

theorem ok_root_9_0_4_b23_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_9.r.r T2_8.l.l T3_9.r.r T4_0.r.l T5_4.r.r suffix681 = some suffix714 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_9.r.r T2_8.l.l T3_9.r.r T4_0.r.l T5_4.r.r ([0, 2455, 3395720804786975430, 2455, 2514673176621872394, 3341676999767004506, 3107490162431202378, 2514496688077403842, 2361418650520385026, 2463, 4003705937666217826, 4607741380627499674, 2839134040613714058, 3922640453470583210, 3598381773894490178, 2902007745022524082, 2658805157529123114, 2455, 2467, 2455, 1758939793024087226, 2459, 2467, 2459, 1632636435880211922, 2463, 2463, 2455, 2455, 2463, 2467, 2459, 2467] ++ tail) = some tail from by
      intro tail
      rfl) suffix714
  | decide +kernel

theorem ok_root_9_0_4_b23_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_9.r.r T2_8.l.l T3_9.r.r T4_0.r.r T5_4.r.l suffix714 = some suffix746 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_9.r.r T2_8.l.l T3_9.r.r T4_0.r.r T5_4.r.l ([0, 2451, 2182505601941108802, 1885795628579887610, 1831638418849708274, 2119454472852732594, 2029242331311372570, 1732629084690684594, 1696477507500374426, 2588171700876500134, 2425893104695982874, 13, 2056826990152383122, 13, 2272682472967601122, 1939706856943000346, 2443, 2459, 1507753294380390834, 1489642353596160210, 2451, 1309396981503736106, 1363602767313779274, 1345500639802415466, 1967093621416004546, 1894891209671006858, 1777907476032838402, 1750798123496938042, 1795895022406876254, 1741707043531062050, 1660796147506420586, 1633686812150373034] ++ tail) = some tail from by
      intro tail
      rfl) suffix746
  | decide +kernel

theorem ok_root_9_0_4_b23_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_9.r.r T2_8.l.l T3_9.r.r T4_0.r.r T5_4.r.r suffix746 = some suffix778 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_9.r.r T2_8.l.l T3_9.r.r T4_0.r.r T5_4.r.r ([0, 2101309262490761018, 2038162359876318866, 1795521918615418906, 5, 1975085173187803138, 5, 5, 2308676742744357362, 2218508276641675538, 2002704870304995802, 9, 2173489339978185386, 2101308952909183394, 1894591944940272218, 5, 1498478286735333170, 1516325731385210474, 1471544564001781778, 1471465536603649898, 1372236562271565818, 1417105639078885162, 1336410058052696226, 5, 1840725109358598546, 1804590948202092746, 1723701930740816274, 9, 1696556964336196130, 1660422828949469522, 1615606623331932674, 1597522010697185650] ++ tail) = some tail from by
      intro tail
      rfl) suffix778
  | decide +kernel

theorem ok_root_9_0_4_b23_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_9.r.r T2_8.l.r T3_9.r.l T4_0.r.l T5_4.r.l suffix778 = some suffix793 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_9.r.r T2_8.l.r T3_9.r.l T4_0.r.l T5_4.r.l ([0, 21, 21, 21, 21, 21, 21, 21, 21, 3907304653297033038, 4177547087136980990, 2994019455779565334, 2723544487314984174, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix793
  | decide +kernel

theorem ok_root_9_0_4_b23_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_9.r.r T2_8.l.r T3_9.r.l T4_0.r.l T5_4.r.r suffix793 = some suffix810 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_9.r.r T2_8.l.r T3_9.r.l T4_0.r.l T5_4.r.r ([0, 21, 21, 21, 21, 21, 21, 21, 21, 4069346736891645670, 4608768597766604850, 2543216127864490874, 9, 21, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix810
  | decide +kernel

theorem ok_root_9_0_4_b23_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_9.r.r T2_8.l.r T3_9.r.l T4_0.r.r T5_4.r.l suffix810 = some suffix811 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_9.r.r T2_8.l.r T3_9.r.l T4_0.r.r T5_4.r.l ([2606389427432000250] ++ tail) = some tail from by
      intro tail
      rfl) suffix811
  | decide +kernel

theorem ok_root_9_0_4_b23_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_9.r.r T2_8.l.r T3_9.r.l T4_0.r.r T5_4.r.r suffix811 = some suffix812 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_9.r.r T2_8.l.r T3_9.r.l T4_0.r.r T5_4.r.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix812
  | decide +kernel

theorem ok_root_9_0_4_b23_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_9.r.r T2_8.l.r T3_9.r.r T4_0.r.l T5_4.r.l suffix812 = some suffix839 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_9.r.r T2_8.l.r T3_9.r.r T4_0.r.l T5_4.r.l ([0, 4356379425111125686, 4563188765834170046, 3483798199668575990, 3528790214806703902, 3959965900946902582, 4094717647757798966, 13, 3235818744960794278, 21, 3897161796063883118, 13, 3771897159369621502, 3825817337858080766, 2858752707821277182, 2615334603063758286, 3483402625675800574, 3492207608827858942, 2633321814698618878, 2462079887791165110, 3528957925991882750, 3501883688693592062, 2741488005979197174, 1, 3353018361475182590, 13, 2660326094886326206] ++ tail) = some tail from by
      intro tail
      rfl) suffix839
  | decide +kernel

theorem ok_root_9_0_4_b23_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_9.r.r T2_8.l.r T3_9.r.r T4_0.r.l T5_4.r.r suffix839 = some suffix872 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_9.r.r T2_8.l.r T3_9.r.r T4_0.r.l T5_4.r.r ([0, 4607873132674690574, 4607468778151820614, 3244932080868769118, 2992625446836214746, 4274369051308469798, 4273920682090675574, 3208647673166601878, 2965339553964874966, 21, 21, 21, 21, 4013982707148304326, 4085710516002664446, 3200009944177852358, 3001728904897707614, 2463, 2463, 2463, 1226398130065682970, 2463, 2467, 3573505437019090542, 3235586584220294130, 3465784677054779390, 3398116556245290950, 2588207654046715286, 9, 3307850569436991486, 3262647601537052670, 2516053006633061966, 2398819000955825454] ++ tail) = some tail from by
      intro tail
      rfl) suffix872
  | decide +kernel

theorem ok_root_9_0_4_b23_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_9.r.r T2_8.l.r T3_9.r.r T4_0.r.r T5_4.r.l suffix872 = some suffix873 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_9.r.r T2_8.l.r T3_9.r.r T4_0.r.r T5_4.r.l ([2273061074333924438] ++ tail) = some tail from by
      intro tail
      rfl) suffix873
  | decide +kernel

theorem ok_root_9_0_4_b23_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_9.r.r T2_8.l.r T3_9.r.r T4_0.r.r T5_4.r.r suffix873 = some suffix897 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_9.r.r T2_8.l.r T3_9.r.r T4_0.r.r T5_4.r.r ([0, 2443890104292621218, 9, 9, 2362754714622712886, 2281593452069714786, 2065763769123224426, 9, 13, 9, 2065904867388447506, 9, 9, 9, 1957774324067933066, 1912650564432624338, 1813756047634184962, 9, 9, 9, 2128946139660987518, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix897
  | decide +kernel

theorem ok_root_9_0_4_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.r.v).add T4_0.r.v).add T5_4.r.v) T1_9.r T2_8.l T3_9.r T4_0.r T5_4.r suffix502 = some suffix897 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_9.r T2_8.l T3_9.r T4_0.r T5_4.r suffix503 = some suffix897
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix533)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix527)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix523)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix521)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix520)
            · exact ok_root_9_0_4_b23_b0
            · exact ok_root_9_0_4_b23_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix522)
            · exact ok_root_9_0_4_b23_b2
            · exact ok_root_9_0_4_b23_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix525)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix524)
            · exact ok_root_9_0_4_b23_b4
            · exact ok_root_9_0_4_b23_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix526)
            · exact ok_root_9_0_4_b23_b6
            · exact ok_root_9_0_4_b23_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix529)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix529)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix528)
            · exact ok_root_9_0_4_b23_b8
            · exact ok_root_9_0_4_b23_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix529)
            · exact ok_root_9_0_4_b23_b10
            · exact ok_root_9_0_4_b23_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix531)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix530)
            · exact ok_root_9_0_4_b23_b12
            · exact ok_root_9_0_4_b23_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix532)
            · exact ok_root_9_0_4_b23_b14
            · exact ok_root_9_0_4_b23_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix778)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix648)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix599)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix566)
            · exact ok_root_9_0_4_b23_b16
            · exact ok_root_9_0_4_b23_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix628)
            · exact ok_root_9_0_4_b23_b18
            · exact ok_root_9_0_4_b23_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix714)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix681)
            · exact ok_root_9_0_4_b23_b20
            · exact ok_root_9_0_4_b23_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix746)
            · exact ok_root_9_0_4_b23_b22
            · exact ok_root_9_0_4_b23_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix812)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix810)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix793)
            · exact ok_root_9_0_4_b23_b24
            · exact ok_root_9_0_4_b23_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix811)
            · exact ok_root_9_0_4_b23_b26
            · exact ok_root_9_0_4_b23_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix872)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix839)
            · exact ok_root_9_0_4_b23_b28
            · exact ok_root_9_0_4_b23_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix873)
            · exact ok_root_9_0_4_b23_b30
            · exact ok_root_9_0_4_b23_b31

theorem ok_root_9_0_4_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.l.v).add T4_0.l.v).add T5_4.l.v) T1_9.r T2_8.r T3_9.l T4_0.l T5_4.l suffix897 = some suffix897 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.l.v).add T4_0.l.v).add T5_4.l.v) T1_9.r T2_8.r T3_9.l T4_0.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix897
  | decide +kernel

theorem ok_root_9_0_4_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.l.v).add T4_0.l.v).add T5_4.r.v) T1_9.r T2_8.r T3_9.l T4_0.l T5_4.r suffix897 = some suffix897 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.l.v).add T4_0.l.v).add T5_4.r.v) T1_9.r T2_8.r T3_9.l T4_0.l T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix897
  | decide +kernel

theorem ok_root_9_0_4_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.l.v).add T4_0.r.v).add T5_4.l.v) T1_9.r T2_8.r T3_9.l T4_0.r T5_4.l suffix897 = some suffix897 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.l.v).add T4_0.r.v).add T5_4.l.v) T1_9.r T2_8.r T3_9.l T4_0.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix897
  | decide +kernel

theorem ok_root_9_0_4_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.l.v).add T4_0.r.v).add T5_4.r.v) T1_9.r T2_8.r T3_9.l T4_0.r T5_4.r suffix897 = some suffix897 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.l.v).add T4_0.r.v).add T5_4.r.v) T1_9.r T2_8.r T3_9.l T4_0.r T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix897
  | decide +kernel

theorem ok_root_9_0_4_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.r.v).add T4_0.l.v).add T5_4.l.v) T1_9.r T2_8.r T3_9.r T4_0.l T5_4.l suffix897 = some suffix897 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.r.v).add T4_0.l.v).add T5_4.l.v) T1_9.r T2_8.r T3_9.r T4_0.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix897
  | decide +kernel


end MUB6Joint.Seed0Native.Slab09_08
