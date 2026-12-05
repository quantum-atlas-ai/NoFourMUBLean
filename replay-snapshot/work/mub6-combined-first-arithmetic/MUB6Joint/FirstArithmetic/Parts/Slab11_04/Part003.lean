import MUB6Joint.FirstArithmetic.Parts.Slab11_04.Part002

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab11_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_10_4_6 : run_root_10_4 T5_6 suffix2377 = some suffix2378 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_4 T5_6 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2378
  | decide +kernel

theorem ok_root_10_4_7 : run_root_10_4 T5_7 suffix2378 = some suffix2378 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_4 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2378
  | decide +kernel

theorem ok_root_10_4_8 : run_root_10_4 T5_8 suffix2378 = some suffix2378 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_4 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2378
  | decide +kernel

theorem ok_root_10_4_9 : run_root_10_4 T5_9 suffix2378 = some suffix2378 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_4 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2378
  | decide +kernel

theorem ok_root_10_4_10 : run_root_10_4 T5_10 suffix2378 = some suffix2378 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_4 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2378
  | decide +kernel

theorem ok_root_10_4_11 : run_root_10_4 T5_11 suffix2378 = some suffix2378 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_4 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2378
  | decide +kernel

theorem ok_root_10_4 : run_root_10 T4_4 suffix2035 = some suffix2378 := by
  have h12 : allH [] run_root_10_4 suffix2378 = some suffix2378 := rfl
  have h11 := prepend (f := run_root_10_4) ok_root_10_4_11 h12
  have h10 := prepend (f := run_root_10_4) ok_root_10_4_10 h11
  have h9 := prepend (f := run_root_10_4) ok_root_10_4_9 h10
  have h8 := prepend (f := run_root_10_4) ok_root_10_4_8 h9
  have h7 := prepend (f := run_root_10_4) ok_root_10_4_7 h8
  have h6 := prepend (f := run_root_10_4) ok_root_10_4_6 h7
  have h5 := prepend (f := run_root_10_4) ok_root_10_4_5 h6
  have h4 := prepend (f := run_root_10_4) ok_root_10_4_4 h5
  have h3 := prepend (f := run_root_10_4) ok_root_10_4_3 h4
  have h2 := prepend (f := run_root_10_4) ok_root_10_4_2 h3
  have h1 := prepend (f := run_root_10_4) ok_root_10_4_1 h2
  have h0 := prepend (f := run_root_10_4) ok_root_10_4_0 h1
  exact h0

theorem ok_root_10_5 : run_root_10 T4_5 suffix2378 = some suffix2379 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_5 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2379
  | decide +kernel

theorem ok_root_10_6 : run_root_10 T4_6 suffix2379 = some suffix2379 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2379
  | decide +kernel

theorem ok_root_10_7 : run_root_10 T4_7 suffix2379 = some suffix2379 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2379
  | decide +kernel

theorem ok_root_10_8 : run_root_10 T4_8 suffix2379 = some suffix2379 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2379
  | decide +kernel

theorem ok_root_10_9 : run_root_10 T4_9 suffix2379 = some suffix2379 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2379
  | decide +kernel

theorem ok_root_10_10 : run_root_10 T4_10 suffix2379 = some suffix2379 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2379
  | decide +kernel

theorem ok_root_10_11 : run_root_10 T4_11 suffix2379 = some suffix2379 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2379
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix1611 = some suffix2379 := by
  have h12 : allH [] run_root_10 suffix2379 = some suffix2379 := rfl
  have h11 := prepend (f := run_root_10) ok_root_10_11 h12
  have h10 := prepend (f := run_root_10) ok_root_10_10 h11
  have h9 := prepend (f := run_root_10) ok_root_10_9 h10
  have h8 := prepend (f := run_root_10) ok_root_10_8 h9
  have h7 := prepend (f := run_root_10) ok_root_10_7 h8
  have h6 := prepend (f := run_root_10) ok_root_10_6 h7
  have h5 := prepend (f := run_root_10) ok_root_10_5 h6
  have h4 := prepend (f := run_root_10) ok_root_10_4 h5
  have h3 := prepend (f := run_root_10) ok_root_10_3 h4
  have h2 := prepend (f := run_root_10) ok_root_10_2 h3
  have h1 := prepend (f := run_root_10) ok_root_10_1 h2
  have h0 := prepend (f := run_root_10) ok_root_10_0 h1
  exact h0

noncomputable def run_root_11 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_11.v).add T2_4.v).add T3_11.v).add v.v) T1_11 T2_4 T3_11 v L5

theorem ok_root_11_0 : run_root_11 T4_0 suffix2379 = some suffix2379 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2379
  | decide +kernel

theorem ok_root_11_1 : run_root_11 T4_1 suffix2379 = some suffix2379 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2379
  | decide +kernel

theorem ok_root_11_2 : run_root_11 T4_2 suffix2379 = some suffix2380 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_2 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2380
  | decide +kernel

noncomputable def run_root_11_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_11.v).add T2_4.v).add T3_11.v).add T4_3.v).add v.v) T1_11 T2_4 T3_11 T4_3 v

theorem ok_root_11_3_0 : run_root_11_3 T5_0 suffix2380 = some suffix2380 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_3 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2380
  | decide +kernel

theorem ok_root_11_3_1 : run_root_11_3 T5_1 suffix2380 = some suffix2380 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_3 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2380
  | decide +kernel

theorem ok_root_11_3_2 : run_root_11_3 T5_2 suffix2380 = some suffix2380 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_3 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2380
  | decide +kernel

theorem ok_root_11_3_3 : run_root_11_3 T5_3 suffix2380 = some suffix2381 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_3 T5_3 ([7830020343073642] ++ tail) = some tail from by
      intro tail
      rfl) suffix2381
  | decide +kernel

theorem ok_root_11_3_4 : run_root_11_3 T5_4 suffix2381 = some suffix2403 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_3 T5_4 ([0, 4511716165733702, 0, 17, 842179851478756846, 21, 5434450995343014, 5636512416435918, 356881085149450238, 21, 21, 21, 21, 0, 6705408900427262, 21, 21, 21, 21, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix2403
  | decide +kernel

theorem ok_root_11_3_5_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_11.l.v).add T4_3.l.v).add T5_5.l.v) T1_11.l T2_4.l T3_11.l T4_3.l T5_5.l suffix2404 = some suffix2405 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_11.l.v).add T4_3.l.v).add T5_5.l.v) T1_11.l T2_4.l T3_11.l T4_3.l T5_5.l ([1756411575191022426] ++ tail) = some tail from by
      intro tail
      rfl) suffix2405
  | decide +kernel

theorem ok_root_11_3_5_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_11.l.v).add T4_3.l.v).add T5_5.r.v) T1_11.l T2_4.l T3_11.l T4_3.l T5_5.r suffix2405 = some suffix2405 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_11.l.v).add T4_3.l.v).add T5_5.r.v) T1_11.l T2_4.l T3_11.l T4_3.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2405
  | decide +kernel

theorem ok_root_11_3_5_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_11.l.v).add T4_3.r.v).add T5_5.l.v) T1_11.l T2_4.l T3_11.l T4_3.r T5_5.l suffix2405 = some suffix2581 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_11.l.v).add T4_3.r.v).add T5_5.l.v) T1_11.l T2_4.l T3_11.l T4_3.r T5_5.l ([0, 17, 17, 0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 1031331996437417542, 2476987574626429794, 0, 536646907030949886, 17, 329727555099553790, 2739, 17, 17, 852091737888690174, 17, 17, 17, 5363009444892278, 2747, 17, 17, 17, 17, 303546429976711166, 1280005706092548094, 105695867076505598, 2739, 1703220032267964414, 618815334746238974, 1595406148740247550, 6141815038103198, 175973067706093566, 6414485578984966, 2747, 131881389181562878, 959589592836669438, 6017991361834982, 2747, 0, 17, 17, 2739, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 3440828528535858254, 4139607612967274338, 2739, 4607938311584376274, 3440756901476031998, 17, 3643418730373754398, 4463628608726845546, 2504009275227003466, 4102787579969344994, 2747, 4409032655571563462, 2657130601692716038, 17, 2747, 4129808203187165010, 1720381236279136214, 3179547995510000670, 4854462706109558, 1459174325716359658, 0, 21, 17, 5539094455577774, 707071879838464682, 17, 17, 17, 17, 21, 17, 21, 76568035522320810, 17, 21, 17, 21, 5161651870149878, 21, 2747, 21, 175646693469429614, 21, 4747282405793550, 21, 21, 21, 5781716772366890, 21, 21, 21, 5169692548381822, 0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 1765418885570746578, 3413736734666085578, 2747, 3589377378187891366, 17, 17, 2747, 3463275433292322394, 1022324999215355762, 2837276008682230646, 806152484035261850, 2945362666446385430, 17, 17, 1423144365533632770, 2954368701681177946, 319762276841274966, 0, 17, 17, 17, 17, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2581
  | decide +kernel

theorem ok_root_11_3_5_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_11.l.v).add T4_3.r.v).add T5_5.r.v) T1_11.l T2_4.l T3_11.l T4_3.r T5_5.r suffix2581 = some suffix2587 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_11.l.v).add T4_3.r.v).add T5_5.r.v) T1_11.l T2_4.l T3_11.l T4_3.r T5_5.r ([0, 17, 3913636069931452266, 4174843950276966794, 3053448808017130786, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2587
  | decide +kernel

theorem ok_root_11_3_5_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_11.r.v).add T4_3.l.v).add T5_5.l.v) T1_11.l T2_4.l T3_11.r T4_3.l T5_5.l suffix2587 = some suffix2587 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_11.r.v).add T4_3.l.v).add T5_5.l.v) T1_11.l T2_4.l T3_11.r T4_3.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2587
  | decide +kernel

theorem ok_root_11_3_5_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_11.r.v).add T4_3.l.v).add T5_5.r.v) T1_11.l T2_4.l T3_11.r T4_3.l T5_5.r suffix2587 = some suffix2587 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_11.r.v).add T4_3.l.v).add T5_5.r.v) T1_11.l T2_4.l T3_11.r T4_3.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2587
  | decide +kernel

theorem ok_root_11_3_5_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_11.r.v).add T4_3.r.v).add T5_5.l.v) T1_11.l T2_4.l T3_11.r T4_3.r T5_5.l suffix2587 = some suffix2588 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_11.r.v).add T4_3.r.v).add T5_5.l.v) T1_11.l T2_4.l T3_11.r T4_3.r T5_5.l ([1680486087102823982] ++ tail) = some tail from by
      intro tail
      rfl) suffix2588
  | decide +kernel

theorem ok_root_11_3_5_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_11.r.v).add T4_3.r.v).add T5_5.r.v) T1_11.l T2_4.l T3_11.r T4_3.r T5_5.r suffix2588 = some suffix2588 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_11.r.v).add T4_3.r.v).add T5_5.r.v) T1_11.l T2_4.l T3_11.r T4_3.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2588
  | decide +kernel

theorem ok_root_11_3_5_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_11.l.v).add T4_3.l.v).add T5_5.l.v) T1_11.l T2_4.r T3_11.l T4_3.l T5_5.l suffix2588 = some suffix2589 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_11.l.v).add T4_3.l.v).add T5_5.l.v) T1_11.l T2_4.r T3_11.l T4_3.l T5_5.l ([4881229017934378] ++ tail) = some tail from by
      intro tail
      rfl) suffix2589
  | decide +kernel

theorem ok_root_11_3_5_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_11.l.v).add T4_3.l.v).add T5_5.r.v) T1_11.l T2_4.r T3_11.l T4_3.l T5_5.r suffix2589 = some suffix2589 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_11.l.v).add T4_3.l.v).add T5_5.r.v) T1_11.l T2_4.r T3_11.l T4_3.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2589
  | decide +kernel

theorem ok_root_11_3_5_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_11.l.v).add T4_3.r.v).add T5_5.l.v) T1_11.l T2_4.r T3_11.l T4_3.r T5_5.l suffix2589 = some suffix2598 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_11.l.v).add T4_3.r.v).add T5_5.l.v) T1_11.l T2_4.r T3_11.l T4_3.r T5_5.l ([0, 21, 4512170649647114, 5782128737020290, 130613012325881330, 21, 977288500514396418, 21, 5773929540408490] ++ tail) = some tail from by
      intro tail
      rfl) suffix2598
  | decide +kernel

theorem ok_root_11_3_5_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_11.l.v).add T4_3.r.v).add T5_5.r.v) T1_11.l T2_4.r T3_11.l T4_3.r T5_5.r suffix2598 = some suffix2600 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_11.l.v).add T4_3.r.v).add T5_5.r.v) T1_11.l T2_4.r T3_11.l T4_3.r T5_5.r ([0, 2107746195915870582] ++ tail) = some tail from by
      intro tail
      rfl) suffix2600
  | decide +kernel

theorem ok_root_11_3_5_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_11.r.v).add T4_3.l.v).add T5_5.l.v) T1_11.l T2_4.r T3_11.r T4_3.l T5_5.l suffix2600 = some suffix2600 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_11.r.v).add T4_3.l.v).add T5_5.l.v) T1_11.l T2_4.r T3_11.r T4_3.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2600
  | decide +kernel

theorem ok_root_11_3_5_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_11.r.v).add T4_3.l.v).add T5_5.r.v) T1_11.l T2_4.r T3_11.r T4_3.l T5_5.r suffix2600 = some suffix2600 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_11.r.v).add T4_3.l.v).add T5_5.r.v) T1_11.l T2_4.r T3_11.r T4_3.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2600
  | decide +kernel

theorem ok_root_11_3_5_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_11.r.v).add T4_3.r.v).add T5_5.l.v) T1_11.l T2_4.r T3_11.r T4_3.r T5_5.l suffix2600 = some suffix2600 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_11.r.v).add T4_3.r.v).add T5_5.l.v) T1_11.l T2_4.r T3_11.r T4_3.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2600
  | decide +kernel

theorem ok_root_11_3_5_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_11.r.v).add T4_3.r.v).add T5_5.r.v) T1_11.l T2_4.r T3_11.r T4_3.r T5_5.r suffix2600 = some suffix2600 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_11.r.v).add T4_3.r.v).add T5_5.r.v) T1_11.l T2_4.r T3_11.r T4_3.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2600
  | decide +kernel

theorem ok_root_11_3_5_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_11.l.v).add T4_3.l.v).add T5_5.l.v) T1_11.r T2_4.l T3_11.l T4_3.l T5_5.l suffix2600 = some suffix2601 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_11.l.v).add T4_3.l.v).add T5_5.l.v) T1_11.r T2_4.l T3_11.l T4_3.l T5_5.l ([14737849671643046] ++ tail) = some tail from by
      intro tail
      rfl) suffix2601
  | decide +kernel

theorem ok_root_11_3_5_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_11.l.v).add T4_3.l.v).add T5_5.r.v) T1_11.r T2_4.l T3_11.l T4_3.l T5_5.r suffix2601 = some suffix2601 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_11.l.v).add T4_3.l.v).add T5_5.r.v) T1_11.r T2_4.l T3_11.l T4_3.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2601
  | decide +kernel

theorem ok_root_11_3_5_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_11.l.v).add T4_3.r.v).add T5_5.l.v) T1_11.r T2_4.l T3_11.l T4_3.r T5_5.l suffix2601 = some suffix2729 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_11.l.v).add T4_3.r.v).add T5_5.l.v) T1_11.r T2_4.l T3_11.l T4_3.r T5_5.l ([0, 249029931921412094, 2072812081037790462, 0, 1051795882356256766, 7514237082083302, 827090924873228286, 1353421712126275582, 6924950364974678, 6573930371846134, 7144827172081110, 2747, 726700290604273662, 6836422708932446, 2747, 1017038284095757982, 1, 1, 7796883049881558, 7699212633152982, 8117863697309398, 1, 421854403886149630, 0, 2794311198866721738, 9, 2893804210766994378, 3798675591500826442, 2920041715008261382, 3037363986558135710, 3771371792910977266, 2073164191046331394, 13, 2747, 3699209852642428354, 2378901940524142062, 9, 2747, 3698830671455324210, 2516526432285703082, 9, 2678122974775807174, 1903434505211071418, 1723875898513857410, 13, 9, 2047425847905144182, 9, 0, 1141021810077675518, 2194605787205681138, 6195780304325710, 600025481851493290, 0, 21, 6441749071252718, 21, 2747, 21, 5869341466300246, 21, 6194702837845646, 21, 21, 21, 21, 21, 21, 21, 21, 21, 7339173419044126, 21, 7585430041037926, 1, 6907632109416206, 21, 7171420821458534, 21, 21, 21, 21, 21, 21, 21, 21, 0, 1041479400629635722, 13, 2747, 3208018684247811070, 1261015682724527806, 3270421517769758762, 2747, 3536037387869435602, 68635911322253498, 13, 78096110054868722, 2550431566659486334, 491128695767956494, 2792600410592900834, 2775, 2909606297915618538, 13, 13, 908394513302571522, 13, 1245090484878495158, 9, 709619946964766398, 2974543084763023362, 13, 13, 115576261674846338, 13, 6319430765149542, 2469744248341129202, 6732710440012802, 2505931718631728794, 6151022542654990, 1031807193554222734, 151666038143549438, 2047426384775900182, 21, 7251281216924734, 583959417492204354, 7206750627417550, 1335725053717318726] ++ tail) = some tail from by
      intro tail
      rfl) suffix2729
  | decide +kernel

theorem ok_root_11_3_5_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_11.l.v).add T4_3.r.v).add T5_5.r.v) T1_11.r T2_4.l T3_11.l T4_3.r T5_5.r suffix2729 = some suffix2735 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_11.l.v).add T4_3.r.v).add T5_5.r.v) T1_11.r T2_4.l T3_11.l T4_3.r T5_5.r ([0, 3415359406830004266, 9, 2784653853234029970, 3036801457513011282, 2461687009952188266] ++ tail) = some tail from by
      intro tail
      rfl) suffix2735
  | decide +kernel

theorem ok_root_11_3_5_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_11.r.v).add T4_3.l.v).add T5_5.l.v) T1_11.r T2_4.l T3_11.r T4_3.l T5_5.l suffix2735 = some suffix2735 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_11.r.v).add T4_3.l.v).add T5_5.l.v) T1_11.r T2_4.l T3_11.r T4_3.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2735
  | decide +kernel

theorem ok_root_11_3_5_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_11.r.v).add T4_3.l.v).add T5_5.r.v) T1_11.r T2_4.l T3_11.r T4_3.l T5_5.r suffix2735 = some suffix2735 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_11.r.v).add T4_3.l.v).add T5_5.r.v) T1_11.r T2_4.l T3_11.r T4_3.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2735
  | decide +kernel

theorem ok_root_11_3_5_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_11.r.v).add T4_3.r.v).add T5_5.l.v) T1_11.r T2_4.l T3_11.r T4_3.r T5_5.l suffix2735 = some suffix2736 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_11.r.v).add T4_3.r.v).add T5_5.l.v) T1_11.r T2_4.l T3_11.r T4_3.r T5_5.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2736
  | decide +kernel

theorem ok_root_11_3_5_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_11.r.v).add T4_3.r.v).add T5_5.r.v) T1_11.r T2_4.l T3_11.r T4_3.r T5_5.r suffix2736 = some suffix2737 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_11.r.v).add T4_3.r.v).add T5_5.r.v) T1_11.r T2_4.l T3_11.r T4_3.r T5_5.r ([2911764170568280394] ++ tail) = some tail from by
      intro tail
      rfl) suffix2737
  | decide +kernel

theorem ok_root_11_3_5_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_11.l.v).add T4_3.l.v).add T5_5.l.v) T1_11.r T2_4.r T3_11.l T4_3.l T5_5.l suffix2737 = some suffix2738 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_11.l.v).add T4_3.l.v).add T5_5.l.v) T1_11.r T2_4.r T3_11.l T4_3.l T5_5.l ([6661882596207178] ++ tail) = some tail from by
      intro tail
      rfl) suffix2738
  | decide +kernel

theorem ok_root_11_3_5_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_11.l.v).add T4_3.l.v).add T5_5.r.v) T1_11.r T2_4.r T3_11.l T4_3.l T5_5.r suffix2738 = some suffix2738 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_11.l.v).add T4_3.l.v).add T5_5.r.v) T1_11.r T2_4.r T3_11.l T4_3.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2738
  | decide +kernel

theorem ok_root_11_3_5_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_11.l.v).add T4_3.r.v).add T5_5.l.v) T1_11.r T2_4.r T3_11.l T4_3.r T5_5.l suffix2738 = some suffix2787 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_11.l.v).add T4_3.r.v).add T5_5.l.v) T1_11.r T2_4.r T3_11.l T4_3.r T5_5.l ([0, 21, 6108402936944890, 21, 0, 21, 13, 6293053420340690, 1902001181835882742, 21, 2117324195468670410, 5425852195592410, 2108299601948701670, 21, 21, 1343818556734025734, 21, 21, 1505160188452139750, 13, 13, 7295884746286898, 13, 21, 1748940142119974498, 6670739212749226, 1677129062427358330, 21, 21, 13, 21, 21, 844068685289927342, 21, 5755983590406722, 21, 6688550786446858, 21, 6406615997028338, 21, 7172669295102458, 21, 7419011854207146, 21, 7286528576502530, 21, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix2787
  | decide +kernel

theorem ok_root_11_3_5_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_11.l.v).add T4_3.r.v).add T5_5.r.v) T1_11.r T2_4.r T3_11.l T4_3.r T5_5.r suffix2787 = some suffix2795 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_11.l.v).add T4_3.r.v).add T5_5.r.v) T1_11.r T2_4.r T3_11.l T4_3.r T5_5.r ([0, 1740135477131367110, 2181073956105090570, 835386941753946142, 1678360222989444338, 2083305025445140346, 683416841572880854, 1124381734695982370] ++ tail) = some tail from by
      intro tail
      rfl) suffix2795
  | decide +kernel

theorem ok_root_11_3_5_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_11.r.v).add T4_3.l.v).add T5_5.l.v) T1_11.r T2_4.r T3_11.r T4_3.l T5_5.l suffix2795 = some suffix2795 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_11.r.v).add T4_3.l.v).add T5_5.l.v) T1_11.r T2_4.r T3_11.r T4_3.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2795
  | decide +kernel

theorem ok_root_11_3_5_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_11.r.v).add T4_3.l.v).add T5_5.r.v) T1_11.r T2_4.r T3_11.r T4_3.l T5_5.r suffix2795 = some suffix2795 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_11.r.v).add T4_3.l.v).add T5_5.r.v) T1_11.r T2_4.r T3_11.r T4_3.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2795
  | decide +kernel

theorem ok_root_11_3_5_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_11.r.v).add T4_3.r.v).add T5_5.l.v) T1_11.r T2_4.r T3_11.r T4_3.r T5_5.l suffix2795 = some suffix2796 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_11.r.v).add T4_3.r.v).add T5_5.l.v) T1_11.r T2_4.r T3_11.r T4_3.r T5_5.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2796
  | decide +kernel

theorem ok_root_11_3_5_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_11.r.v).add T4_3.r.v).add T5_5.r.v) T1_11.r T2_4.r T3_11.r T4_3.r T5_5.r suffix2796 = some suffix2797 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_11.r.v).add T4_3.r.v).add T5_5.r.v) T1_11.r T2_4.r T3_11.r T4_3.r T5_5.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2797
  | decide +kernel

theorem ok_root_11_3_5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_11.v).add T2_4.v).add T3_11.v).add T4_3.v).add T5_5.v) T1_11 T2_4 T3_11 T4_3 T5_5 suffix2403 = some suffix2797 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_11 T2_4 T3_11 T4_3 T5_5 suffix2404 = some suffix2797
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix2600)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2588)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2587)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2405)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2405)
            · exact ok_root_11_3_5_b0
            · exact ok_root_11_3_5_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2581)
            · exact ok_root_11_3_5_b2
            · exact ok_root_11_3_5_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2587)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2587)
            · exact ok_root_11_3_5_b4
            · exact ok_root_11_3_5_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2588)
            · exact ok_root_11_3_5_b6
            · exact ok_root_11_3_5_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2600)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2589)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2589)
            · exact ok_root_11_3_5_b8
            · exact ok_root_11_3_5_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2598)
            · exact ok_root_11_3_5_b10
            · exact ok_root_11_3_5_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2600)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2600)
            · exact ok_root_11_3_5_b12
            · exact ok_root_11_3_5_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2600)
            · exact ok_root_11_3_5_b14
            · exact ok_root_11_3_5_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2737)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2735)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2601)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2601)
            · exact ok_root_11_3_5_b16
            · exact ok_root_11_3_5_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2729)
            · exact ok_root_11_3_5_b18
            · exact ok_root_11_3_5_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2735)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2735)
            · exact ok_root_11_3_5_b20
            · exact ok_root_11_3_5_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2736)
            · exact ok_root_11_3_5_b22
            · exact ok_root_11_3_5_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2795)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2738)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2738)
            · exact ok_root_11_3_5_b24
            · exact ok_root_11_3_5_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2787)
            · exact ok_root_11_3_5_b26
            · exact ok_root_11_3_5_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2795)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2795)
            · exact ok_root_11_3_5_b28
            · exact ok_root_11_3_5_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2796)
            · exact ok_root_11_3_5_b30
            · exact ok_root_11_3_5_b31

theorem ok_root_11_3_6 : run_root_11_3 T5_6 suffix2797 = some suffix2798 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_3 T5_6 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2798
  | decide +kernel

theorem ok_root_11_3_7 : run_root_11_3 T5_7 suffix2798 = some suffix2798 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_3 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2798
  | decide +kernel

theorem ok_root_11_3_8 : run_root_11_3 T5_8 suffix2798 = some suffix2798 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_3 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2798
  | decide +kernel

theorem ok_root_11_3_9 : run_root_11_3 T5_9 suffix2798 = some suffix2798 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_3 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2798
  | decide +kernel

theorem ok_root_11_3_10 : run_root_11_3 T5_10 suffix2798 = some suffix2798 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_3 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2798
  | decide +kernel

theorem ok_root_11_3_11 : run_root_11_3 T5_11 suffix2798 = some suffix2798 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_3 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2798
  | decide +kernel

theorem ok_root_11_3 : run_root_11 T4_3 suffix2380 = some suffix2798 := by
  have h12 : allH [] run_root_11_3 suffix2798 = some suffix2798 := rfl
  have h11 := prepend (f := run_root_11_3) ok_root_11_3_11 h12
  have h10 := prepend (f := run_root_11_3) ok_root_11_3_10 h11
  have h9 := prepend (f := run_root_11_3) ok_root_11_3_9 h10
  have h8 := prepend (f := run_root_11_3) ok_root_11_3_8 h9
  have h7 := prepend (f := run_root_11_3) ok_root_11_3_7 h8
  have h6 := prepend (f := run_root_11_3) ok_root_11_3_6 h7
  have h5 := prepend (f := run_root_11_3) ok_root_11_3_5 h6
  have h4 := prepend (f := run_root_11_3) ok_root_11_3_4 h5
  have h3 := prepend (f := run_root_11_3) ok_root_11_3_3 h4
  have h2 := prepend (f := run_root_11_3) ok_root_11_3_2 h3
  have h1 := prepend (f := run_root_11_3) ok_root_11_3_1 h2
  have h0 := prepend (f := run_root_11_3) ok_root_11_3_0 h1
  exact h0

noncomputable def run_root_11_4 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_11.v).add T2_4.v).add T3_11.v).add T4_4.v).add v.v) T1_11 T2_4 T3_11 T4_4 v

theorem ok_root_11_4_0 : run_root_11_4 T5_0 suffix2798 = some suffix2798 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_4 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2798
  | decide +kernel

theorem ok_root_11_4_1 : run_root_11_4 T5_1 suffix2798 = some suffix2798 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_4 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2798
  | decide +kernel

theorem ok_root_11_4_2 : run_root_11_4 T5_2 suffix2798 = some suffix2798 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_4 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2798
  | decide +kernel

theorem ok_root_11_4_3 : run_root_11_4 T5_3 suffix2798 = some suffix2798 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_4 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2798
  | decide +kernel

theorem ok_root_11_4_4 : run_root_11_4 T5_4 suffix2798 = some suffix2850 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_4 T5_4 ([0, 0, 995460233937284558, 13, 86050232414227502, 5913289243619094, 519833511172595150, 609455893064273918, 898125447346532350, 6212587890781154, 6441132076026794, 6062212580093342, 6308039831219678, 0, 1497570425126534630, 2623311605729110842, 1676777737984797638, 0, 21, 0, 7021871070264870, 43516646815440502, 52083207563481086, 340779248837697534, 6898768613567442, 7171327535557562, 6871761842760950, 7170494345833774, 21, 7628852898479106, 21, 7663367214091526, 1345790068593269782, 935829537787489510, 1745347572858142718, 0, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 7940229761116762, 7820781826870218, 1516837870468459058] ++ tail) = some tail from by
      intro tail
      rfl) suffix2850
  | decide +kernel

theorem ok_root_11_4_5_b0_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_11.l.l.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_11.l.l T2_4.l.l T3_11.l.l T4_4.l.l T5_5.l.l suffix2852 = some suffix2881 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_11.l.l.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_11.l.l T2_4.l.l T3_11.l.l T4_4.l.l T5_5.l.l ([0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 896547600967347662, 17, 1005153219210169414, 2242799103780276514, 17, 17, 1040802860811783838, 17, 17, 17, 797943844864928546, 1837475283480389666, 17, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2881
  | decide +kernel

theorem ok_root_11_4_5_b0_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_11.l.l.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_11.l.l T2_4.l.l T3_11.l.l T4_4.l.l T5_5.l.r suffix2881 = some suffix2912 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_11.l.l.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_11.l.l T2_4.l.l T3_11.l.l T4_4.l.l T5_5.l.r ([0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 3386713897815270818, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2912
  | decide +kernel

theorem ok_root_11_4_5_b0_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_11.l.l.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_11.l.l T2_4.l.l T3_11.l.l T4_4.l.r T5_5.l.l suffix2912 = some suffix2921 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_11.l.l.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_11.l.l T2_4.l.l T3_11.l.l T4_4.l.r T5_5.l.l ([0, 17, 2234100077362399106, 9, 1104319800712056086, 2314855916268571250, 2297237737291303106, 1846799408581232306, 1936553856857729346] ++ tail) = some tail from by
      intro tail
      rfl) suffix2921
  | decide +kernel

theorem ok_root_11_4_5_b0_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_11.l.l.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_11.l.l T2_4.l.l T3_11.l.l T4_4.l.r T5_5.l.r suffix2921 = some suffix2945 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_11.l.l.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_11.l.l T2_4.l.l T3_11.l.l T4_4.l.r T5_5.l.r ([0, 17, 17, 17, 17, 17, 17, 17, 3571361809369867150, 4409031717242298582, 3841578341607637094, 4211392427847753734, 3463274455917848242, 4219879673673163782, 3643418733468574898, 4481088735813485014, 3080469475932807966, 3913635724123734190, 3242599539712172126, 3779002840390246406, 17, 17, 3134512130320671826, 3940656840893669846] ++ tail) = some tail from by
      intro tail
      rfl) suffix2945
  | decide +kernel

theorem ok_root_11_4_5_b0_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_11.l.r.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_11.l.l T2_4.l.l T3_11.l.r T4_4.l.l T5_5.l.l suffix2945 = some suffix2946 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_11.l.r.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_11.l.l T2_4.l.l T3_11.l.r T4_4.l.l T5_5.l.l ([2819259013511212018] ++ tail) = some tail from by
      intro tail
      rfl) suffix2946
  | decide +kernel

theorem ok_root_11_4_5_b0_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_11.l.r.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_11.l.l T2_4.l.l T3_11.l.r T4_4.l.l T5_5.l.r suffix2946 = some suffix2947 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_11.l.r.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_11.l.l T2_4.l.l T3_11.l.r T4_4.l.l T5_5.l.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2947
  | decide +kernel

theorem ok_root_11_4_5_b0_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_11.l.r.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_11.l.l T2_4.l.l T3_11.l.r T4_4.l.r T5_5.l.l suffix2947 = some suffix2948 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_11.l.r.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_11.l.l T2_4.l.l T3_11.l.r T4_4.l.r T5_5.l.l ([3332668774563384186] ++ tail) = some tail from by
      intro tail
      rfl) suffix2948
  | decide +kernel

theorem ok_root_11_4_5_b0_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_11.l.r.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_11.l.l T2_4.l.l T3_11.l.r T4_4.l.r T5_5.l.r suffix2948 = some suffix2949 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_11.l.r.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_11.l.l T2_4.l.l T3_11.l.r T4_4.l.r T5_5.l.r ([4021720234026510466] ++ tail) = some tail from by
      intro tail
      rfl) suffix2949
  | decide +kernel

theorem ok_root_11_4_5_b0_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_11.l.l.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_11.l.l T2_4.l.r T3_11.l.l T4_4.l.l T5_5.l.l suffix2949 = some suffix2950 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_11.l.l.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_11.l.l T2_4.l.r T3_11.l.l T4_4.l.l T5_5.l.l ([1504209357395929418] ++ tail) = some tail from by
      intro tail
      rfl) suffix2950
  | decide +kernel

theorem ok_root_11_4_5_b0_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_11.l.l.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_11.l.l T2_4.l.r T3_11.l.l T4_4.l.l T5_5.l.r suffix2950 = some suffix2951 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_11.l.l.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_11.l.l T2_4.l.r T3_11.l.l T4_4.l.l T5_5.l.r ([2558051858537612994] ++ tail) = some tail from by
      intro tail
      rfl) suffix2951
  | decide +kernel

theorem ok_root_11_4_5_b0_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_11.l.l.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_11.l.l T2_4.l.r T3_11.l.l T4_4.l.r T5_5.l.l suffix2951 = some suffix2952 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_11.l.l.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_11.l.l T2_4.l.r T3_11.l.l T4_4.l.r T5_5.l.l ([1828468402212243410] ++ tail) = some tail from by
      intro tail
      rfl) suffix2952
  | decide +kernel

theorem ok_root_11_4_5_b0_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_11.l.l.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_11.l.l T2_4.l.r T3_11.l.l T4_4.l.r T5_5.l.r suffix2952 = some suffix2953 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_11.l.l.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_11.l.l T2_4.l.r T3_11.l.l T4_4.l.r T5_5.l.r ([2963375782424405186] ++ tail) = some tail from by
      intro tail
      rfl) suffix2953
  | decide +kernel

theorem ok_root_11_4_5_b0_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_11.l.r.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_11.l.l T2_4.l.r T3_11.l.r T4_4.l.l T5_5.l.l suffix2953 = some suffix2954 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_11.l.r.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_11.l.l T2_4.l.r T3_11.l.r T4_4.l.l T5_5.l.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2954
  | decide +kernel

theorem ok_root_11_4_5_b0_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_11.l.r.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_11.l.l T2_4.l.r T3_11.l.r T4_4.l.l T5_5.l.r suffix2954 = some suffix2955 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_11.l.r.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_11.l.l T2_4.l.r T3_11.l.r T4_4.l.l T5_5.l.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2955
  | decide +kernel

theorem ok_root_11_4_5_b0_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_11.l.r.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_11.l.l T2_4.l.r T3_11.l.r T4_4.l.r T5_5.l.l suffix2955 = some suffix2956 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_11.l.r.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_11.l.l T2_4.l.r T3_11.l.r T4_4.l.r T5_5.l.l ([2296841612072413706] ++ tail) = some tail from by
      intro tail
      rfl) suffix2956
  | decide +kernel

theorem ok_root_11_4_5_b0_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_11.l.r.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_11.l.l T2_4.l.r T3_11.l.r T4_4.l.r T5_5.l.r suffix2956 = some suffix2957 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_11.l.r.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_11.l.l T2_4.l.r T3_11.l.r T4_4.l.r T5_5.l.r ([3215576450718189378] ++ tail) = some tail from by
      intro tail
      rfl) suffix2957
  | decide +kernel

theorem ok_root_11_4_5_b0_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_11.l.l.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_11.l.r T2_4.l.l T3_11.l.l T4_4.l.l T5_5.l.l suffix2957 = some suffix2990 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_11.l.l.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_11.l.r T2_4.l.l T3_11.l.l T4_4.l.l T5_5.l.l ([0, 104851065204494286, 2739, 348538266809515478, 2739, 699202361484193790, 2739, 483284649315561470, 2739, 5692940468735390, 2739, 195231333324704830, 2739, 32251880086638574, 1423143258274311430, 230872277617520230, 2751, 6968562305138558, 2739, 7311747639918222, 2739, 474981553258573822, 2739, 277139829371691006, 2739, 6678420127018334, 2739, 6951210889215142, 2739, 6317067357441870, 2747, 6598619844529814, 2751] ++ tail) = some tail from by
      intro tail
      rfl) suffix2990
  | decide +kernel

theorem ok_root_11_4_5_b0_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_11.l.l.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_11.l.r T2_4.l.l T3_11.l.l T4_4.l.l T5_5.l.r suffix2990 = some suffix3023 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_11.l.l.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_11.l.r T2_4.l.l T3_11.l.l T4_4.l.l T5_5.l.r ([0, 2739, 4598182990544847798, 2739, 4607559754966139414, 2739, 4373002077059798698, 2739, 4607277296216040746, 2739, 3922642973978764078, 2739, 4201866464768802990, 2751, 17, 2751, 3976685456693769346, 2739, 4608307782395798602, 2739, 4608699312134062742, 2739, 4607963690898671418, 2739, 2739, 2739, 4526469465871253886, 2739, 4346941147816329222, 2747, 2763, 2739, 2739] ++ tail) = some tail from by
      intro tail
      rfl) suffix3023
  | decide +kernel

theorem ok_root_11_4_5_b0_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_11.l.l.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_11.l.r T2_4.l.l T3_11.l.l T4_4.l.r T5_5.l.l suffix3023 = some suffix3054 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_11.l.l.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_11.l.r T2_4.l.l T3_11.l.l T4_4.l.r T5_5.l.l ([0, 529069563464801326, 2739, 9, 1794388446652102370, 528716740491980454, 2743, 646162569661119742, 2743, 357686598689835770, 2751, 1433810188213691914, 375348371794898182, 2751, 1460347021609773274, 268767022815386846, 2739, 5, 1651267156060411970, 7310974755684350, 2743, 133711175182458478, 2743, 7215282842606546, 2751, 7479423515441874, 907988865468340010, 6880258214170054, 2751, 7153177783401686, 2751] ++ tail) = some tail from by
      intro tail
      rfl) suffix3054
  | decide +kernel

theorem ok_root_11_4_5_b0_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_11.l.l.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_11.l.r T2_4.l.l T3_11.l.l T4_4.l.r T5_5.l.r suffix3054 = some suffix3087 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_11.l.l.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_11.l.r T2_4.l.l T3_11.l.l T4_4.l.r T5_5.l.r ([0, 2739, 4607946981004640342, 3806706840595984390, 4230211943402045446, 2743, 4607629294916043678, 2743, 4607990184164778470, 2759, 3977311014871138310, 3000346805609488390, 3707653546328383494, 2743, 4246901666591171166, 2743, 4400244283000004614, 2739, 4609112909376549046, 3029114237705262054, 4303255120311332870, 2739, 2739, 2743, 2743, 2739, 3924240216639422470, 2623447937438486678, 3645421505695981574, 2739, 2739, 2743, 2743] ++ tail) = some tail from by
      intro tail
      rfl) suffix3087
  | decide +kernel

theorem ok_root_11_4_5_b0_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_11.l.r.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_11.l.r T2_4.l.l T3_11.l.r T4_4.l.l T5_5.l.l suffix3087 = some suffix3113 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_11.l.r.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_11.l.r T2_4.l.l T3_11.l.r T4_4.l.l T5_5.l.l ([0, 1163041838167781374, 2215872393626402814, 1032652876236959742, 2162022497844531182, 17, 13, 2450807027265400470, 17, 17, 482795976502341630, 1648322307760979542, 17, 13, 17, 1910837579434315774, 826305699043282942, 1830062885806526462, 2235307145931837406, 402378133445316606, 1261760716167016446, 249493180798455806, 2751, 1775188132945395710, 13, 1712357426074685430] ++ tail) = some tail from by
      intro tail
      rfl) suffix3113
  | decide +kernel


end MUB6Joint.Seed0Native.Slab11_04
