import MUB6Joint.FirstArithmetic.Parts.Slab06_08.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab06_08
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_6.v).add T2_8.v).add v.v) T1_6 T2_8 v L4 L5

noncomputable def run_root_0 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_6.v).add T2_8.v).add T3_0.v).add v.v) T1_6 T2_8 T3_0 v L5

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

theorem ok_root_0_2 : run_root_0 T4_2 suffix0 = some suffix4 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_2 ([2022745150453061638, 0, 6821083189008410, 7252022599997354] ++ tail) = some tail from by
      intro tail
      rfl) suffix4
  | decide +kernel

theorem ok_root_0_3 : run_root_0 T4_3 suffix4 = some suffix6 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_3 ([1559582475173291326, 1280939840131932166] ++ tail) = some tail from by
      intro tail
      rfl) suffix6
  | decide +kernel

theorem ok_root_0_4 : run_root_0 T4_4 suffix6 = some suffix8 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_4 ([637843847840014342, 962032669253394438] ++ tail) = some tail from by
      intro tail
      rfl) suffix8
  | decide +kernel

theorem ok_root_0_5 : run_root_0 T4_5 suffix8 = some suffix15 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_5 ([3080470630492085178, 0, 115338767281047426, 13, 149828248801380746, 1432980307768231874, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix15
  | decide +kernel

noncomputable def run_root_0_6 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_6.v).add T2_8.v).add T3_0.v).add T4_6.v).add v.v) T1_6 T2_8 T3_0 T4_6 v

theorem ok_root_0_6_0 : run_root_0_6 T5_0 suffix15 = some suffix16 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_6 T5_0 ([2963737808616823666] ++ tail) = some tail from by
      intro tail
      rfl) suffix16
  | decide +kernel

theorem ok_root_0_6_1 : run_root_0_6 T5_1 suffix16 = some suffix16 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_6 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix16
  | decide +kernel

theorem ok_root_0_6_2 : run_root_0_6 T5_2 suffix16 = some suffix16 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_6 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix16
  | decide +kernel

theorem ok_root_0_6_3 : run_root_0_6 T5_3 suffix16 = some suffix16 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_6 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix16
  | decide +kernel

theorem ok_root_0_6_4 : run_root_0_6 T5_4 suffix16 = some suffix16 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_6 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix16
  | decide +kernel

theorem ok_root_0_6_5 : run_root_0_6 T5_5 suffix16 = some suffix16 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_6 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix16
  | decide +kernel

theorem ok_root_0_6_6 : run_root_0_6 T5_6 suffix16 = some suffix16 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_6 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix16
  | decide +kernel

theorem ok_root_0_6_7 : run_root_0_6 T5_7 suffix16 = some suffix16 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_6 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix16
  | decide +kernel

theorem ok_root_0_6_8 : run_root_0_6 T5_8 suffix16 = some suffix16 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_6 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix16
  | decide +kernel

theorem ok_root_0_6_9 : run_root_0_6 T5_9 suffix16 = some suffix17 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_6 T5_9 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix17
  | decide +kernel

theorem ok_root_0_6_10_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_0.l.v).add T4_6.l.v).add T5_10.l.v) T1_6.l T2_8.l T3_0.l T4_6.l T5_10.l suffix18 = some suffix22 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_0.l.v).add T4_6.l.v).add T5_10.l.v) T1_6.l T2_8.l T3_0.l T4_6.l T5_10.l ([0, 7744605823678962, 13, 548185708290115778] ++ tail) = some tail from by
      intro tail
      rfl) suffix22
  | decide +kernel

theorem ok_root_0_6_10_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_0.l.v).add T4_6.l.v).add T5_10.r.v) T1_6.l T2_8.l T3_0.l T4_6.l T5_10.r suffix22 = some suffix27 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_0.l.v).add T4_6.l.v).add T5_10.r.v) T1_6.l T2_8.l T3_0.l T4_6.l T5_10.r ([0, 592579591281875490, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix27
  | decide +kernel

theorem ok_root_0_6_10_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_0.l.v).add T4_6.r.v).add T5_10.l.v) T1_6.l T2_8.l T3_0.l T4_6.r T5_10.l suffix27 = some suffix29 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_0.l.v).add T4_6.r.v).add T5_10.l.v) T1_6.l T2_8.l T3_0.l T4_6.r T5_10.l ([0, 1292136809706298654] ++ tail) = some tail from by
      intro tail
      rfl) suffix29
  | decide +kernel

theorem ok_root_0_6_10_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_0.l.v).add T4_6.r.v).add T5_10.r.v) T1_6.l T2_8.l T3_0.l T4_6.r T5_10.r suffix29 = some suffix31 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_0.l.v).add T4_6.r.v).add T5_10.r.v) T1_6.l T2_8.l T3_0.l T4_6.r T5_10.r ([0, 2218369572392672042] ++ tail) = some tail from by
      intro tail
      rfl) suffix31
  | decide +kernel

theorem ok_root_0_6_10_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_0.r.v).add T4_6.l.v).add T5_10.l.v) T1_6.l T2_8.l T3_0.r T4_6.l T5_10.l suffix31 = some suffix34 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_0.r.v).add T4_6.l.v).add T5_10.l.v) T1_6.l T2_8.l T3_0.r T4_6.l T5_10.l ([0, 13, 1777474805321328314] ++ tail) = some tail from by
      intro tail
      rfl) suffix34
  | decide +kernel

theorem ok_root_0_6_10_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_0.r.v).add T4_6.l.v).add T5_10.r.v) T1_6.l T2_8.l T3_0.r T4_6.l T5_10.r suffix34 = some suffix40 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_0.r.v).add T4_6.l.v).add T5_10.r.v) T1_6.l T2_8.l T3_0.r T4_6.l T5_10.r ([0, 13, 13, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix40
  | decide +kernel

theorem ok_root_0_6_10_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_0.r.v).add T4_6.r.v).add T5_10.l.v) T1_6.l T2_8.l T3_0.r T4_6.r T5_10.l suffix40 = some suffix42 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_0.r.v).add T4_6.r.v).add T5_10.l.v) T1_6.l T2_8.l T3_0.r T4_6.r T5_10.l ([0, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix42
  | decide +kernel

theorem ok_root_0_6_10_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_0.r.v).add T4_6.r.v).add T5_10.r.v) T1_6.l T2_8.l T3_0.r T4_6.r T5_10.r suffix42 = some suffix46 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_0.r.v).add T4_6.r.v).add T5_10.r.v) T1_6.l T2_8.l T3_0.r T4_6.r T5_10.r ([0, 3461108462162369058, 3779645975736359402, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix46
  | decide +kernel

theorem ok_root_0_6_10_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_0.l.v).add T4_6.l.v).add T5_10.l.v) T1_6.l T2_8.r T3_0.l T4_6.l T5_10.l suffix46 = some suffix46 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_0.l.v).add T4_6.l.v).add T5_10.l.v) T1_6.l T2_8.r T3_0.l T4_6.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix46
  | decide +kernel

theorem ok_root_0_6_10_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_0.l.v).add T4_6.l.v).add T5_10.r.v) T1_6.l T2_8.r T3_0.l T4_6.l T5_10.r suffix46 = some suffix47 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_0.l.v).add T4_6.l.v).add T5_10.r.v) T1_6.l T2_8.r T3_0.l T4_6.l T5_10.r ([1533321738363657146] ++ tail) = some tail from by
      intro tail
      rfl) suffix47
  | decide +kernel

theorem ok_root_0_6_10_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_0.l.v).add T4_6.r.v).add T5_10.l.v) T1_6.l T2_8.r T3_0.l T4_6.r T5_10.l suffix47 = some suffix47 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_0.l.v).add T4_6.r.v).add T5_10.l.v) T1_6.l T2_8.r T3_0.l T4_6.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix47
  | decide +kernel

theorem ok_root_0_6_10_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_0.l.v).add T4_6.r.v).add T5_10.r.v) T1_6.l T2_8.r T3_0.l T4_6.r T5_10.r suffix47 = some suffix47 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_0.l.v).add T4_6.r.v).add T5_10.r.v) T1_6.l T2_8.r T3_0.l T4_6.r T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix47
  | decide +kernel

theorem ok_root_0_6_10_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_0.r.v).add T4_6.l.v).add T5_10.l.v) T1_6.l T2_8.r T3_0.r T4_6.l T5_10.l suffix47 = some suffix47 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_0.r.v).add T4_6.l.v).add T5_10.l.v) T1_6.l T2_8.r T3_0.r T4_6.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix47
  | decide +kernel

theorem ok_root_0_6_10_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_0.r.v).add T4_6.l.v).add T5_10.r.v) T1_6.l T2_8.r T3_0.r T4_6.l T5_10.r suffix47 = some suffix48 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_0.r.v).add T4_6.l.v).add T5_10.r.v) T1_6.l T2_8.r T3_0.r T4_6.l T5_10.r ([2298678518438562626] ++ tail) = some tail from by
      intro tail
      rfl) suffix48
  | decide +kernel

theorem ok_root_0_6_10_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_0.r.v).add T4_6.r.v).add T5_10.l.v) T1_6.l T2_8.r T3_0.r T4_6.r T5_10.l suffix48 = some suffix48 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_0.r.v).add T4_6.r.v).add T5_10.l.v) T1_6.l T2_8.r T3_0.r T4_6.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix48
  | decide +kernel

theorem ok_root_0_6_10_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_0.r.v).add T4_6.r.v).add T5_10.r.v) T1_6.l T2_8.r T3_0.r T4_6.r T5_10.r suffix48 = some suffix48 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_0.r.v).add T4_6.r.v).add T5_10.r.v) T1_6.l T2_8.r T3_0.r T4_6.r T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix48
  | decide +kernel

theorem ok_root_0_6_10_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_0.l.v).add T4_6.l.v).add T5_10.l.v) T1_6.r T2_8.l T3_0.l T4_6.l T5_10.l suffix48 = some suffix54 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_0.l.v).add T4_6.l.v).add T5_10.l.v) T1_6.r T2_8.l T3_0.l T4_6.l T5_10.l ([0, 7295352455006762, 7031941759182794, 7770172951906746, 7278171856407026, 6899308949645930] ++ tail) = some tail from by
      intro tail
      rfl) suffix54
  | decide +kernel

theorem ok_root_0_6_10_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_0.l.v).add T4_6.l.v).add T5_10.r.v) T1_6.r T2_8.l T3_0.l T4_6.l T5_10.r suffix54 = some suffix86 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_0.l.v).add T4_6.l.v).add T5_10.r.v) T1_6.r T2_8.l T3_0.l T4_6.l T5_10.r ([0, 6706684689660666, 13, 13, 0, 13, 6856046497778154, 13, 13, 13, 13, 13, 13, 13, 6732506100820514, 5747997351303922, 13, 13, 6592197757192490, 581852756534479194, 13, 13, 7128458406537482, 13, 1640066726870424098, 79002107181828754, 13, 6020477556574426, 5782965797612402, 1094383392718670754, 6618353705528018, 221802280164576162] ++ tail) = some tail from by
      intro tail
      rfl) suffix86
  | decide +kernel

theorem ok_root_0_6_10_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_0.l.v).add T4_6.r.v).add T5_10.l.v) T1_6.r T2_8.l T3_0.l T4_6.r T5_10.l suffix86 = some suffix89 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_0.l.v).add T4_6.r.v).add T5_10.l.v) T1_6.r T2_8.l T3_0.l T4_6.r T5_10.l ([0, 8161731617292278, 7241634645159558] ++ tail) = some tail from by
      intro tail
      rfl) suffix89
  | decide +kernel

theorem ok_root_0_6_10_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_0.l.v).add T4_6.r.v).add T5_10.r.v) T1_6.r T2_8.l T3_0.l T4_6.r T5_10.r suffix89 = some suffix119 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_0.l.v).add T4_6.r.v).add T5_10.r.v) T1_6.r T2_8.l T3_0.l T4_6.r T5_10.r ([0, 0, 538596718879448478, 1016022666978532766, 2298141074989783994, 2741066547081518846, 8197251713735966, 13, 1, 6899442611896046, 1523042629929934230, 1, 2847825012558143134, 7585378350640222, 69440360216010318, 2459888400518356110, 2812728780664086254, 367654695252098766, 1632119138459589782, 0, 6652684066336198, 536244130238603174, 1, 1, 1, 1, 1, 2044642200952356462, 1, 590868751113732046] ++ tail) = some tail from by
      intro tail
      rfl) suffix119
  | decide +kernel

theorem ok_root_0_6_10_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_0.r.v).add T4_6.l.v).add T5_10.l.v) T1_6.r T2_8.l T3_0.r T4_6.l T5_10.l suffix119 = some suffix136 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_0.r.v).add T4_6.l.v).add T5_10.l.v) T1_6.r T2_8.l T3_0.r T4_6.l T5_10.l ([0, 403261279682995682, 0, 13, 9, 170195600077022658, 13, 9, 7181706782958978, 8223171109930938, 7621201701398354, 475617940536210270, 710341398393083042, 7876056420386770, 9, 6644757869730426, 1866481560081356858] ++ tail) = some tail from by
      intro tail
      rfl) suffix136
  | decide +kernel

theorem ok_root_0_6_10_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_0.r.v).add T4_6.l.v).add T5_10.r.v) T1_6.r T2_8.l T3_0.r T4_6.l T5_10.r suffix136 = some suffix209 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_0.r.v).add T4_6.l.v).add T5_10.r.v) T1_6.r T2_8.l T3_0.r T4_6.l T5_10.r ([0, 13, 13, 0, 13, 13, 13, 13, 13, 13, 13, 13, 9, 13, 13, 13, 447804695376111362, 1468956329209743146, 13, 13, 1497143407526544498, 13, 13, 13, 7208172245116810, 13, 13, 13, 13, 2522376428894783618, 3000615606424520178, 13, 1123582132948527402, 13, 9, 13, 473880713484789618, 13, 0, 6249502074373682, 13, 50150920866709486, 833605734542264394, 645707992233227362, 13, 789779199273694618, 1774849259681121770, 13, 13, 6970188535097442, 32963357017450610, 13, 25046871599994442, 951636107511596642, 6205152418195250, 17, 6204825958590746, 17, 168124121894540594, 17, 5809791191938802, 17, 6829150667475186, 5932473727002922, 6794420857927570, 338869481653438306, 2179750481220291026, 2612175740702521370, 2981391050979354690, 150303236549954282, 1189662782880852602, 1595738778930051378, 2234251604857932026] ++ tail) = some tail from by
      intro tail
      rfl) suffix209
  | decide +kernel

theorem ok_root_0_6_10_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_0.r.v).add T4_6.r.v).add T5_10.l.v) T1_6.r T2_8.l T3_0.r T4_6.r T5_10.l suffix209 = some suffix236 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_0.r.v).add T4_6.r.v).add T5_10.l.v) T1_6.r T2_8.l T3_0.r T4_6.r T5_10.l ([0, 0, 1481172557827787234, 9, 9, 71888879139376206, 2211087788703010814, 9, 9, 9, 3263712568398245310, 9, 0, 8617869947218770, 7984886588124206, 1, 9, 1183424422480165282, 2543677085229534422, 8152201317305114, 9, 7531699456470046, 8046277723700178, 1940334802635689870, 2984145540941549566, 2803440207690427018, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix236
  | decide +kernel

theorem ok_root_0_6_10_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_0.r.v).add T4_6.r.v).add T5_10.r.v) T1_6.r T2_8.l T3_0.r T4_6.r T5_10.r suffix236 = some suffix378 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_0.r.v).add T4_6.r.v).add T5_10.r.v) T1_6.r T2_8.l T3_0.r T4_6.r T5_10.r ([0, 0, 2434762770505046810, 3688993347214514746, 4349176724131438590, 4392568608522247438, 3254144274616551114, 4607947460450879034, 9, 4608864655414200858, 1107207723844840082, 13, 13, 9, 1623, 2756211440007658526, 3254335685205360638, 4130888964691205918, 1663, 1663, 2839553207541587474, 3725966931959213846, 8030167920053286, 1122992795775900726, 2048404946349408254, 3055615288486674430, 9, 2586627488710862922, 9, 4366101308865748334, 3679449388331654146, 4357032176316424190, 4562866002739601054, 3645007292352776482, 4463075473317685634, 4167775627696352114, 4608033793680739234, 1956993975752969350, 2586337218356927518, 9, 3491415383491652106, 4059312035430951958, 0, 1663, 1663, 1671, 3441556532431855614, 1663, 2337376856981770178, 1671, 1663, 7409421552528354, 5677696056159726, 1, 1, 683125625156827666, 1586269820123638338, 2426263034522676638, 3744094060920647678, 991964290991190014, 1215979462011055502, 1, 1, 2693158943922843014, 1675346608862674850, 1671, 3265117109472353534, 1, 5747292017167662, 7215958195313490, 338077832736050358, 1, 2712496879334739966, 0, 2738196161596779186, 17, 3850584221513219534, 17, 3332671337529927906, 17, 4436052232446639042, 17, 1693361842783206422, 17, 3107956759285735254, 2702168123910932834, 17, 4345980565922069982, 3967678378299620178, 17, 17, 17, 17, 17, 17, 17, 17, 17, 1, 2143721418282273346, 17, 3481289206000594438, 17, 3698855127929106430, 4264915342839422846, 0, 2983461777627657890, 4291938644394993130, 3889018154103958010, 3572487701567307086, 9, 4328837944974816254, 4608635947677484946, 9, 2919708661770147458, 4023598995818711642, 9, 2568734719004596186, 3458772211612993466, 3789683446107728810, 4607768974848191346, 9, 4391140723391165586, 9, 4608270695211477114, 9, 2261343450068342778, 9, 3887980541544852598, 9, 9, 3742498721932438130, 4419299289191542150, 4607347234845854942, 888928303381991422, 2008754964487319278, 1, 3252573666391310334, 2595844509626100498, 3377708246103133286, 9, 4211558859318955598] ++ tail) = some tail from by
      intro tail
      rfl) suffix378
  | decide +kernel

theorem ok_root_0_6_10_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_0.l.v).add T4_6.l.v).add T5_10.l.v) T1_6.r T2_8.r T3_0.l T4_6.l T5_10.l suffix378 = some suffix378 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_0.l.v).add T4_6.l.v).add T5_10.l.v) T1_6.r T2_8.r T3_0.l T4_6.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix378
  | decide +kernel

theorem ok_root_0_6_10_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_0.l.v).add T4_6.l.v).add T5_10.r.v) T1_6.r T2_8.r T3_0.l T4_6.l T5_10.r suffix378 = some suffix379 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_0.l.v).add T4_6.l.v).add T5_10.r.v) T1_6.r T2_8.r T3_0.l T4_6.l T5_10.r ([627623224516472062] ++ tail) = some tail from by
      intro tail
      rfl) suffix379
  | decide +kernel

theorem ok_root_0_6_10_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_0.l.v).add T4_6.r.v).add T5_10.l.v) T1_6.r T2_8.r T3_0.l T4_6.r T5_10.l suffix379 = some suffix379 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_0.l.v).add T4_6.r.v).add T5_10.l.v) T1_6.r T2_8.r T3_0.l T4_6.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix379
  | decide +kernel

theorem ok_root_0_6_10_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_0.l.v).add T4_6.r.v).add T5_10.r.v) T1_6.r T2_8.r T3_0.l T4_6.r T5_10.r suffix379 = some suffix380 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_0.l.v).add T4_6.r.v).add T5_10.r.v) T1_6.r T2_8.r T3_0.l T4_6.r T5_10.r ([1280689150576393822] ++ tail) = some tail from by
      intro tail
      rfl) suffix380
  | decide +kernel

theorem ok_root_0_6_10_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_0.r.v).add T4_6.l.v).add T5_10.l.v) T1_6.r T2_8.r T3_0.r T4_6.l T5_10.l suffix380 = some suffix380 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_0.r.v).add T4_6.l.v).add T5_10.l.v) T1_6.r T2_8.r T3_0.r T4_6.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix380
  | decide +kernel

theorem ok_root_0_6_10_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_0.r.v).add T4_6.l.v).add T5_10.r.v) T1_6.r T2_8.r T3_0.r T4_6.l T5_10.r suffix380 = some suffix381 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_0.r.v).add T4_6.l.v).add T5_10.r.v) T1_6.r T2_8.r T3_0.r T4_6.l T5_10.r ([1802649309550767350] ++ tail) = some tail from by
      intro tail
      rfl) suffix381
  | decide +kernel

theorem ok_root_0_6_10_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_0.r.v).add T4_6.r.v).add T5_10.l.v) T1_6.r T2_8.r T3_0.r T4_6.r T5_10.l suffix381 = some suffix381 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_0.r.v).add T4_6.r.v).add T5_10.l.v) T1_6.r T2_8.r T3_0.r T4_6.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix381
  | decide +kernel

theorem ok_root_0_6_10_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_0.r.v).add T4_6.r.v).add T5_10.r.v) T1_6.r T2_8.r T3_0.r T4_6.r T5_10.r suffix381 = some suffix382 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_0.r.v).add T4_6.r.v).add T5_10.r.v) T1_6.r T2_8.r T3_0.r T4_6.r T5_10.r ([2433293453604261214] ++ tail) = some tail from by
      intro tail
      rfl) suffix382
  | decide +kernel

theorem ok_root_0_6_10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_6.v).add T2_8.v).add T3_0.v).add T4_6.v).add T5_10.v) T1_6 T2_8 T3_0 T4_6 T5_10 suffix17 = some suffix382 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_6 T2_8 T3_0 T4_6 T5_10 suffix18 = some suffix382
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix48)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix46)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix31)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix27)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix22)
            · exact ok_root_0_6_10_b0
            · exact ok_root_0_6_10_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix29)
            · exact ok_root_0_6_10_b2
            · exact ok_root_0_6_10_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix40)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix34)
            · exact ok_root_0_6_10_b4
            · exact ok_root_0_6_10_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix42)
            · exact ok_root_0_6_10_b6
            · exact ok_root_0_6_10_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix47)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix47)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix46)
            · exact ok_root_0_6_10_b8
            · exact ok_root_0_6_10_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix47)
            · exact ok_root_0_6_10_b10
            · exact ok_root_0_6_10_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix48)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix47)
            · exact ok_root_0_6_10_b12
            · exact ok_root_0_6_10_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix48)
            · exact ok_root_0_6_10_b14
            · exact ok_root_0_6_10_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix378)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix119)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix86)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix54)
            · exact ok_root_0_6_10_b16
            · exact ok_root_0_6_10_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix89)
            · exact ok_root_0_6_10_b18
            · exact ok_root_0_6_10_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix209)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix136)
            · exact ok_root_0_6_10_b20
            · exact ok_root_0_6_10_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix236)
            · exact ok_root_0_6_10_b22
            · exact ok_root_0_6_10_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix380)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix379)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix378)
            · exact ok_root_0_6_10_b24
            · exact ok_root_0_6_10_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix379)
            · exact ok_root_0_6_10_b26
            · exact ok_root_0_6_10_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix381)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix380)
            · exact ok_root_0_6_10_b28
            · exact ok_root_0_6_10_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix381)
            · exact ok_root_0_6_10_b30
            · exact ok_root_0_6_10_b31

theorem ok_root_0_6_11 : run_root_0_6 T5_11 suffix382 = some suffix410 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_6 T5_11 ([0, 2540839428256168786, 13, 3351214681477241842, 13, 2413937876448414766, 2819261920119848294, 2891319032787192618, 0, 3517319424544299682, 3868600031700764986, 3026885140275215226, 13, 17, 3832570346143169670, 17, 4093779029563853666, 2693160890203585574, 3616398246668361414, 3296643016254171826, 17, 4084772396682398926, 1685208275379608774, 2072720153354968398, 2351336399146724494, 13, 2774657171610176966, 2963403736682601702] ++ tail) = some tail from by
      intro tail
      rfl) suffix410
  | decide +kernel

theorem ok_root_0_6 : run_root_0 T4_6 suffix15 = some suffix410 := by
  have h12 : allH [] run_root_0_6 suffix410 = some suffix410 := rfl
  have h11 := prepend (f := run_root_0_6) ok_root_0_6_11 h12
  have h10 := prepend (f := run_root_0_6) ok_root_0_6_10 h11
  have h9 := prepend (f := run_root_0_6) ok_root_0_6_9 h10
  have h8 := prepend (f := run_root_0_6) ok_root_0_6_8 h9
  have h7 := prepend (f := run_root_0_6) ok_root_0_6_7 h8
  have h6 := prepend (f := run_root_0_6) ok_root_0_6_6 h7
  have h5 := prepend (f := run_root_0_6) ok_root_0_6_5 h6
  have h4 := prepend (f := run_root_0_6) ok_root_0_6_4 h5
  have h3 := prepend (f := run_root_0_6) ok_root_0_6_3 h4
  have h2 := prepend (f := run_root_0_6) ok_root_0_6_2 h3
  have h1 := prepend (f := run_root_0_6) ok_root_0_6_1 h2
  have h0 := prepend (f := run_root_0_6) ok_root_0_6_0 h1
  exact h0

theorem ok_root_0_7 : run_root_0 T4_7 suffix410 = some suffix415 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_7 ([0, 3415911451861519798, 4211760568221659134, 0, 3877606856839896590] ++ tail) = some tail from by
      intro tail
      rfl) suffix415
  | decide +kernel

theorem ok_root_0_8 : run_root_0 T4_8 suffix415 = some suffix415 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix415
  | decide +kernel

theorem ok_root_0_9 : run_root_0 T4_9 suffix415 = some suffix415 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix415
  | decide +kernel

theorem ok_root_0_10 : run_root_0 T4_10 suffix415 = some suffix417 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_10 ([2921500058269571874, 3056353815091161562] ++ tail) = some tail from by
      intro tail
      rfl) suffix417
  | decide +kernel

theorem ok_root_0_11 : run_root_0 T4_11 suffix417 = some suffix419 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_11 ([2831543132190542370, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix419
  | decide +kernel

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix419 := by
  have h12 : allH [] run_root_0 suffix419 = some suffix419 := rfl
  have h11 := prepend (f := run_root_0) ok_root_0_11 h12
  have h10 := prepend (f := run_root_0) ok_root_0_10 h11
  have h9 := prepend (f := run_root_0) ok_root_0_9 h10
  have h8 := prepend (f := run_root_0) ok_root_0_8 h9
  have h7 := prepend (f := run_root_0) ok_root_0_7 h8
  have h6 := prepend (f := run_root_0) ok_root_0_6 h7
  have h5 := prepend (f := run_root_0) ok_root_0_5 h6
  have h4 := prepend (f := run_root_0) ok_root_0_4 h5
  have h3 := prepend (f := run_root_0) ok_root_0_3 h4
  have h2 := prepend (f := run_root_0) ok_root_0_2 h3
  have h1 := prepend (f := run_root_0) ok_root_0_1 h2
  have h0 := prepend (f := run_root_0) ok_root_0_0 h1
  exact h0

theorem ok_root_1 : run_root T3_1 suffix419 = some suffix460 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([1479436872390644134, 1, 0, 2442134069944189778, 0, 0, 3226155652080920474, 3298274337733446074, 2667287661437162162, 9, 0, 9, 4553674930254292802, 9, 3833832565994662058, 4373002720503392474, 9, 4607690402246871738, 3653253951683971418, 9, 2712674659528469202, 9, 0, 3314657242630015546, 0, 17, 4336973417545755234, 3796542539849468258, 4481089154551040866, 13, 3252055954142686430, 3188556968475536470, 0, 3815611107111324854, 0, 3931649699624299766, 3405494597095042334, 3074526517505149362, 9, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix460
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix460 = some suffix466 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([0, 3715476144858004034, 3145389148562180266, 3441646264539556146, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix466
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix466 = some suffix469 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([3949663694625655522, 3877605465231088018, 4120800076412099410] ++ tail) = some tail from by
      intro tail
      rfl) suffix469
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix469 = some suffix471 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([4133073012011008174, 4607952435372094658] ++ tail) = some tail from by
      intro tail
      rfl) suffix471
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix471 = some suffix476 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([4607760239485118122, 3672104961273939578, 21, 4608502637802473146, 4392733677381465250] ++ tail) = some tail from by
      intro tail
      rfl) suffix476
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix476 = some suffix483 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([3404727951880219026, 3661432143636482570, 3341675991258114602, 4609126508394087390, 4410721687929546666, 0, 3843391280107833570] ++ tail) = some tail from by
      intro tail
      rfl) suffix483
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix483 = some suffix489 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([17, 0, 9, 0, 0, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix489
  | decide +kernel

noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_6.v).add T2_8.v).add T3_8.v).add v.v) T1_6 T2_8 T3_8 v L5

theorem ok_root_8_0 : run_root_8 T4_0 suffix489 = some suffix489 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix489
  | decide +kernel

theorem ok_root_8_1 : run_root_8 T4_1 suffix489 = some suffix489 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix489
  | decide +kernel

theorem ok_root_8_2 : run_root_8 T4_2 suffix489 = some suffix531 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_2 ([0, 0, 2839162138474312086, 2928227318826348550, 2713325085082350690, 2721312475231285862, 0, 3608750008410222598, 3473048455733653510, 3798182508830806022, 3680539322201968646, 4274452518860193798, 9, 0, 9, 3459757799150120966, 9, 9, 3941748589913350150, 9, 3743814283091570694, 9, 9, 9, 4076407633534251334, 9, 3270632276110325562, 0, 3323664468871909806, 0, 3287636229419216942, 3017772386888806686, 17, 3652885015642320902, 17, 4085310216666415190, 3608122169905999958, 2810254909544317902, 17, 3661443681602237278, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix531
  | decide +kernel

noncomputable def run_root_8_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_6.v).add T2_8.v).add T3_8.v).add T4_3.v).add v.v) T1_6 T2_8 T3_8 T4_3 v

theorem ok_root_8_3_0 : run_root_8_3 T5_0 suffix531 = some suffix531 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix531
  | decide +kernel

theorem ok_root_8_3_1 : run_root_8_3 T5_1 suffix531 = some suffix531 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix531
  | decide +kernel

theorem ok_root_8_3_2 : run_root_8_3 T5_2 suffix531 = some suffix531 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix531
  | decide +kernel

theorem ok_root_8_3_3 : run_root_8_3 T5_3 suffix531 = some suffix531 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix531
  | decide +kernel

theorem ok_root_8_3_4 : run_root_8_3 T5_4 suffix531 = some suffix531 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix531
  | decide +kernel

theorem ok_root_8_3_5 : run_root_8_3 T5_5 suffix531 = some suffix531 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix531
  | decide +kernel

theorem ok_root_8_3_6 : run_root_8_3 T5_6 suffix531 = some suffix535 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_6 ([0, 2263527118815246922, 2182532548238105066, 1867473727591766594] ++ tail) = some tail from by
      intro tail
      rfl) suffix535
  | decide +kernel

theorem ok_root_8_3_7 : run_root_8_3 T5_7 suffix535 = some suffix729 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_7 ([0, 3108896702573049578, 0, 5, 5, 5, 5, 5, 1768043301953821338, 5, 1966078626155092562, 0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 1605966380257606378, 772607244603751146, 2605747845218048138, 0, 5, 5, 5, 5, 5, 3590211216804409582, 5, 3609443949892071998, 3869187127606507094, 2848915098234255218, 2735260206337357790, 2281620415874062970, 0, 5, 5, 5, 5, 2443600803885214266, 0, 9, 2586555793201427406, 5, 5, 9, 2280733385003365658, 5, 1299519630565439866, 9, 0, 9, 4103763290121449478, 5, 5, 9, 4014038970587901958, 9, 3500821581276377694, 9, 4257224180937158662, 4410979052786020710, 4068169126185529742, 9, 4194499468943650822, 9, 4095613330947772670, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 9, 4581360122109882430, 5, 5, 9, 0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 3019374731494160050, 5, 5, 9, 2875717223110932170, 9, 1696353593541524558, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 9, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 5, 5, 5, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 1282560621383898926, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 9, 2794204645025355554, 5, 5, 2227463068704635666, 0, 5, 5, 5, 5, 5, 2074726936373492426, 1245994051912596378, 683369090277965142, 9, 1079537263898860550, 485329938774228374, 5, 5, 5, 5, 5, 5, 5, 5, 5, 2226882466435824790, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix729
  | decide +kernel

theorem ok_root_8_3_8 : run_root_8_3 T5_8 suffix729 = some suffix943 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_8 ([0, 555080577657601010, 6652561775917754, 0, 2486161689909654390, 5, 3206569895323791902, 5, 0, 17, 17, 5, 17, 17, 5, 17, 4166145002104909830, 17, 3526791411691156230, 2774224176234100018, 5, 17, 5, 17, 0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 598985076088191554, 5, 0, 5, 5, 6088041981951214, 0, 2081356868457854066, 897740551007238458, 1577486036387231258, 393830145217002138, 0, 3850779155578531846, 17, 2945853937497928654, 2080670305998313010, 3698088077134729222, 2891319325123588670, 2730007039869711246, 1540238921709786690, 4058445909446864902, 3517319218111902070, 1355, 2540037416299615458, 3950764430424518662, 3544376730040299526, 1355, 1359, 17, 5, 17, 5, 5, 5, 4112075168736604622, 5, 5, 4175372205846163750, 3359692908561945526, 3216623561519134034, 2396203264535164802, 1810454856670344722, 0, 5, 5, 5, 5, 1343578943864699274, 5372310697335926, 5, 5, 1355, 793119778796468522, 5, 6096438097969046, 1355, 1355, 331402215958773582, 6668712097685222, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5477906956082114, 0, 3518384205597093894, 2612509993793180198, 2415208609605481294, 671273750586455682, 9, 9, 366080194562643802, 3825064163423555590, 3162353768334278918, 1439, 1459913944225985698, 9, 2802729902957699630, 9, 1159250290288838106, 3590001384839180790, 2720182195158054010, 5, 5, 9, 5, 1068231528166717746, 4229741307192406118, 3377707946463908526, 3081889732532106562, 2036285116321363922, 9, 3143996321203819102, 9, 1568408223348684850, 535937114701764746, 0, 772167517782145610, 6168623076047926, 7170337401233030, 21, 97278913411021602, 21, 21, 1355, 6359001230199038, 7688889812279158, 7064922595503710, 1061444868782897570, 7066030193781782, 7984069886598838, 21, 5, 5, 5, 5, 5, 5, 5, 21, 5, 645414976227376486, 5, 5, 1596765452225215154, 6484705771748966, 5, 7055833908354934, 6397304113364086, 17, 5, 5, 5, 2756676158299829970, 5, 671332699331362478, 2333971343160113202, 1423144896717298538, 1226942509012221030, 5657899162370014, 4546293769846766, 0, 5, 21, 52161984094797062, 6633940218649798, 7477629971676494, 7443196417867070, 21, 21, 5, 5, 5, 5, 6651419871862534, 6529116986858282, 1757202006138044414, 934085276202557438] ++ tail) = some tail from by
      intro tail
      rfl) suffix943
  | decide +kernel

theorem ok_root_8_3_9 : run_root_8_3 T5_9 suffix943 = some suffix944 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_9 ([360391805317474930] ++ tail) = some tail from by
      intro tail
      rfl) suffix944
  | decide +kernel

theorem ok_root_8_3_10 : run_root_8_3 T5_10 suffix944 = some suffix944 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix944
  | decide +kernel

theorem ok_root_8_3_11 : run_root_8_3 T5_11 suffix944 = some suffix944 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix944
  | decide +kernel

theorem ok_root_8_3 : run_root_8 T4_3 suffix531 = some suffix944 := by
  have h12 : allH [] run_root_8_3 suffix944 = some suffix944 := rfl
  have h11 := prepend (f := run_root_8_3) ok_root_8_3_11 h12
  have h10 := prepend (f := run_root_8_3) ok_root_8_3_10 h11
  have h9 := prepend (f := run_root_8_3) ok_root_8_3_9 h10
  have h8 := prepend (f := run_root_8_3) ok_root_8_3_8 h9
  have h7 := prepend (f := run_root_8_3) ok_root_8_3_7 h8
  have h6 := prepend (f := run_root_8_3) ok_root_8_3_6 h7
  have h5 := prepend (f := run_root_8_3) ok_root_8_3_5 h6
  have h4 := prepend (f := run_root_8_3) ok_root_8_3_4 h5
  have h3 := prepend (f := run_root_8_3) ok_root_8_3_3 h4
  have h2 := prepend (f := run_root_8_3) ok_root_8_3_2 h3
  have h1 := prepend (f := run_root_8_3) ok_root_8_3_1 h2
  have h0 := prepend (f := run_root_8_3) ok_root_8_3_0 h1
  exact h0

theorem ok_root_8_4 : run_root_8 T4_4 suffix944 = some suffix950 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_4 ([1516802984942499946, 0, 1079317628079569490, 890271902843533602, 0, 7557709821835154] ++ tail) = some tail from by
      intro tail
      rfl) suffix950
  | decide +kernel

theorem ok_root_8_5 : run_root_8 T4_5 suffix950 = some suffix950 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix950
  | decide +kernel

theorem ok_root_8_6 : run_root_8 T4_6 suffix950 = some suffix950 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix950
  | decide +kernel

theorem ok_root_8_7 : run_root_8 T4_7 suffix950 = some suffix950 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix950
  | decide +kernel

theorem ok_root_8_8 : run_root_8 T4_8 suffix950 = some suffix950 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix950
  | decide +kernel

theorem ok_root_8_9 : run_root_8 T4_9 suffix950 = some suffix950 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix950
  | decide +kernel


end MUB6Joint.Seed0Native.Slab06_08
