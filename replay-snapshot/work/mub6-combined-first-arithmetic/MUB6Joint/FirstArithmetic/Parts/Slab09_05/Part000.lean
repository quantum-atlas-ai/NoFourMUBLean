import MUB6Joint.FirstArithmetic.Parts.Slab09_05.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab09_05
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_9.v).add T2_5.v).add v.v) T1_9 T2_5 v L4 L5

noncomputable def run_root_0 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_9.v).add T2_5.v).add T3_0.v).add v.v) T1_9 T2_5 T3_0 v L5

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

theorem ok_root_0_2 : run_root_0 T4_2 suffix0 = some suffix2 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_2 ([2116697900358471158, 2170741645474909326] ++ tail) = some tail from by
      intro tail
      rfl) suffix2
  | decide +kernel

theorem ok_root_0_3 : run_root_0 T4_3 suffix2 = some suffix2 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2
  | decide +kernel

theorem ok_root_0_4 : run_root_0 T4_4 suffix2 = some suffix2 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2
  | decide +kernel

theorem ok_root_0_5 : run_root_0 T4_5 suffix2 = some suffix2 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2
  | decide +kernel

theorem ok_root_0_6 : run_root_0 T4_6 suffix2 = some suffix2 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2
  | decide +kernel

theorem ok_root_0_7 : run_root_0 T4_7 suffix2 = some suffix6 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_7 ([0, 0, 2533513491790963454, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix6
  | decide +kernel

noncomputable def run_root_0_8 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_9.v).add T2_5.v).add T3_0.v).add T4_8.v).add v.v) T1_9 T2_5 T3_0 T4_8 v

theorem ok_root_0_8_0 : run_root_0_8 T5_0 suffix6 = some suffix6 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_8 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6
  | decide +kernel

theorem ok_root_0_8_1 : run_root_0_8 T5_1 suffix6 = some suffix6 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_8 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6
  | decide +kernel

theorem ok_root_0_8_2 : run_root_0_8 T5_2 suffix6 = some suffix6 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_8 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6
  | decide +kernel

theorem ok_root_0_8_3 : run_root_0_8 T5_3 suffix6 = some suffix6 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_8 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6
  | decide +kernel

theorem ok_root_0_8_4 : run_root_0_8 T5_4 suffix6 = some suffix6 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_8 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6
  | decide +kernel

theorem ok_root_0_8_5 : run_root_0_8 T5_5 suffix6 = some suffix6 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_8 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6
  | decide +kernel

theorem ok_root_0_8_6 : run_root_0_8 T5_6 suffix6 = some suffix6 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_8 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6
  | decide +kernel

theorem ok_root_0_8_7 : run_root_0_8 T5_7 suffix6 = some suffix9 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_8 T5_7 ([0, 1210560999939899398, 124982426897686534] ++ tail) = some tail from by
      intro tail
      rfl) suffix9
  | decide +kernel

theorem ok_root_0_8_8_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.l.v).add T3_0.l.v).add T4_8.l.v).add T5_8.l.v) T1_9.l T2_5.l T3_0.l T4_8.l T5_8.l suffix10 = some suffix11 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.l.v).add T3_0.l.v).add T4_8.l.v).add T5_8.l.v) T1_9.l T2_5.l T3_0.l T4_8.l T5_8.l ([1615786904573583854] ++ tail) = some tail from by
      intro tail
      rfl) suffix11
  | decide +kernel

theorem ok_root_0_8_8_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.l.v).add T3_0.l.v).add T4_8.l.v).add T5_8.r.v) T1_9.l T2_5.l T3_0.l T4_8.l T5_8.r suffix11 = some suffix14 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.l.v).add T3_0.l.v).add T4_8.l.v).add T5_8.r.v) T1_9.l T2_5.l T3_0.l T4_8.l T5_8.r ([0, 1327494955770725150, 1543728941168313370] ++ tail) = some tail from by
      intro tail
      rfl) suffix14
  | decide +kernel

theorem ok_root_0_8_8_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.l.v).add T3_0.l.v).add T4_8.r.v).add T5_8.l.v) T1_9.l T2_5.l T3_0.l T4_8.r T5_8.l suffix14 = some suffix15 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.l.v).add T3_0.l.v).add T4_8.r.v).add T5_8.l.v) T1_9.l T2_5.l T3_0.l T4_8.r T5_8.l ([332912514361819934] ++ tail) = some tail from by
      intro tail
      rfl) suffix15
  | decide +kernel

theorem ok_root_0_8_8_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.l.v).add T3_0.l.v).add T4_8.r.v).add T5_8.r.v) T1_9.l T2_5.l T3_0.l T4_8.r T5_8.r suffix15 = some suffix20 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.l.v).add T3_0.l.v).add T4_8.r.v).add T5_8.r.v) T1_9.l T2_5.l T3_0.l T4_8.r T5_8.r ([0, 845909094732784650, 1053259000407946610, 17704486550934890, 252199143655864298] ++ tail) = some tail from by
      intro tail
      rfl) suffix20
  | decide +kernel

theorem ok_root_0_8_8_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.l.v).add T3_0.r.v).add T4_8.l.v).add T5_8.l.v) T1_9.l T2_5.l T3_0.r T4_8.l T5_8.l suffix20 = some suffix20 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.l.v).add T3_0.r.v).add T4_8.l.v).add T5_8.l.v) T1_9.l T2_5.l T3_0.r T4_8.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix20
  | decide +kernel

theorem ok_root_0_8_8_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.l.v).add T3_0.r.v).add T4_8.l.v).add T5_8.r.v) T1_9.l T2_5.l T3_0.r T4_8.l T5_8.r suffix20 = some suffix20 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.l.v).add T3_0.r.v).add T4_8.l.v).add T5_8.r.v) T1_9.l T2_5.l T3_0.r T4_8.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix20
  | decide +kernel

theorem ok_root_0_8_8_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.l.v).add T3_0.r.v).add T4_8.r.v).add T5_8.l.v) T1_9.l T2_5.l T3_0.r T4_8.r T5_8.l suffix20 = some suffix20 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.l.v).add T3_0.r.v).add T4_8.r.v).add T5_8.l.v) T1_9.l T2_5.l T3_0.r T4_8.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix20
  | decide +kernel

theorem ok_root_0_8_8_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.l.v).add T3_0.r.v).add T4_8.r.v).add T5_8.r.v) T1_9.l T2_5.l T3_0.r T4_8.r T5_8.r suffix20 = some suffix20 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.l.v).add T3_0.r.v).add T4_8.r.v).add T5_8.r.v) T1_9.l T2_5.l T3_0.r T4_8.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix20
  | decide +kernel

theorem ok_root_0_8_8_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.r.v).add T3_0.l.v).add T4_8.l.v).add T5_8.l.v) T1_9.l T2_5.r T3_0.l T4_8.l T5_8.l suffix20 = some suffix21 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.r.v).add T3_0.l.v).add T4_8.l.v).add T5_8.l.v) T1_9.l T2_5.r T3_0.l T4_8.l T5_8.l ([1336338877549085794] ++ tail) = some tail from by
      intro tail
      rfl) suffix21
  | decide +kernel

theorem ok_root_0_8_8_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.r.v).add T3_0.l.v).add T4_8.l.v).add T5_8.r.v) T1_9.l T2_5.r T3_0.l T4_8.l T5_8.r suffix21 = some suffix27 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.r.v).add T3_0.l.v).add T4_8.l.v).add T5_8.r.v) T1_9.l T2_5.r T3_0.l T4_8.l T5_8.r ([0, 1525323039210505142, 1183243136195470418, 1408449063461332346, 1052480116679837090, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix27
  | decide +kernel

theorem ok_root_0_8_8_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.r.v).add T3_0.l.v).add T4_8.r.v).add T5_8.l.v) T1_9.l T2_5.r T3_0.l T4_8.r T5_8.l suffix27 = some suffix28 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.r.v).add T3_0.l.v).add T4_8.r.v).add T5_8.l.v) T1_9.l T2_5.r T3_0.l T4_8.r T5_8.l ([8265737397028338] ++ tail) = some tail from by
      intro tail
      rfl) suffix28
  | decide +kernel

theorem ok_root_0_8_8_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.r.v).add T3_0.l.v).add T4_8.r.v).add T5_8.r.v) T1_9.l T2_5.r T3_0.l T4_8.r T5_8.r suffix28 = some suffix48 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.r.v).add T3_0.l.v).add T4_8.r.v).add T5_8.r.v) T1_9.l T2_5.r T3_0.l T4_8.r T5_8.r ([0, 278437339613152906, 404660780560500706, 8449896794679658, 665597666043241802, 863887475646572266, 8362692005029586, 8722782003943794, 657003299045532670, 882586788271334938, 8722807565149674, 396312986594855242, 485277441260693146, 692503965410576498, 8045749021001746, 8256215244450498, 449643759758689730, 13, 8344240407111578, 161799740670135098] ++ tail) = some tail from by
      intro tail
      rfl) suffix48
  | decide +kernel

theorem ok_root_0_8_8_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.r.v).add T3_0.r.v).add T4_8.l.v).add T5_8.l.v) T1_9.l T2_5.r T3_0.r T4_8.l T5_8.l suffix48 = some suffix48 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.r.v).add T3_0.r.v).add T4_8.l.v).add T5_8.l.v) T1_9.l T2_5.r T3_0.r T4_8.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix48
  | decide +kernel

theorem ok_root_0_8_8_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.r.v).add T3_0.r.v).add T4_8.l.v).add T5_8.r.v) T1_9.l T2_5.r T3_0.r T4_8.l T5_8.r suffix48 = some suffix48 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.r.v).add T3_0.r.v).add T4_8.l.v).add T5_8.r.v) T1_9.l T2_5.r T3_0.r T4_8.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix48
  | decide +kernel

theorem ok_root_0_8_8_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.r.v).add T3_0.r.v).add T4_8.r.v).add T5_8.l.v) T1_9.l T2_5.r T3_0.r T4_8.r T5_8.l suffix48 = some suffix49 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.r.v).add T3_0.r.v).add T4_8.r.v).add T5_8.l.v) T1_9.l T2_5.r T3_0.r T4_8.r T5_8.l ([8819096605688574] ++ tail) = some tail from by
      intro tail
      rfl) suffix49
  | decide +kernel

theorem ok_root_0_8_8_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.r.v).add T3_0.r.v).add T4_8.r.v).add T5_8.r.v) T1_9.l T2_5.r T3_0.r T4_8.r T5_8.r suffix49 = some suffix50 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.r.v).add T3_0.r.v).add T4_8.r.v).add T5_8.r.v) T1_9.l T2_5.r T3_0.r T4_8.r T5_8.r ([1273986538269214594] ++ tail) = some tail from by
      intro tail
      rfl) suffix50
  | decide +kernel

theorem ok_root_0_8_8_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.l.v).add T3_0.l.v).add T4_8.l.v).add T5_8.l.v) T1_9.r T2_5.l T3_0.l T4_8.l T5_8.l suffix50 = some suffix51 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.l.v).add T3_0.l.v).add T4_8.l.v).add T5_8.l.v) T1_9.r T2_5.l T3_0.l T4_8.l T5_8.l ([2264090193027260422] ++ tail) = some tail from by
      intro tail
      rfl) suffix51
  | decide +kernel

theorem ok_root_0_8_8_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.l.v).add T3_0.l.v).add T4_8.l.v).add T5_8.r.v) T1_9.r T2_5.l T3_0.l T4_8.l T5_8.r suffix51 = some suffix65 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.l.v).add T3_0.l.v).add T4_8.l.v).add T5_8.r.v) T1_9.r T2_5.l T3_0.l T4_8.l T5_8.r ([0, 1895019487448547382, 2228347209186447630, 2002661186182136046, 2245828894313111990, 1759678118694789494, 2092952986565247590, 1976066087059193862, 2417699664252436486, 1, 2272772177526013958, 2741111174128840806, 1, 3002486691007676422] ++ tail) = some tail from by
      intro tail
      rfl) suffix65
  | decide +kernel

theorem ok_root_0_8_8_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.l.v).add T3_0.l.v).add T4_8.r.v).add T5_8.l.v) T1_9.r T2_5.l T3_0.l T4_8.r T5_8.l suffix65 = some suffix75 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.l.v).add T3_0.l.v).add T4_8.r.v).add T5_8.l.v) T1_9.r T2_5.l T3_0.l T4_8.r T5_8.l ([0, 1246783079940288542, 1, 1106933713512653150, 395708406562738774, 1, 549112096795172870, 1696575737417662470, 1043972168658735110, 1579715406058905606] ++ tail) = some tail from by
      intro tail
      rfl) suffix75
  | decide +kernel

theorem ok_root_0_8_8_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.l.v).add T3_0.l.v).add T4_8.r.v).add T5_8.r.v) T1_9.r T2_5.l T3_0.l T4_8.r T5_8.r suffix75 = some suffix221 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.l.v).add T3_0.l.v).add T4_8.r.v).add T5_8.r.v) T1_9.r T2_5.l T3_0.l T4_8.r T5_8.r ([0, 1499090117699588326, 1967525853784969918, 873530080700142238, 5, 0, 17, 17, 17, 17, 899653472206996062, 971754952220615390, 701556815872492286, 737655921505887142, 17, 17, 17, 17, 1255328252383551734, 1390462629483479390, 1070738048424173990, 5, 17, 17, 17, 17, 1192207368597201278, 1309309720641921518, 1007612749411484198, 1106727151355220678, 1, 1300561696894091422, 971808003656843510, 1062003089966735686, 0, 17, 17, 17, 1070886791731667870, 5, 800802978822714530, 5, 17, 1201982920321319798, 17, 17, 5, 5, 5, 17, 17, 17, 1507468061296235174, 5, 5, 5, 1507832643890634998, 1922321787095392718, 1228856075425362398, 1670648385834587022, 522090645335389030, 0, 17, 5, 5, 5, 5, 17, 17, 17, 17, 5, 17, 17, 17, 5, 5, 5, 5, 711408800833393494, 5, 684132467644307234, 5, 1562192592997187590, 0, 1661165664722796550, 2138951136766312454, 17, 17, 855682128909934934, 0, 17, 17, 17, 17, 2174252181606649862, 5, 1796275787662365118, 5, 2002890906768470022, 0, 5, 5, 2291041877170970630, 5, 2101530319722787166, 5, 5, 5, 2209906517750341638, 3146611208196001798, 2093072996431785990, 5, 5, 5, 5, 2884804819075424262, 21, 3127982384121999366, 5, 1453923060263424318, 0, 5, 5, 5, 2011907489737479062, 5, 1975614946490193778, 5, 5, 5, 5, 5, 5, 2336139325350699014, 0, 2354135582061314054, 3227886325195407366, 2318357791394848774, 3962576025645092870, 17, 21, 3146268674845253638, 21, 2675137264989036686, 3629900351509033550] ++ tail) = some tail from by
      intro tail
      rfl) suffix221
  | decide +kernel

theorem ok_root_0_8_8_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.l.v).add T3_0.r.v).add T4_8.l.v).add T5_8.l.v) T1_9.r T2_5.l T3_0.r T4_8.l T5_8.l suffix221 = some suffix221 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.l.v).add T3_0.r.v).add T4_8.l.v).add T5_8.l.v) T1_9.r T2_5.l T3_0.r T4_8.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix221
  | decide +kernel

theorem ok_root_0_8_8_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.l.v).add T3_0.r.v).add T4_8.l.v).add T5_8.r.v) T1_9.r T2_5.l T3_0.r T4_8.l T5_8.r suffix221 = some suffix221 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.l.v).add T3_0.r.v).add T4_8.l.v).add T5_8.r.v) T1_9.r T2_5.l T3_0.r T4_8.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix221
  | decide +kernel

theorem ok_root_0_8_8_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.l.v).add T3_0.r.v).add T4_8.r.v).add T5_8.l.v) T1_9.r T2_5.l T3_0.r T4_8.r T5_8.l suffix221 = some suffix222 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.l.v).add T3_0.r.v).add T4_8.r.v).add T5_8.l.v) T1_9.r T2_5.l T3_0.r T4_8.r T5_8.l ([2156149357183852550] ++ tail) = some tail from by
      intro tail
      rfl) suffix222
  | decide +kernel

theorem ok_root_0_8_8_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.l.v).add T3_0.r.v).add T4_8.r.v).add T5_8.r.v) T1_9.r T2_5.l T3_0.r T4_8.r T5_8.r suffix222 = some suffix225 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.l.v).add T3_0.r.v).add T4_8.r.v).add T5_8.r.v) T1_9.r T2_5.l T3_0.r T4_8.r T5_8.r ([0, 2534592574226997254, 3791175706724393862] ++ tail) = some tail from by
      intro tail
      rfl) suffix225
  | decide +kernel

theorem ok_root_0_8_8_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.r.v).add T3_0.l.v).add T4_8.l.v).add T5_8.l.v) T1_9.r T2_5.r T3_0.l T4_8.l T5_8.l suffix225 = some suffix237 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.r.v).add T3_0.l.v).add T4_8.l.v).add T5_8.l.v) T1_9.r T2_5.r T3_0.l T4_8.l T5_8.l ([0, 1732313215605244286, 1201161533596156190, 1408221374360240638, 1, 9, 1272840457547563886, 1381216733127533030, 1894241033216802886, 9, 1803720207997297142, 1957158945380753414] ++ tail) = some tail from by
      intro tail
      rfl) suffix237
  | decide +kernel

theorem ok_root_0_8_8_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.r.v).add T3_0.l.v).add T4_8.l.v).add T5_8.r.v) T1_9.r T2_5.r T3_0.l T4_8.l T5_8.r suffix237 = some suffix402 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.r.v).add T3_0.l.v).add T4_8.l.v).add T5_8.r.v) T1_9.r T2_5.r T3_0.l T4_8.l T5_8.r ([0, 1903361825766654542, 2164499883222573878, 0, 9, 9, 998640064514482782, 1070715113299436238, 1246473816526414222, 1007809750972236190, 1079911119316828662, 9, 9, 9, 9, 9, 13, 926700856955437630, 998802190940316326, 9, 9, 1264159134641242502, 1390233432849236454, 1, 1, 1408476220540010702, 9, 9, 9, 9, 1, 1498398378858586406, 1210229918955266374, 1336330493773275542, 0, 9, 13, 1183322498601149302, 1354463390429832290, 1192571178097541758, 13, 13, 1097683565138363426, 1264298798387684666, 13, 1714404301492453838, 1993539259761058438, 1588347689959391870, 1903511471016633206, 1759686201824116918, 1615667916800172334, 1993983011487310294, 9, 9, 1507168358479020878, 1849292070160114818, 13, 1543495733034942990, 1939785489194246910, 1795785316047511806, 2282265605851546134, 9, 13, 1524927386823222370, 0, 13, 9, 13, 13, 13, 9, 13, 9, 9, 13, 1480313134863598358, 13, 13, 9, 9, 13, 1669376246613828334, 13, 2326331089840013534, 2641433255296549310, 2182321686808387878, 0, 2155387955485278374, 21, 2101336230151414094, 2713517821728346670, 2245661905783988230, 2200687671206838278, 2939101710303035398, 9, 9, 2056106522262889022, 2749194465789019006, 2209536077065363478, 2155510662701277310, 3055878130274140398, 2740267324699516934, 21, 2776577123754500102, 9, 2748957692832104694, 4139431021081596390, 2848379442309332998, 21, 2407756445259948038, 3155291775130632198, 2280872631993369222, 2631924352322331550, 0, 9, 9, 9, 9, 9, 9, 9, 1696125994422927678, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 2218024959649931270, 9, 9, 9, 9, 9, 0, 9, 9, 9, 9, 9, 2128251269777965486, 3235511271959233222, 9, 9, 9, 9, 3298007125874025986, 9, 9, 4201865311027487938, 3001061733216518150, 4607645711811822254, 9, 17, 3153598802446311798, 4517115995494245938, 2353290556607963302, 3352683958388752838] ++ tail) = some tail from by
      intro tail
      rfl) suffix402
  | decide +kernel

theorem ok_root_0_8_8_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.r.v).add T3_0.l.v).add T4_8.r.v).add T5_8.l.v) T1_9.r T2_5.r T3_0.l T4_8.r T5_8.l suffix402 = some suffix429 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.r.v).add T3_0.l.v).add T4_8.r.v).add T5_8.l.v) T1_9.r T2_5.r T3_0.l T4_8.r T5_8.l ([0, 710458539320680934, 935563573509710518, 21, 206284251272045510, 989945117972316270, 62652607794888958, 494052445993698126, 746130656485696562, 7804526779786586, 782484505220096598, 8107631044715422, 1246030971012833286, 1498109301788983502, 620259673439199438, 845360498560098718, 1795469755681873926, 1, 1228289336707825670, 1087982582636700062, 1371506885812593302, 430659673597477518, 673651683206185878, 1281874628979335174, 1506940029352935430, 511988186363617286, 619977717368406022] ++ tail) = some tail from by
      intro tail
      rfl) suffix429
  | decide +kernel

theorem ok_root_0_8_8_b27_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_9.r.l T2_5.r.l T3_0.l.l T4_8.r.l T5_8.r.l suffix430 = some suffix463 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_9.r.l T2_5.r.l T3_0.l.l T4_8.r.l T5_8.r.l ([0, 827542998531801830, 881621258173137782, 620430338259616646, 647513414185542706, 818720259532784142, 872842422329893502, 584612381185540766, 593742545353868078, 737431311896716158, 791491953582236690, 530305448895079450, 548363707610449114, 728604166261260982, 773710290760958774, 494487483231068990, 494601609102001126, 1115575685928739350, 1228156820390273686, 926468662432703166, 1016549442482946926, 1115773348913955086, 1219399974779617622, 899671107342868894, 971825346734727686, 1034440412222825150, 1142491524418224974, 836317384789115750, 2367, 1034642456074691006, 1142755037842113062, 809524201975980630, 2367] ++ tail) = some tail from by
      intro tail
      rfl) suffix463
  | decide +kernel

theorem ok_root_0_8_8_b27_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_9.r.l T2_5.r.l T3_0.l.l T4_8.r.l T5_8.r.r suffix463 = some suffix496 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_9.r.l T2_5.r.l T3_0.l.l T4_8.r.l T5_8.r.r ([0, 980735453958587450, 1133901555466069386, 701635628522030410, 809818544673478450, 954030060277089070, 1107319070863811666, 611958944765060122, 675343028442064370, 881581314977268986, 1025709345005143674, 584445083618838034, 665579902057912394, 854871471709660158, 999135570596595050, 494777144415298818, 504100251399374666, 2367, 3835792410063935390, 2367, 1615378581771261794, 2367, 2371, 2367, 2371, 2367, 2371, 2367, 2371, 2367, 2371, 2367, 2367] ++ tail) = some tail from by
      intro tail
      rfl) suffix496
  | decide +kernel

theorem ok_root_0_8_8_b27_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_9.r.l T2_5.r.l T3_0.l.l T4_8.r.r T5_8.r.l suffix496 = some suffix529 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_9.r.l T2_5.r.l T3_0.l.l T4_8.r.r T5_8.r.l ([0, 368299273899770938, 341374381618930986, 21, 8187388678190714, 296487704178844486, 215616270313677830, 8327851297743922, 8450884746175882, 269158397777413322, 233199875013141970, 21, 8028878531495714, 197346802286691302, 107441720758224074, 21, 8292366017906266, 683327256681104270, 719400102884258954, 359138675592664186, 269168044272825866, 620544876447507014, 2367, 242365884978717470, 17502666037711946, 593167165764633650, 602174390788855122, 268969779993257258, 151911511492155114, 521368773003412238, 2367, 143172172168733678, 2367] ++ tail) = some tail from by
      intro tail
      rfl) suffix529
  | decide +kernel

theorem ok_root_0_8_8_b27_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_9.r.l T2_5.r.l T3_0.l.l T4_8.r.r T5_8.r.r suffix529 = some suffix562 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_9.r.l T2_5.r.l T3_0.l.l T4_8.r.r T5_8.r.r ([0, 296479045523732154, 5, 8292915822827730, 5, 80859833155364218, 306241668977023186, 8661801681061858, 54040492803300438, 161256475565324186, 44356098651716426, 8081568980187530, 62159802448485862, 8617246219232914, 8968372378225274, 8432854070798530, 8705034121280918, 800509022636611218, 5, 872355698673981746, 5, 2367, 2371, 2375, 2148104976512064386, 2367, 1497871660215180242, 520986838144391802, 1524744015721799150, 2367, 2367, 2367, 2371] ++ tail) = some tail from by
      intro tail
      rfl) suffix562
  | decide +kernel

theorem ok_root_0_8_8_b27_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_9.r.l T2_5.r.l T3_0.l.r T4_8.r.l T5_8.r.l suffix562 = some suffix587 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_9.r.l T2_5.r.l T3_0.l.r T4_8.r.l T5_8.r.l ([0, 17, 17, 17, 17, 737813375008121294, 782980960489914918, 476710252816032326, 449890604414132918, 17, 17, 1, 1273715454013284358, 890918685548527686, 954188733549158462, 17, 17, 1052872049625931934, 1161072463474679990, 800776161048289550, 845996548857995574, 1, 1345869207873282054, 900048531772473350, 1026395126494961670] ++ tail) = some tail from by
      intro tail
      rfl) suffix587
  | decide +kernel

theorem ok_root_0_8_8_b27_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_9.r.l T2_5.r.l T3_0.l.r T4_8.r.l T5_8.r.r suffix587 = some suffix611 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_9.r.l T2_5.r.l T3_0.l.r T4_8.r.l T5_8.r.r ([0, 954398924953919958, 13, 17, 17, 13, 405232157240705942, 972535634837554802, 17, 13, 1499114856654315526, 2049019091702128678, 2367, 2371, 17, 2382171113203446590, 1381950515405390054, 2084379385089639278, 2367, 2367, 1661384248377110534, 13, 1355579123538604150, 2372600963794081162] ++ tail) = some tail from by
      intro tail
      rfl) suffix611
  | decide +kernel

theorem ok_root_0_8_8_b27_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_9.r.l T2_5.r.l T3_0.l.r T4_8.r.r T5_8.r.l suffix611 = some suffix640 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_9.r.l T2_5.r.l T3_0.l.r T4_8.r.r T5_8.r.l ([0, 17, 17, 17, 17, 143575942044959446, 8766633822806918, 8424135707370514, 8590986336855394, 17, 17, 17, 17, 566809226347716806, 495138437064376526, 116660584591417694, 8987480797323878, 17, 17, 17, 17, 476649092481581470, 2367, 17458041328673366, 2367, 476974135565139974, 513406998594535470, 8828618707337374, 261205706687611502] ++ tail) = some tail from by
      intro tail
      rfl) suffix640
  | decide +kernel

theorem ok_root_0_8_8_b27_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_9.r.l T2_5.r.l T3_0.l.r T4_8.r.r T5_8.r.r suffix640 = some suffix669 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_9.r.l T2_5.r.l T3_0.l.r T4_8.r.r T5_8.r.r ([0, 17, 17, 17, 17, 108082765725132146, 630499634479114506, 8880775892125650, 414327195140451398, 17, 17, 17, 17, 2367, 2371, 2375, 2371, 17, 17, 17, 17, 2367, 2367, 2367, 2371, 1184442689151669038, 2345764083060594770, 981781057226384986, 2291879344692419726] ++ tail) = some tail from by
      intro tail
      rfl) suffix669
  | decide +kernel

theorem ok_root_0_8_8_b27_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_9.r.l T2_5.r.r T3_0.l.l T4_8.r.l T5_8.r.l suffix669 = some suffix702 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_9.r.l T2_5.r.r T3_0.l.l T4_8.r.l T5_8.r.l ([0, 9, 692342247007126730, 431177766912246970, 440202395144168850, 638488055809860446, 674569354509067254, 395364173524935662, 377437461067760818, 9, 9, 9, 323029485376644698, 9, 575419604984300746, 278208873123292330, 260264508350571922, 9, 1052305019452892186, 737150103207822362, 2367, 944491152661283454, 1043570095355331334, 710365699307848478, 2367, 9, 9, 9, 691920335189566978, 9, 944367552092587014, 602182405198930934, 2367] ++ tail) = some tail from by
      intro tail
      rfl) suffix702
  | decide +kernel

theorem ok_root_0_8_8_b27_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_9.r.l T2_5.r.r T3_0.l.l T4_8.r.l T5_8.r.r suffix702 = some suffix734 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_9.r.l T2_5.r.r T3_0.l.l T4_8.r.l T5_8.r.r ([0, 773406765421807058, 908496711085180826, 458242924234516218, 503300438294071722, 746714467095626986, 13, 350573716236551698, 305826968830322946, 9, 9, 323029150369089530, 322984529953647426, 13, 197345457962329922, 593529578906126962, 2379, 2379, 2367, 2379, 2367, 2379, 2367, 2367, 9, 1533423755552319994, 2379, 1087365262690893542, 2330151020306950510, 1822101881458436306, 2367, 2379] ++ tail) = some tail from by
      intro tail
      rfl) suffix734
  | decide +kernel

theorem ok_root_0_8_8_b27_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_9.r.l T2_5.r.r T3_0.l.l T4_8.r.r T5_8.r.l suffix734 = some suffix764 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_9.r.l T2_5.r.r T3_0.l.l T4_8.r.r T5_8.r.l ([0, 21, 116026956655699594, 21, 89198701139788954, 8265582929257898, 21, 8125076958021418, 21, 7839255893600090, 21, 21, 8098302425736882, 21, 484983897425528042, 475932683345667650, 21, 7628991490668522, 413198664444101598, 2367, 25972856942281930, 2367, 367793421241746874, 340674980554721098, 21, 7408865692874994, 286992167142761658, 2367, 21, 2383] ++ tail) = some tail from by
      intro tail
      rfl) suffix764
  | decide +kernel

theorem ok_root_0_8_8_b27_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_9.r.l T2_5.r.r T3_0.l.l T4_8.r.r T5_8.r.r suffix764 = some suffix797 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_9.r.l T2_5.r.r T3_0.l.l T4_8.r.r T5_8.r.r ([0, 8010711004391578, 8027882106977454, 7883442030074450, 7856795632967438, 8388307131762634, 8607345799629862, 8221515809638834, 8370417355296486, 7812584020699546, 7715294177910278, 7689721716370202, 1, 8159380937566466, 44275141993000398, 8010194719943338, 98072673163972606, 2367, 1254369099312537262, 52453975642872942, 1398343918365630462, 2367, 2367, 2367, 2375, 250356525603502842, 1335002497186152446, 7074587993382374, 1524154110260854782, 2367, 2379, 2383, 2383] ++ tail) = some tail from by
      intro tail
      rfl) suffix797
  | decide +kernel

theorem ok_root_0_8_8_b27_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_9.r.l T2_5.r.r T3_0.l.r T4_8.r.l T5_8.r.l suffix797 = some suffix825 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_9.r.l T2_5.r.r T3_0.l.r T4_8.r.l T5_8.r.l ([0, 647697247376859782, 683848790266290942, 368579726675297030, 332735213818217374, 377841613196149230, 315116012430115390, 548573903311004494, 13, 260440387261686734, 206572602492740762, 13, 962729525125677422, 1070903473386004910, 701617632610353646, 728797130552377934, 1017027429395054638, 1134322715666198534, 719930677376270462, 738296193757581374, 863570988097806918, 971718457884820158, 584435892390060758, 593565700076413830, 5, 13, 5, 594075040248861086] ++ tail) = some tail from by
      intro tail
      rfl) suffix825
  | decide +kernel

theorem ok_root_0_8_8_b27_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_9.r.l T2_5.r.r T3_0.l.r T4_8.r.l T5_8.r.r suffix825 = some suffix842 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_9.r.l T2_5.r.r T3_0.l.r T4_8.r.l T5_8.r.r ([0, 13, 252039014619129034, 13, 13, 13, 1282747748804485678, 13, 2367, 2367, 13, 1472118533859382086, 13, 13, 2367, 2119524173489277466, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix842
  | decide +kernel

theorem ok_root_0_8_8_b27_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_9.r.l T2_5.r.r T3_0.l.r T4_8.r.r T5_8.r.l suffix842 = some suffix875 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_9.r.l T2_5.r.r T3_0.l.r T4_8.r.r T5_8.r.l ([0, 26429403376599966, 8581735355040946, 21, 8414892593981018, 8713642508460662, 8976936670774134, 8546774036325374, 8766190686881114, 8282925940655258, 8405645873571290, 21, 8256399627085650, 5, 8774437427000530, 21, 8590088354047610, 359458556168266382, 2367, 8265926451454870, 2367, 323798731200332006, 252197765041492270, 8608510114415126, 8950943025476510, 224253612755551110, 35339343097234594, 8072231899038922, 2383, 179595337381274118, 8923722143978150, 8406010879009670, 8642796176225642] ++ tail) = some tail from by
      intro tail
      rfl) suffix875
  | decide +kernel

theorem ok_root_0_8_8_b27_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_9.r.l T2_5.r.r T3_0.l.r T4_8.r.r T5_8.r.r suffix875 = some suffix907 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_9.r.l T2_5.r.r T3_0.l.r T4_8.r.r T5_8.r.r ([0, 8853705267308234, 819140567864216154, 8643027881240826, 378034094273449430, 531279628060456450, 13, 198154104285075466, 1264882580548885338, 8607156813891642, 1016850350489709394, 8405292751047202, 674708719592533582, 13, 332892545404393802, 1390613934166473730, 2367, 2367, 2367, 2375, 1166102457092551986, 2372235924960737762, 711564349306075202, 2327283490392260006, 2367, 2383, 2383, 2383, 1327669093481240410, 2407851305549028122, 981050251135236626, 2371813711476686414] ++ tail) = some tail from by
      intro tail
      rfl) suffix907
  | decide +kernel

theorem ok_root_0_8_8_b27_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_9.r.r T2_5.r.l T3_0.l.l T4_8.r.l T5_8.r.l suffix907 = some suffix940 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_9.r.r T2_5.r.l T3_0.l.l T4_8.r.l T5_8.r.l ([0, 1453082041478750510, 1651143693829390742, 1290970261827559902, 1480033605505618558, 1471298509584760838, 1687453639391215622, 1273201913404915830, 1480376326716465310, 1371911583400763878, 1578945207684424294, 1200783799811891870, 2367, 1381138418693439662, 1597240720393814238, 1192022616284250438, 2367, 1840057658545414198, 2164105871512141934, 1713939534490714350, 2082988718272655710, 1, 2245390171633221638, 1777191955753091078, 2173341794686951430, 1767850410667131134, 2109842619039474014, 1641723481929499070, 2001677462576861798, 1822104446023073798, 2191179730288099334, 1650985527364124702, 2367] ++ tail) = some tail from by
      intro tail
      rfl) suffix940
  | decide +kernel

theorem ok_root_0_8_8_b27_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_9.r.r T2_5.r.l T3_0.l.l T4_8.r.l T5_8.r.r suffix940 = some suffix973 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_9.r.r T2_5.r.l T3_0.l.l T4_8.r.l T5_8.r.r ([0, 2371, 2839504829003338734, 1885155528116671422, 5, 2371, 3308485218742849614, 2367, 2371, 2379, 2379, 2367, 2371, 2367, 2371, 2367, 2367, 2839197528405594326, 5, 2821069192524993446, 5, 2920622364009275398, 21, 3199705640960724998, 4608443917300438514, 2829794311691555350, 4328266219686729154, 2874593418758067338, 3824241395456022962, 3037346346858717190, 4608060209948238790, 2367, 2371] ++ tail) = some tail from by
      intro tail
      rfl) suffix973
  | decide +kernel

theorem ok_root_0_8_8_b27_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_9.r.r T2_5.r.l T3_0.l.l T4_8.r.r T5_8.r.l suffix973 = some suffix1005 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_9.r.r T2_5.r.l T3_0.l.l T4_8.r.r T5_8.r.l ([0, 1079327725317960382, 1236874818021077950, 791132838480679878, 1061190778195285474, 1034581759596232998, 2367, 692396475263508990, 2375, 989132441439486846, 1133089523178738866, 691912750276555922, 754778843658589866, 944377653854945798, 2367, 593158756218643190, 2367, 1551792677841514958, 1956809279172252398, 13, 1561081128693178374, 2020246521651924998, 1272886409401462958, 1876035082871902942, 1470560604162757294, 1848423683606098910, 13, 1776304662350141090, 1452827452997165270, 2367, 1173595888028692942, 2387] ++ tail) = some tail from by
      intro tail
      rfl) suffix1005
  | decide +kernel

theorem ok_root_0_8_8_b27_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_9.r.r T2_5.r.l T3_0.l.l T4_8.r.r T5_8.r.r suffix1005 = some suffix1038 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_9.r.r T2_5.r.l T3_0.l.l T4_8.r.r T5_8.r.r ([0, 1876016571403474650, 5, 5, 5, 2367, 2371, 2375, 2371, 2367, 2658815819324070918, 1713526404567538314, 5, 2367, 2367, 2367, 2371, 5, 5, 5, 5, 3109493313774818402, 5, 2911255781682714722, 5, 2721567804745586698, 5, 2604518220056500858, 5, 2367, 2371, 2375, 4157560817065140158] ++ tail) = some tail from by
      intro tail
      rfl) suffix1038
  | decide +kernel

theorem ok_root_0_8_8_b27_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_9.r.r T2_5.r.l T3_0.l.r T4_8.r.l T5_8.r.l suffix1038 = some suffix1063 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_9.r.r T2_5.r.l T3_0.l.r T4_8.r.l T5_8.r.l ([0, 1, 1858686829648289798, 1, 1669694189746462726, 1, 1, 1498390055035838470, 1741575415407091718, 1246302997003214854, 2367, 1, 1, 1777845906954682374, 1, 1, 2299626803479560198, 1, 1, 2308484031251185670, 1804265883189682182, 2367, 1, 1, 2389750996774969350] ++ tail) = some tail from by
      intro tail
      rfl) suffix1063
  | decide +kernel

theorem ok_root_0_8_8_b27_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_9.r.r T2_5.r.l T3_0.l.r T4_8.r.l T5_8.r.r suffix1063 = some suffix1094 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_9.r.r T2_5.r.l T3_0.l.r T4_8.r.l T5_8.r.r ([0, 2300048122751123462, 3416931359525117958, 2367, 2371, 2480297273958539270, 2489546459950260230, 4467056341742374918, 2367, 3853550768450535518, 2367, 2367, 2480279248069201926, 3592473930490180038, 2498561892724879366, 4015856274770531402, 2974928909207920646, 21, 2395, 4609032254085637226, 1, 3272412611192799238, 21, 3082786327077650438, 4608740995921003150, 2367, 2371, 3155124948933918726, 21, 3461361107412590598, 4609092666388309322] ++ tail) = some tail from by
      intro tail
      rfl) suffix1094
  | decide +kernel

theorem ok_root_0_8_8_b27_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_9.r.r T2_5.r.l T3_0.l.r T4_8.r.r T5_8.r.l suffix1094 = some suffix1127 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_9.r.r T2_5.r.l T3_0.l.r T4_8.r.r T5_8.r.l ([0, 1133867324376162310, 2367, 665739588850515974, 2375, 1, 1687994280303788038, 1053048692378132486, 2184244136761082494, 917685583162048558, 2367, 485489835983503574, 2367, 1210480761772621830, 2367, 791883679925673990, 2391, 1741356612315774982, 2387, 1480253782214819846, 2651687791591670186, 1, 2389927399365246982, 1, 2926991492672847878, 1597162147926614022, 2367, 1254985754276888582, 2387, 1, 2391, 1570369136434061318, 2387] ++ tail) = some tail from by
      intro tail
      rfl) suffix1127
  | decide +kernel

theorem ok_root_0_8_8_b27_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_9.r.r T2_5.r.l T3_0.l.r T4_8.r.r T5_8.r.r suffix1127 = some suffix1160 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_9.r.r T2_5.r.l T3_0.l.r T4_8.r.r T5_8.r.r ([0, 2367, 2371, 2375, 2371, 2391, 4115266439867983498, 2375, 3341668343014958630, 2367, 2367, 2367, 2371, 2367, 2371, 2375, 2375, 2395, 2371, 3782566213402497726, 4173929637967042154, 4444703351717109766, 4610935821855490922, 4150721339061134118, 4611609340603380730, 2367, 2371, 2375, 2375, 2391, 2395, 2387, 2391] ++ tail) = some tail from by
      intro tail
      rfl) suffix1160
  | decide +kernel

theorem ok_root_0_8_8_b27_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_9.r.r T2_5.r.r T3_0.l.l T4_8.r.l T5_8.r.l suffix1160 = some suffix1193 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_9.r.r T2_5.r.r T3_0.l.l T4_8.r.l T5_8.r.l ([0, 9, 1497695541819605846, 1115083336647615342, 2367, 1308957541914345862, 2367, 1106330932033135142, 2367, 9, 9, 9, 2399, 9, 2392366585679390114, 1007102052030907166, 2367, 9, 2064542593946370662, 1560473850424402590, 1938319045624296342, 1740890007597416566, 2136890081097433222, 1578743069343973654, 2367, 9, 9, 9, 1883906250980353258, 9, 2109534008460272078, 1497458219107058214, 2399] ++ tail) = some tail from by
      intro tail
      rfl) suffix1193
  | decide +kernel

theorem ok_root_0_8_8_b27_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_9.r.r T2_5.r.r T3_0.l.l T4_8.r.l T5_8.r.r suffix1193 = some suffix1226 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_9.r.r T2_5.r.r T3_0.l.l T4_8.r.l T5_8.r.r ([0, 2379, 2379, 2367, 2379, 2367, 2379, 2367, 2367, 9, 3251604802019236886, 2379, 3098553581117579262, 2379, 3689217760529254946, 2367, 2379, 2883313933526987686, 4111793824417454218, 2999862986341881410, 4012715065643162610, 2399, 4607496804326188754, 2367, 2379, 2972673202021705122, 3796541411945761394, 2963376302440708330, 3733491385958952166, 3450177040242926278, 4391015806367132066, 2379, 2379] ++ tail) = some tail from by
      intro tail
      rfl) suffix1226
  | decide +kernel

theorem ok_root_0_8_8_b27_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_9.r.r T2_5.r.r T3_0.l.l T4_8.r.r T5_8.r.l suffix1226 = some suffix1259 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_9.r.r T2_5.r.r T3_0.l.l T4_8.r.r T5_8.r.l ([0, 889912383300093010, 2367, 583667874926597490, 565372383691749362, 836150362101072630, 2367, 466899447999472638, 2367, 781667525129979194, 880394976290092834, 457399813564065386, 402925927304468850, 718898278906430462, 2367, 340622556184192282, 2383, 1380286176921928606, 1757999666949403962, 1132518176564352218, 1613770490030069722, 1362544191008612838, 2367, 1060768205264519934, 2387, 1289985357107070114, 1667487697952421586, 1024185348874122746, 1397021615589431714, 1263227341486269206, 2399, 943410556068750410, 2387] ++ tail) = some tail from by
      intro tail
      rfl) suffix1259
  | decide +kernel

theorem ok_root_0_8_8_b27_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_9.r.r T2_5.r.r T3_0.l.l T4_8.r.r T5_8.r.r suffix1259 = some suffix1292 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_9.r.r T2_5.r.r T3_0.l.l T4_8.r.r T5_8.r.r ([0, 2367, 2766308362273431246, 1542028936014208102, 2622347251233734654, 2367, 2367, 2367, 2375, 1271161709263854806, 2774963322410885118, 1316285936023117630, 2604152154776928254, 2367, 2379, 2383, 2383, 2774982105426303442, 3850682536065769150, 2631025289286655030, 3526757622575357950, 2367, 2403, 2387, 3914181152399417342, 2837275924465138750, 3670441308474531638, 2684294488666414806, 3405063258976747518, 2399, 2379, 2383, 3706918378835070974] ++ tail) = some tail from by
      intro tail
      rfl) suffix1292
  | decide +kernel

theorem ok_root_0_8_8_b27_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_9.r.r T2_5.r.r T3_0.l.r T4_8.r.l T5_8.r.l suffix1292 = some suffix1325 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_9.r.r T2_5.r.r T3_0.l.r T4_8.r.l T5_8.r.l ([0, 1345241090623905838, 1588408730035683342, 1115619254077718694, 2367, 1, 1849749122923282438, 1300420435143958534, 1624740708276461574, 1264044166957457702, 1516157321303777606, 1016399127218856366, 2367, 5, 1714623022468730886, 1070762916261527558, 1399577688019505158, 1858176802441445382, 2281295093155930118, 1678068199370956806, 2367, 1, 2416622640286195718, 1867368599080443910, 2380620377457737734, 1740951081999368198, 2263007698203926534, 1542792913176846430, 2399, 1921279492604313606, 2434460747719380998, 1750186824685060102, 2380400054385209350] ++ tail) = some tail from by
      intro tail
      rfl) suffix1325
  | decide +kernel

theorem ok_root_0_8_8_b27_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_9.r.r T2_5.r.r T3_0.l.r T4_8.r.l T5_8.r.r suffix1325 = some suffix1357 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_9.r.r T2_5.r.r T3_0.l.r T4_8.r.l T5_8.r.r ([0, 2245827910658048006, 3573659087875970298, 2367, 2367, 2534295359651852294, 13, 2543535440174813318, 3745050958812002138, 2254447446098022926, 3433581306078050306, 2367, 2379, 13, 2515902513568035914, 3591506358936705410, 3334574060476268550, 4608252425876071778, 2367, 2395, 3380058154375385094, 4608836734224520258, 3879817000657694726, 2395, 3896656770067099654, 4607777105805203498, 2399, 2379, 3744400393229037718, 4608414246613350106, 3960318336897643262, 4608287183516219826] ++ tail) = some tail from by
      intro tail
      rfl) suffix1357
  | decide +kernel


end MUB6Joint.Seed0Native.Slab09_05
