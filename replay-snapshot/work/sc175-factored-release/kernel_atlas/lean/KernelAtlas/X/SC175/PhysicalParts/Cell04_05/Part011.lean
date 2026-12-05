import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell04_05.Part010

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay04_05
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_2_6_2 : run_root_2_6 T5_2 suffix12261 = some suffix12265 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_6 T5_2 ([0, 736756341208997886, 2362906791676747014, 1237513191904205974] ++ tail) = some tail from by
      intro tail
      rfl) suffix12265
  | decide +kernel

theorem ok_root_2_6_3 : run_root_2_6 T5_3 suffix12265 = some suffix12265 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_6 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12265
  | decide +kernel

theorem ok_root_2_6_4 : run_root_2_6 T5_4 suffix12265 = some suffix12265 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_6 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12265
  | decide +kernel

theorem ok_root_2_6_5 : run_root_2_6 T5_5 suffix12265 = some suffix12265 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_6 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12265
  | decide +kernel

theorem ok_root_2_6_6 : run_root_2_6 T5_6 suffix12265 = some suffix12265 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_6 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12265
  | decide +kernel

theorem ok_root_2_6_7 : run_root_2_6 T5_7 suffix12265 = some suffix12265 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_6 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12265
  | decide +kernel

theorem ok_root_2_6_8 : run_root_2_6 T5_8 suffix12265 = some suffix12265 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_6 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12265
  | decide +kernel

theorem ok_root_2_6_9 : run_root_2_6 T5_9 suffix12265 = some suffix12265 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_6 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12265
  | decide +kernel

theorem ok_root_2_6_10 : run_root_2_6 T5_10 suffix12265 = some suffix12265 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_6 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12265
  | decide +kernel

theorem ok_root_2_6_11 : run_root_2_6 T5_11 suffix12265 = some suffix12266 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_6 T5_11 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix12266
  | decide +kernel

theorem ok_root_2_6 : run_root_2 T4_6 suffix5995 = some suffix12266 := by
  have h12 : allH [] run_root_2_6 suffix12266 = some suffix12266 := rfl
  have h11 := prepend (f := run_root_2_6) ok_root_2_6_11 h12
  have h10 := prepend (f := run_root_2_6) ok_root_2_6_10 h11
  have h9 := prepend (f := run_root_2_6) ok_root_2_6_9 h10
  have h8 := prepend (f := run_root_2_6) ok_root_2_6_8 h9
  have h7 := prepend (f := run_root_2_6) ok_root_2_6_7 h8
  have h6 := prepend (f := run_root_2_6) ok_root_2_6_6 h7
  have h5 := prepend (f := run_root_2_6) ok_root_2_6_5 h6
  have h4 := prepend (f := run_root_2_6) ok_root_2_6_4 h5
  have h3 := prepend (f := run_root_2_6) ok_root_2_6_3 h4
  have h2 := prepend (f := run_root_2_6) ok_root_2_6_2 h3
  have h1 := prepend (f := run_root_2_6) ok_root_2_6_1 h2
  have h0 := prepend (f := run_root_2_6) ok_root_2_6_0 h1
  exact h0

theorem ok_root_2_7 : run_root_2 T4_7 suffix12266 = some suffix12276 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_7 ([0, 8010769840910766, 413537157685178478, 1597223538844209158, 0, 8398200368911326, 494400611123130374, 8241025478071458, 7857009675101946, 8634476359062850] ++ tail) = some tail from by
      intro tail
      rfl) suffix12276
  | decide +kernel

theorem ok_root_2_8 : run_root_2 T4_8 suffix12276 = some suffix12280 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_8 ([1985100471138930694, 1107285700249554950, 8653150499525150, 918467927088484358] ++ tail) = some tail from by
      intro tail
      rfl) suffix12280
  | decide +kernel

theorem ok_root_2_9 : run_root_2 T4_9 suffix12280 = some suffix12283 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_9 ([3030155785930149894, 2075075921469931526, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix12283
  | decide +kernel

theorem ok_root_2_10 : run_root_2 T4_10 suffix12283 = some suffix12284 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_10 ([2202258806687273414] ++ tail) = some tail from by
      intro tail
      rfl) suffix12284
  | decide +kernel

theorem ok_root_2_11 : run_root_2 T4_11 suffix12284 = some suffix12295 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_11 ([0, 2785945689200741242, 0, 2957435105074748258, 2705030787694074186, 3263732363901434314, 3164530096761477194, 0, 2164800649366083986, 3083500601028383334, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix12295
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix2971 = some suffix12295 := by
  have h12 : allH [] run_root_2 suffix12295 = some suffix12295 := rfl
  have h11 := prepend (f := run_root_2) ok_root_2_11 h12
  have h10 := prepend (f := run_root_2) ok_root_2_10 h11
  have h9 := prepend (f := run_root_2) ok_root_2_9 h10
  have h8 := prepend (f := run_root_2) ok_root_2_8 h9
  have h7 := prepend (f := run_root_2) ok_root_2_7 h8
  have h6 := prepend (f := run_root_2) ok_root_2_6 h7
  have h5 := prepend (f := run_root_2) ok_root_2_5 h6
  have h4 := prepend (f := run_root_2) ok_root_2_4 h5
  have h3 := prepend (f := run_root_2) ok_root_2_3 h4
  have h2 := prepend (f := run_root_2) ok_root_2_2 h3
  have h1 := prepend (f := run_root_2) ok_root_2_1 h2
  have h0 := prepend (f := run_root_2) ok_root_2_0 h1
  exact h0

noncomputable def run_root_3 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_4.v).add T2_5.v).add T3_3.v).add v.v) T1_4 T2_5 T3_3 v L5

theorem ok_root_3_0 : run_root_3 T4_0 suffix12295 = some suffix12309 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_0 ([3271271381005769602, 2407327165730265658, 1732288358844996106, 0, 3342629619411981498, 3117150647985484734, 3481291118480569962, 0, 3932459849095561222, 3671136781385580550, 1, 3868600119415907182, 4121091527245963270, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix12309
  | decide +kernel

theorem ok_root_3_1 : run_root_3 T4_1 suffix12309 = some suffix12314 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_1 ([2982270687722346650, 0, 3706470193485936242, 3949664298511901654, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix12314
  | decide +kernel

theorem ok_root_3_2 : run_root_3 T4_2 suffix12314 = some suffix12314 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12314
  | decide +kernel

theorem ok_root_3_3 : run_root_3 T4_3 suffix12314 = some suffix12314 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12314
  | decide +kernel

theorem ok_root_3_4 : run_root_3 T4_4 suffix12314 = some suffix12314 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12314
  | decide +kernel

noncomputable def run_root_3_5 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_5.v).add T3_3.v).add T4_5.v).add v.v) T1_4 T2_5 T3_3 T4_5 v

theorem ok_root_3_5_0 : run_root_3_5 T5_0 suffix12314 = some suffix12393 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_5 T5_0 ([0, 0, 1594280885294697354, 2479354746589801622, 3725343314755128398, 3053445675471464346, 0, 695, 695, 695, 695, 695, 695, 695, 351, 695, 351, 695, 0, 17, 3661432058621356554, 0, 695, 695, 695, 695, 351, 695, 351, 695, 695, 695, 695, 695, 17, 17, 0, 13, 3662693142591006490, 0, 695, 695, 695, 695, 351, 695, 351, 695, 695, 695, 695, 695, 695, 3582173706163726754, 13, 0, 4499760141202295250, 3787875582694679922, 0, 351, 695, 351, 695, 695, 695, 351, 695, 695, 695, 351, 695, 695, 695, 695, 695, 4391049287822297114, 3823562100783760898, 4284568123091699530, 4454812879104140666] ++ tail) = some tail from by
      intro tail
      rfl) suffix12393
  | decide +kernel

theorem ok_root_3_5_1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_3.l.v).add T4_5.l.v).add T5_1.l.v) T1_4.l T2_5.l T3_3.l T4_5.l T5_1.l suffix12394 = some suffix12394 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_3.l.v).add T4_5.l.v).add T5_1.l.v) T1_4.l T2_5.l T3_3.l T4_5.l T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12394
  | decide +kernel

theorem ok_root_3_5_1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_3.l.v).add T4_5.l.v).add T5_1.r.v) T1_4.l T2_5.l T3_3.l T4_5.l T5_1.r suffix12394 = some suffix12394 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_3.l.v).add T4_5.l.v).add T5_1.r.v) T1_4.l T2_5.l T3_3.l T4_5.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12394
  | decide +kernel

theorem ok_root_3_5_1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_3.l.v).add T4_5.r.v).add T5_1.l.v) T1_4.l T2_5.l T3_3.l T4_5.r T5_1.l suffix12394 = some suffix12439 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_3.l.v).add T4_5.r.v).add T5_1.l.v) T1_4.l T2_5.l T3_3.l T4_5.r T5_1.l ([0, 2658105878050951166, 1973167509539651582, 1308526907287023614, 2183247802512166910, 3654213707402178494, 1, 0, 351, 351, 351, 351, 351, 351, 351, 695, 695, 351, 351, 351, 351, 695, 695, 351, 351, 351, 351, 695, 351, 695, 351, 0, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 2965189712456986622, 2551985343181967358] ++ tail) = some tail from by
      intro tail
      rfl) suffix12439
  | decide +kernel

theorem ok_root_3_5_1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_3.l.v).add T4_5.r.v).add T5_1.r.v) T1_4.l T2_5.l T3_3.l T4_5.r T5_1.r suffix12439 = some suffix12441 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_3.l.v).add T4_5.r.v).add T5_1.r.v) T1_4.l T2_5.l T3_3.l T4_5.r T5_1.r ([0, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix12441
  | decide +kernel

theorem ok_root_3_5_1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_3.r.v).add T4_5.l.v).add T5_1.l.v) T1_4.l T2_5.l T3_3.r T4_5.l T5_1.l suffix12441 = some suffix12441 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_3.r.v).add T4_5.l.v).add T5_1.l.v) T1_4.l T2_5.l T3_3.r T4_5.l T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12441
  | decide +kernel

theorem ok_root_3_5_1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_3.r.v).add T4_5.l.v).add T5_1.r.v) T1_4.l T2_5.l T3_3.r T4_5.l T5_1.r suffix12441 = some suffix12441 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_3.r.v).add T4_5.l.v).add T5_1.r.v) T1_4.l T2_5.l T3_3.r T4_5.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12441
  | decide +kernel

theorem ok_root_3_5_1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_3.r.v).add T4_5.r.v).add T5_1.l.v) T1_4.l T2_5.l T3_3.r T4_5.r T5_1.l suffix12441 = some suffix12441 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_3.r.v).add T4_5.r.v).add T5_1.l.v) T1_4.l T2_5.l T3_3.r T4_5.r T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12441
  | decide +kernel

theorem ok_root_3_5_1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_3.r.v).add T4_5.r.v).add T5_1.r.v) T1_4.l T2_5.l T3_3.r T4_5.r T5_1.r suffix12441 = some suffix12441 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_3.r.v).add T4_5.r.v).add T5_1.r.v) T1_4.l T2_5.l T3_3.r T4_5.r T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12441
  | decide +kernel

theorem ok_root_3_5_1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_3.l.v).add T4_5.l.v).add T5_1.l.v) T1_4.l T2_5.r T3_3.l T4_5.l T5_1.l suffix12441 = some suffix12442 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_3.l.v).add T4_5.l.v).add T5_1.l.v) T1_4.l T2_5.r T3_3.l T4_5.l T5_1.l ([3017417998225329614] ++ tail) = some tail from by
      intro tail
      rfl) suffix12442
  | decide +kernel

theorem ok_root_3_5_1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_3.l.v).add T4_5.l.v).add T5_1.r.v) T1_4.l T2_5.r T3_3.l T4_5.l T5_1.r suffix12442 = some suffix12442 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_3.l.v).add T4_5.l.v).add T5_1.r.v) T1_4.l T2_5.r T3_3.l T4_5.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12442
  | decide +kernel

theorem ok_root_3_5_1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_3.l.v).add T4_5.r.v).add T5_1.l.v) T1_4.l T2_5.r T3_3.l T4_5.r T5_1.l suffix12442 = some suffix12593 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_3.l.v).add T4_5.r.v).add T5_1.l.v) T1_4.l T2_5.r T3_3.l T4_5.r T5_1.l ([0, 2900324657072286854, 2864894070748131326, 0, 695, 351, 695, 351, 695, 17, 17, 0, 17, 351, 351, 351, 835930816267046694, 2999404166197895158, 1, 351, 619459418028937214, 17, 970704759753412606, 2036214841888313342, 17, 17, 2224785872205384594, 17, 4174842007858732598, 3725823847409541118, 0, 351, 351, 351, 351, 695, 695, 351, 351, 351, 351, 351, 695, 695, 695, 351, 351, 351, 351, 695, 351, 351, 351, 351, 351, 351, 351, 695, 351, 695, 351, 0, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 4454892102463152126, 1, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 0, 695, 695, 695, 695, 695, 0, 695, 2209457432312680446, 695, 2579820527884693502, 695, 3054132811257757694, 3607389618755037738, 4057749538298117518, 0, 351, 351, 351, 351, 351, 351, 695, 695, 351, 17, 351, 0, 351, 351, 351, 351, 17, 4472599183504711262, 17, 3026426175909830654, 17, 17, 17, 3134512619878377546, 17, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 17, 4607689623874075074, 17, 351, 17, 3215576957061631022] ++ tail) = some tail from by
      intro tail
      rfl) suffix12593
  | decide +kernel

theorem ok_root_3_5_1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_3.l.v).add T4_5.r.v).add T5_1.r.v) T1_4.l T2_5.r T3_3.l T4_5.r T5_1.r suffix12593 = some suffix12607 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_3.l.v).add T4_5.r.v).add T5_1.r.v) T1_4.l T2_5.r T3_3.l T4_5.r T5_1.r ([0, 1605298771059126270, 2008886244675809278, 1983082570129063934, 2423023578260140030, 1, 2389416923093839870, 1, 2632505560617275390, 3698578834170322614, 2991382558077681662, 2695143278411890686, 3189311993887391742, 2866130350001389566] ++ tail) = some tail from by
      intro tail
      rfl) suffix12607
  | decide +kernel

theorem ok_root_3_5_1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_3.r.v).add T4_5.l.v).add T5_1.l.v) T1_4.l T2_5.r T3_3.r T4_5.l T5_1.l suffix12607 = some suffix12607 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_3.r.v).add T4_5.l.v).add T5_1.l.v) T1_4.l T2_5.r T3_3.r T4_5.l T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12607
  | decide +kernel

theorem ok_root_3_5_1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_3.r.v).add T4_5.l.v).add T5_1.r.v) T1_4.l T2_5.r T3_3.r T4_5.l T5_1.r suffix12607 = some suffix12607 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_3.r.v).add T4_5.l.v).add T5_1.r.v) T1_4.l T2_5.r T3_3.r T4_5.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12607
  | decide +kernel

theorem ok_root_3_5_1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_3.r.v).add T4_5.r.v).add T5_1.l.v) T1_4.l T2_5.r T3_3.r T4_5.r T5_1.l suffix12607 = some suffix12608 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_3.r.v).add T4_5.r.v).add T5_1.l.v) T1_4.l T2_5.r T3_3.r T4_5.r T5_1.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix12608
  | decide +kernel

theorem ok_root_3_5_1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_3.r.v).add T4_5.r.v).add T5_1.r.v) T1_4.l T2_5.r T3_3.r T4_5.r T5_1.r suffix12608 = some suffix12609 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_3.r.v).add T4_5.r.v).add T5_1.r.v) T1_4.l T2_5.r T3_3.r T4_5.r T5_1.r ([3324156373618151422] ++ tail) = some tail from by
      intro tail
      rfl) suffix12609
  | decide +kernel

theorem ok_root_3_5_1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_3.l.v).add T4_5.l.v).add T5_1.l.v) T1_4.r T2_5.l T3_3.l T4_5.l T5_1.l suffix12609 = some suffix12609 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_3.l.v).add T4_5.l.v).add T5_1.l.v) T1_4.r T2_5.l T3_3.l T4_5.l T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12609
  | decide +kernel

theorem ok_root_3_5_1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_3.l.v).add T4_5.l.v).add T5_1.r.v) T1_4.r T2_5.l T3_3.l T4_5.l T5_1.r suffix12609 = some suffix12609 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_3.l.v).add T4_5.l.v).add T5_1.r.v) T1_4.r T2_5.l T3_3.l T4_5.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12609
  | decide +kernel

theorem ok_root_3_5_1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_3.l.v).add T4_5.r.v).add T5_1.l.v) T1_4.r T2_5.l T3_3.l T4_5.r T5_1.l suffix12609 = some suffix12645 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_3.l.v).add T4_5.r.v).add T5_1.l.v) T1_4.r T2_5.l T3_3.l T4_5.r T5_1.l ([0, 3038869824955272406, 2931645578550390782, 3753978994585881742, 0, 351, 351, 351, 351, 695, 351, 351, 351, 351, 351, 695, 351, 351, 351, 351, 351, 695, 13, 351, 351, 351, 351, 695, 351, 3264190852415627262, 3640082782856576774, 3462278643686125566, 3673371598013164226, 3710046907004722558, 13, 3664870173133991190] ++ tail) = some tail from by
      intro tail
      rfl) suffix12645
  | decide +kernel

theorem ok_root_3_5_1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_3.l.v).add T4_5.r.v).add T5_1.r.v) T1_4.r T2_5.l T3_3.l T4_5.r T5_1.r suffix12645 = some suffix12646 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_3.l.v).add T4_5.r.v).add T5_1.r.v) T1_4.r T2_5.l T3_3.l T4_5.r T5_1.r ([3300105943816179710] ++ tail) = some tail from by
      intro tail
      rfl) suffix12646
  | decide +kernel

theorem ok_root_3_5_1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_3.r.v).add T4_5.l.v).add T5_1.l.v) T1_4.r T2_5.l T3_3.r T4_5.l T5_1.l suffix12646 = some suffix12646 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_3.r.v).add T4_5.l.v).add T5_1.l.v) T1_4.r T2_5.l T3_3.r T4_5.l T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12646
  | decide +kernel

theorem ok_root_3_5_1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_3.r.v).add T4_5.l.v).add T5_1.r.v) T1_4.r T2_5.l T3_3.r T4_5.l T5_1.r suffix12646 = some suffix12646 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_3.r.v).add T4_5.l.v).add T5_1.r.v) T1_4.r T2_5.l T3_3.r T4_5.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12646
  | decide +kernel

theorem ok_root_3_5_1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_3.r.v).add T4_5.r.v).add T5_1.l.v) T1_4.r T2_5.l T3_3.r T4_5.r T5_1.l suffix12646 = some suffix12647 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_3.r.v).add T4_5.r.v).add T5_1.l.v) T1_4.r T2_5.l T3_3.r T4_5.r T5_1.l ([3272120221873646630] ++ tail) = some tail from by
      intro tail
      rfl) suffix12647
  | decide +kernel

theorem ok_root_3_5_1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_3.r.v).add T4_5.r.v).add T5_1.r.v) T1_4.r T2_5.l T3_3.r T4_5.r T5_1.r suffix12647 = some suffix12647 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_3.r.v).add T4_5.r.v).add T5_1.r.v) T1_4.r T2_5.l T3_3.r T4_5.r T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12647
  | decide +kernel

theorem ok_root_3_5_1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_3.l.v).add T4_5.l.v).add T5_1.l.v) T1_4.r T2_5.r T3_3.l T4_5.l T5_1.l suffix12647 = some suffix12647 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_3.l.v).add T4_5.l.v).add T5_1.l.v) T1_4.r T2_5.r T3_3.l T4_5.l T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12647
  | decide +kernel

theorem ok_root_3_5_1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_3.l.v).add T4_5.l.v).add T5_1.r.v) T1_4.r T2_5.r T3_3.l T4_5.l T5_1.r suffix12647 = some suffix12647 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_3.l.v).add T4_5.l.v).add T5_1.r.v) T1_4.r T2_5.r T3_3.l T4_5.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12647
  | decide +kernel

theorem ok_root_3_5_1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_3.l.v).add T4_5.r.v).add T5_1.l.v) T1_4.r T2_5.r T3_3.l T4_5.r T5_1.l suffix12647 = some suffix12813 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_3.l.v).add T4_5.r.v).add T5_1.l.v) T1_4.r T2_5.r T3_3.l T4_5.r T5_1.l ([0, 4545477833988258950, 4330114617889005278, 0, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 695, 351, 351, 351, 351, 351, 351, 351, 695, 351, 351, 351, 351, 351, 351, 351, 695, 351, 351, 351, 0, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 0, 695, 695, 695, 695, 695, 695, 695, 695, 695, 0, 351, 351, 695, 351, 351, 695, 695, 351, 351, 351, 351, 695, 695, 4607460474769349226, 4365123932173376606, 0, 351, 351, 351, 351, 695, 351, 695, 351, 17, 351, 695, 351, 17, 695, 695, 351, 351, 351, 351, 351, 695, 351, 351, 695, 351, 4608032323920451290, 695, 351, 0, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 4607882940553680890, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 4039734684909291730, 4607196946113314398, 4321168665514768866, 4438992330657234254, 4194909546098239994, 4276669229833067774, 4608388213265602538, 4555004878572755666, 4608102176958515282, 4608775171770579770] ++ tail) = some tail from by
      intro tail
      rfl) suffix12813
  | decide +kernel

theorem ok_root_3_5_1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_3.l.v).add T4_5.r.v).add T5_1.r.v) T1_4.r T2_5.r T3_3.l T4_5.r T5_1.r suffix12813 = some suffix12828 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_3.l.v).add T4_5.r.v).add T5_1.r.v) T1_4.r T2_5.r T3_3.l T4_5.r T5_1.r ([0, 3281647760042229758, 2948610480786579454, 3380612430576779262, 3861477589310774542, 3681333955975454198, 3317114354922430142, 4149329784255561726, 3510654626057863166, 3898974512435175118, 4169273614476156926, 3925081974519110726, 3574100596677942550, 4294236049808301446, 3808287527857561190] ++ tail) = some tail from by
      intro tail
      rfl) suffix12828
  | decide +kernel

theorem ok_root_3_5_1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_3.r.v).add T4_5.l.v).add T5_1.l.v) T1_4.r T2_5.r T3_3.r T4_5.l T5_1.l suffix12828 = some suffix12828 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_3.r.v).add T4_5.l.v).add T5_1.l.v) T1_4.r T2_5.r T3_3.r T4_5.l T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12828
  | decide +kernel

theorem ok_root_3_5_1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_3.r.v).add T4_5.l.v).add T5_1.r.v) T1_4.r T2_5.r T3_3.r T4_5.l T5_1.r suffix12828 = some suffix12828 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_3.r.v).add T4_5.l.v).add T5_1.r.v) T1_4.r T2_5.r T3_3.r T4_5.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12828
  | decide +kernel

theorem ok_root_3_5_1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_3.r.v).add T4_5.r.v).add T5_1.l.v) T1_4.r T2_5.r T3_3.r T4_5.r T5_1.l suffix12828 = some suffix12832 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_3.r.v).add T4_5.r.v).add T5_1.l.v) T1_4.r T2_5.r T3_3.r T4_5.r T5_1.l ([0, 4302996004180021246, 4607293416476245334, 4608607856848870274] ++ tail) = some tail from by
      intro tail
      rfl) suffix12832
  | decide +kernel

theorem ok_root_3_5_1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_3.r.v).add T4_5.r.v).add T5_1.r.v) T1_4.r T2_5.r T3_3.r T4_5.r T5_1.r suffix12832 = some suffix12835 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_3.r.v).add T4_5.r.v).add T5_1.r.v) T1_4.r T2_5.r T3_3.r T4_5.r T5_1.r ([0, 4194233632665698302, 4609355686906896038] ++ tail) = some tail from by
      intro tail
      rfl) suffix12835
  | decide +kernel

theorem ok_root_3_5_1 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_5.v).add T3_3.v).add T4_5.v).add T5_1.v) T1_4 T2_5 T3_3 T4_5 T5_1 suffix12393 = some suffix12835 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_4 T2_5 T3_3 T4_5 T5_1 suffix12394 = some suffix12835
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12609)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12441)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12441)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12394)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12394)
            · exact ok_root_3_5_1_b0
            · exact ok_root_3_5_1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12439)
            · exact ok_root_3_5_1_b2
            · exact ok_root_3_5_1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12441)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12441)
            · exact ok_root_3_5_1_b4
            · exact ok_root_3_5_1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12441)
            · exact ok_root_3_5_1_b6
            · exact ok_root_3_5_1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12607)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12442)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12442)
            · exact ok_root_3_5_1_b8
            · exact ok_root_3_5_1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12593)
            · exact ok_root_3_5_1_b10
            · exact ok_root_3_5_1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12607)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12607)
            · exact ok_root_3_5_1_b12
            · exact ok_root_3_5_1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12608)
            · exact ok_root_3_5_1_b14
            · exact ok_root_3_5_1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12647)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12646)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12609)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12609)
            · exact ok_root_3_5_1_b16
            · exact ok_root_3_5_1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12645)
            · exact ok_root_3_5_1_b18
            · exact ok_root_3_5_1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12646)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12646)
            · exact ok_root_3_5_1_b20
            · exact ok_root_3_5_1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12647)
            · exact ok_root_3_5_1_b22
            · exact ok_root_3_5_1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12828)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12647)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12647)
            · exact ok_root_3_5_1_b24
            · exact ok_root_3_5_1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12813)
            · exact ok_root_3_5_1_b26
            · exact ok_root_3_5_1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12828)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12828)
            · exact ok_root_3_5_1_b28
            · exact ok_root_3_5_1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12832)
            · exact ok_root_3_5_1_b30
            · exact ok_root_3_5_1_b31

theorem ok_root_3_5_2 : run_root_3_5 T5_2 suffix12835 = some suffix12838 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_5 T5_2 ([0, 2659071346243690494, 3164115945526402566] ++ tail) = some tail from by
      intro tail
      rfl) suffix12838
  | decide +kernel

theorem ok_root_3_5_3 : run_root_3_5 T5_3 suffix12838 = some suffix12839 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_5 T5_3 ([2119097226587282846] ++ tail) = some tail from by
      intro tail
      rfl) suffix12839
  | decide +kernel

theorem ok_root_3_5_4 : run_root_3_5 T5_4 suffix12839 = some suffix12839 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_5 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12839
  | decide +kernel

theorem ok_root_3_5_5 : run_root_3_5 T5_5 suffix12839 = some suffix12839 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_5 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12839
  | decide +kernel

theorem ok_root_3_5_6 : run_root_3_5 T5_6 suffix12839 = some suffix12839 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_5 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12839
  | decide +kernel

theorem ok_root_3_5_7 : run_root_3_5 T5_7 suffix12839 = some suffix12839 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_5 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12839
  | decide +kernel

theorem ok_root_3_5_8 : run_root_3_5 T5_8 suffix12839 = some suffix12839 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_5 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12839
  | decide +kernel

theorem ok_root_3_5_9 : run_root_3_5 T5_9 suffix12839 = some suffix12839 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_5 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12839
  | decide +kernel

theorem ok_root_3_5_10 : run_root_3_5 T5_10 suffix12839 = some suffix12839 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_5 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12839
  | decide +kernel

theorem ok_root_3_5_11 : run_root_3_5 T5_11 suffix12839 = some suffix12839 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_5 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12839
  | decide +kernel

theorem ok_root_3_5 : run_root_3 T4_5 suffix12314 = some suffix12839 := by
  have h12 : allH [] run_root_3_5 suffix12839 = some suffix12839 := rfl
  have h11 := prepend (f := run_root_3_5) ok_root_3_5_11 h12
  have h10 := prepend (f := run_root_3_5) ok_root_3_5_10 h11
  have h9 := prepend (f := run_root_3_5) ok_root_3_5_9 h10
  have h8 := prepend (f := run_root_3_5) ok_root_3_5_8 h9
  have h7 := prepend (f := run_root_3_5) ok_root_3_5_7 h8
  have h6 := prepend (f := run_root_3_5) ok_root_3_5_6 h7
  have h5 := prepend (f := run_root_3_5) ok_root_3_5_5 h6
  have h4 := prepend (f := run_root_3_5) ok_root_3_5_4 h5
  have h3 := prepend (f := run_root_3_5) ok_root_3_5_3 h4
  have h2 := prepend (f := run_root_3_5) ok_root_3_5_2 h3
  have h1 := prepend (f := run_root_3_5) ok_root_3_5_1 h2
  have h0 := prepend (f := run_root_3_5) ok_root_3_5_0 h1
  exact h0

noncomputable def run_root_3_6 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_5.v).add T3_3.v).add T4_6.v).add v.v) T1_4 T2_5 T3_3 T4_6 v

theorem ok_root_3_6_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_3.l.v).add T4_6.l.v).add T5_0.l.v) T1_4.l T2_5.l T3_3.l T4_6.l T5_0.l suffix12840 = some suffix12840 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_3.l.v).add T4_6.l.v).add T5_0.l.v) T1_4.l T2_5.l T3_3.l T4_6.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12840
  | decide +kernel

theorem ok_root_3_6_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_3.l.v).add T4_6.l.v).add T5_0.r.v) T1_4.l T2_5.l T3_3.l T4_6.l T5_0.r suffix12840 = some suffix12878 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_3.l.v).add T4_6.l.v).add T5_0.r.v) T1_4.l T2_5.l T3_3.l T4_6.l T5_0.r ([0, 4828013887658426, 0, 695, 695, 195513467526969122, 555, 7144765451589890, 1882510721426420986, 0, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 555, 695, 695, 695, 695, 695, 555, 695, 695, 0, 695, 555, 695, 555, 555, 695, 1684800662333815106] ++ tail) = some tail from by
      intro tail
      rfl) suffix12878
  | decide +kernel

theorem ok_root_3_6_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_3.l.v).add T4_6.r.v).add T5_0.l.v) T1_4.l T2_5.l T3_3.l T4_6.r T5_0.l suffix12878 = some suffix12878 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_3.l.v).add T4_6.r.v).add T5_0.l.v) T1_4.l T2_5.l T3_3.l T4_6.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12878
  | decide +kernel

theorem ok_root_3_6_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_3.l.v).add T4_6.r.v).add T5_0.r.v) T1_4.l T2_5.l T3_3.l T4_6.r T5_0.r suffix12878 = some suffix12879 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_3.l.v).add T4_6.r.v).add T5_0.r.v) T1_4.l T2_5.l T3_3.l T4_6.r T5_0.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix12879
  | decide +kernel

theorem ok_root_3_6_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_3.r.v).add T4_6.l.v).add T5_0.l.v) T1_4.l T2_5.l T3_3.r T4_6.l T5_0.l suffix12879 = some suffix12879 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_3.r.v).add T4_6.l.v).add T5_0.l.v) T1_4.l T2_5.l T3_3.r T4_6.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12879
  | decide +kernel

theorem ok_root_3_6_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_3.r.v).add T4_6.l.v).add T5_0.r.v) T1_4.l T2_5.l T3_3.r T4_6.l T5_0.r suffix12879 = some suffix12879 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_3.r.v).add T4_6.l.v).add T5_0.r.v) T1_4.l T2_5.l T3_3.r T4_6.l T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12879
  | decide +kernel

theorem ok_root_3_6_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_3.r.v).add T4_6.r.v).add T5_0.l.v) T1_4.l T2_5.l T3_3.r T4_6.r T5_0.l suffix12879 = some suffix12879 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_3.r.v).add T4_6.r.v).add T5_0.l.v) T1_4.l T2_5.l T3_3.r T4_6.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12879
  | decide +kernel

theorem ok_root_3_6_0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_3.r.v).add T4_6.r.v).add T5_0.r.v) T1_4.l T2_5.l T3_3.r T4_6.r T5_0.r suffix12879 = some suffix12879 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_3.r.v).add T4_6.r.v).add T5_0.r.v) T1_4.l T2_5.l T3_3.r T4_6.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12879
  | decide +kernel

theorem ok_root_3_6_0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_3.l.v).add T4_6.l.v).add T5_0.l.v) T1_4.l T2_5.r T3_3.l T4_6.l T5_0.l suffix12879 = some suffix12879 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_3.l.v).add T4_6.l.v).add T5_0.l.v) T1_4.l T2_5.r T3_3.l T4_6.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12879
  | decide +kernel

theorem ok_root_3_6_0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_3.l.v).add T4_6.l.v).add T5_0.r.v) T1_4.l T2_5.r T3_3.l T4_6.l T5_0.r suffix12879 = some suffix12908 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_3.l.v).add T4_6.l.v).add T5_0.r.v) T1_4.l T2_5.r T3_3.l T4_6.l T5_0.r ([0, 1270022807483455354, 2350885812564964498, 0, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 662274532878316518, 2702477983930644630, 1103389612773938306, 2404929445911225690, 1621303733494551366] ++ tail) = some tail from by
      intro tail
      rfl) suffix12908
  | decide +kernel

theorem ok_root_3_6_0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_3.l.v).add T4_6.r.v).add T5_0.l.v) T1_4.l T2_5.r T3_3.l T4_6.r T5_0.l suffix12908 = some suffix12908 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_3.l.v).add T4_6.r.v).add T5_0.l.v) T1_4.l T2_5.r T3_3.l T4_6.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12908
  | decide +kernel

theorem ok_root_3_6_0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_3.l.v).add T4_6.r.v).add T5_0.r.v) T1_4.l T2_5.r T3_3.l T4_6.r T5_0.r suffix12908 = some suffix12909 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_3.l.v).add T4_6.r.v).add T5_0.r.v) T1_4.l T2_5.r T3_3.l T4_6.r T5_0.r ([599663865172587486] ++ tail) = some tail from by
      intro tail
      rfl) suffix12909
  | decide +kernel

theorem ok_root_3_6_0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_3.r.v).add T4_6.l.v).add T5_0.l.v) T1_4.l T2_5.r T3_3.r T4_6.l T5_0.l suffix12909 = some suffix12909 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_3.r.v).add T4_6.l.v).add T5_0.l.v) T1_4.l T2_5.r T3_3.r T4_6.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12909
  | decide +kernel

theorem ok_root_3_6_0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_3.r.v).add T4_6.l.v).add T5_0.r.v) T1_4.l T2_5.r T3_3.r T4_6.l T5_0.r suffix12909 = some suffix12909 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_3.r.v).add T4_6.l.v).add T5_0.r.v) T1_4.l T2_5.r T3_3.r T4_6.l T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12909
  | decide +kernel

theorem ok_root_3_6_0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_3.r.v).add T4_6.r.v).add T5_0.l.v) T1_4.l T2_5.r T3_3.r T4_6.r T5_0.l suffix12909 = some suffix12909 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_3.r.v).add T4_6.r.v).add T5_0.l.v) T1_4.l T2_5.r T3_3.r T4_6.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12909
  | decide +kernel

theorem ok_root_3_6_0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_3.r.v).add T4_6.r.v).add T5_0.r.v) T1_4.l T2_5.r T3_3.r T4_6.r T5_0.r suffix12909 = some suffix12909 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_3.r.v).add T4_6.r.v).add T5_0.r.v) T1_4.l T2_5.r T3_3.r T4_6.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12909
  | decide +kernel

theorem ok_root_3_6_0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_3.l.v).add T4_6.l.v).add T5_0.l.v) T1_4.r T2_5.l T3_3.l T4_6.l T5_0.l suffix12909 = some suffix12910 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_3.l.v).add T4_6.l.v).add T5_0.l.v) T1_4.r T2_5.l T3_3.l T4_6.l T5_0.l ([2893360458120852738] ++ tail) = some tail from by
      intro tail
      rfl) suffix12910
  | decide +kernel

theorem ok_root_3_6_0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_3.l.v).add T4_6.l.v).add T5_0.r.v) T1_4.r T2_5.l T3_3.l T4_6.l T5_0.r suffix12910 = some suffix13062 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_3.l.v).add T4_6.l.v).add T5_0.r.v) T1_4.r T2_5.l T3_3.l T4_6.l T5_0.r ([0, 2812471586449204962, 0, 1373462556230495566, 13, 2258220967572118702, 1740641477970622010, 555, 1283381028856462670, 13, 13, 555, 13, 1821776803476272162, 0, 555, 555, 555, 13, 2308367495422817286, 555, 871430896777950306, 555, 1652763893412952722, 170096674281093274, 3252571053858476998, 0, 695, 555, 555, 555, 695, 695, 695, 695, 695, 695, 555, 695, 695, 695, 695, 695, 695, 2636329822975887334, 555, 695, 695, 695, 695, 695, 695, 555, 695, 695, 695, 695, 2126870136852836630, 0, 555, 555, 555, 695, 555, 555, 555, 555, 695, 555, 555, 555, 555, 2739284468706251022, 695, 1375, 555, 555, 555, 555, 695, 695, 555, 0, 695, 695, 695, 695, 0, 695, 695, 13, 13, 2750604265179154170, 2948670289664124714, 3654433611025171666, 0, 13, 13, 555, 13, 13, 695, 4392496399742993270, 555, 695, 695, 695, 13, 13, 13, 1375, 13, 3451745239968313470, 0, 3960590425167094502, 555, 3028055692875771910, 555, 13, 1375, 3163057982585360390, 1375, 3734777967166251470, 555, 1375, 555, 3779734729883329022, 695, 3009421964410441814, 1375, 13, 1375, 4104907923373998582, 555, 13, 3817425213992355122, 4473789831324738166, 555, 3906187294451024110, 555, 13, 1375, 3942136857913360662, 1375, 3555776630870026082, 0, 13, 2777146476335969126, 695, 695, 13, 1375] ++ tail) = some tail from by
      intro tail
      rfl) suffix13062
  | decide +kernel

theorem ok_root_3_6_0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_3.l.v).add T4_6.r.v).add T5_0.l.v) T1_4.r T2_5.l T3_3.l T4_6.r T5_0.l suffix13062 = some suffix13062 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_3.l.v).add T4_6.r.v).add T5_0.l.v) T1_4.r T2_5.l T3_3.l T4_6.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13062
  | decide +kernel

theorem ok_root_3_6_0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_3.l.v).add T4_6.r.v).add T5_0.r.v) T1_4.r T2_5.l T3_3.l T4_6.r T5_0.r suffix13062 = some suffix13075 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_3.l.v).add T4_6.r.v).add T5_0.r.v) T1_4.r T2_5.l T3_3.l T4_6.r T5_0.r ([0, 431028067394123370, 0, 555, 555, 555, 555, 1769417912340182034, 1134042161537348454, 2551193629405753350, 2020613095684042878, 1336005380072796326, 2389793761040265510] ++ tail) = some tail from by
      intro tail
      rfl) suffix13075
  | decide +kernel

theorem ok_root_3_6_0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_3.r.v).add T4_6.l.v).add T5_0.l.v) T1_4.r T2_5.l T3_3.r T4_6.l T5_0.l suffix13075 = some suffix13075 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_3.r.v).add T4_6.l.v).add T5_0.l.v) T1_4.r T2_5.l T3_3.r T4_6.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13075
  | decide +kernel

theorem ok_root_3_6_0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_3.r.v).add T4_6.l.v).add T5_0.r.v) T1_4.r T2_5.l T3_3.r T4_6.l T5_0.r suffix13075 = some suffix13076 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_3.r.v).add T4_6.l.v).add T5_0.r.v) T1_4.r T2_5.l T3_3.r T4_6.l T5_0.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix13076
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay04_05
