import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell01_08
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay01_08
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_1.v).add T2_8.v).add v.v) T1_1 T2_8 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix9 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([88086690500976566, 0, 2993558913745426242, 0, 574913881173720018, 6915639585295194, 1903283347400956378, 106012965526575898, 7057356044049582] ++ tail) = some tail from by
      intro tail
      rfl) suffix9
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix9 = some suffix16 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([2119244996828732542, 0, 0, 0, 0, 0, 7030950585928122] ++ tail) = some tail from by
      intro tail
      rfl) suffix16
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix16 = some suffix35 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([0, 5, 0, 0, 5, 3654021994250246530, 0, 3834676213499040906, 0, 0, 4608493508633049698, 4607267943994516690, 4608191224197145486, 0, 4509442959867858950, 3843420276186095622, 7558568746797570, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix35
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix35 = some suffix66 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([0, 0, 3201782385569962674, 3930983301388443314, 0, 3681026936198403538, 0, 3065019104185291850, 3834562963776466950, 3460720497246646278, 3637492928164665906, 0, 0, 3978141212037210118, 0, 3245600218855773258, 3861300126627998218, 4183850096784500490, 3877605854582400082, 4499585993314787774, 4076615289740421010, 4608239504230503254, 3752829288821129222, 3518835492980670470, 3440756372112205490, 0, 7400869271153450, 7796710561254146, 548254782954834802, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix66
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix66 = some suffix79 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([1941048128554248394, 0, 3663839740202848278, 3379233139503521798, 3244617447979581446, 3535807366591201694, 3815663518479335430, 4329666568710299806, 3116497774668841878, 3341677446791598830, 2874759465137319942, 2695547796763725830, 2767807692183371782] ++ tail) = some tail from by
      intro tail
      rfl) suffix79
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix79 = some suffix89 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([3736152253630203138, 4607313635631433066, 3044581114954903806, 3350913824642297910, 2929356642023124998, 3145687822128115718, 3164370997088350246, 3164283096245350878, 3835028851824928442, 4609217340429755214] ++ tail) = some tail from by
      intro tail
      rfl) suffix89
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix89 = some suffix138 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([3434550750933272538, 0, 4472082175544042414, 4283239233497317382, 8300817444596034, 216168519839812074, 0, 3216777485609857230, 3518171231545193262, 0, 0, 0, 3520906850200379398, 3575196146600251678, 3372261751925645318, 3417754998190206982, 9, 3494035034370253574, 3146637704959528966, 2885569733102571526, 3309123953614794758, 0, 3156114901671523458, 2904318011537404718, 9, 3020919372826518914, 2984736747259957686, 2507799595723935750, 9, 2777562651775144878, 0, 3192038688337289222, 2940259243819565062, 2462816300261965830, 3656763090305073158, 3111695809743970310, 2525299450049404934, 0, 2004099687073165726, 576459027147665918, 2706125019086046242, 1589769414833160942, 1454001496218365958, 2192662503483732214, 3510830761679341722, 4473809682672887450, 4607594350793671662, 0, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix138
  | decide +kernel

noncomputable def run_root_7 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_1.v).add T2_8.v).add T3_7.v).add v.v) T1_1 T2_8 T3_7 v L5

theorem ok_root_7_0 : run_root_7 T4_0 suffix138 = some suffix144 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_0 ([3619345992932186498, 0, 0, 8583375208650938, 8230594695563738, 279174805484792466] ++ tail) = some tail from by
      intro tail
      rfl) suffix144
  | decide +kernel

theorem ok_root_7_1 : run_root_7 T4_1 suffix144 = some suffix148 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_1 ([0, 1499694878015252570, 1877178617023244706, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix148
  | decide +kernel

theorem ok_root_7_2 : run_root_7 T4_2 suffix148 = some suffix148 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix148
  | decide +kernel

theorem ok_root_7_3 : run_root_7 T4_3 suffix148 = some suffix148 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix148
  | decide +kernel

theorem ok_root_7_4 : run_root_7 T4_4 suffix148 = some suffix148 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix148
  | decide +kernel

theorem ok_root_7_5 : run_root_7 T4_5 suffix148 = some suffix148 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix148
  | decide +kernel

theorem ok_root_7_6 : run_root_7 T4_6 suffix148 = some suffix148 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix148
  | decide +kernel

theorem ok_root_7_7 : run_root_7 T4_7 suffix148 = some suffix148 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix148
  | decide +kernel

theorem ok_root_7_8 : run_root_7 T4_8 suffix148 = some suffix150 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_8 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix150
  | decide +kernel

noncomputable def run_root_7_9 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_8.v).add T3_7.v).add T4_9.v).add v.v) T1_1 T2_8 T3_7 T4_9 v

theorem ok_root_7_9_0 : run_root_7_9 T5_0 suffix150 = some suffix150 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_9 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix150
  | decide +kernel

theorem ok_root_7_9_1 : run_root_7_9 T5_1 suffix150 = some suffix150 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_9 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix150
  | decide +kernel

theorem ok_root_7_9_2 : run_root_7_9 T5_2 suffix150 = some suffix150 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_9 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix150
  | decide +kernel

theorem ok_root_7_9_3 : run_root_7_9 T5_3 suffix150 = some suffix150 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_9 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix150
  | decide +kernel

theorem ok_root_7_9_4 : run_root_7_9 T5_4 suffix150 = some suffix150 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_9 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix150
  | decide +kernel

theorem ok_root_7_9_5 : run_root_7_9 T5_5 suffix150 = some suffix153 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_9 T5_5 ([0, 3493326899275538438, 4607822973709672478] ++ tail) = some tail from by
      intro tail
      rfl) suffix153
  | decide +kernel

theorem ok_root_7_9_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_7.l.v).add T4_9.l.v).add T5_6.l.v) T1_1.l T2_8.l T3_7.l T4_9.l T5_6.l suffix154 = some suffix158 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_7.l.v).add T4_9.l.v).add T5_6.l.v) T1_1.l T2_8.l T3_7.l T4_9.l T5_6.l ([0, 3463142872518991878, 3854691779537043462, 3425983812774830086] ++ tail) = some tail from by
      intro tail
      rfl) suffix158
  | decide +kernel

theorem ok_root_7_9_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_7.l.v).add T4_9.l.v).add T5_6.r.v) T1_1.l T2_8.l T3_7.l T4_9.l T5_6.r suffix158 = some suffix175 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_7.l.v).add T4_9.l.v).add T5_6.r.v) T1_1.l T2_8.l T3_7.l T4_9.l T5_6.r ([0, 3283121663183466734, 2976876484762088054, 4608595172164748702, 3066947193316250526, 3512541799340622318, 3192750672058360662, 4608573873270142658, 3539377519510819946, 3093662882193379334, 2859783152190746766, 3273269764817555462, 3392478365070915134, 3503490885950947334, 3138698912365400486, 4169086769837260806, 4535781607440643706] ++ tail) = some tail from by
      intro tail
      rfl) suffix175
  | decide +kernel

theorem ok_root_7_9_6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_7.l.v).add T4_9.r.v).add T5_6.l.v) T1_1.l T2_8.l T3_7.l T4_9.r T5_6.l suffix175 = some suffix308 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_7.l.v).add T4_9.r.v).add T5_6.l.v) T1_1.l T2_8.l T3_7.l T4_9.r T5_6.l ([0, 1, 3354986173057081350, 1, 3237795877504983046, 3683256562683650054, 0, 1203, 3093971003196809358, 1203, 1203, 3247093287481688190, 1203, 1203, 3485784625809203270, 487, 21, 1203, 1203, 1, 1203, 1203, 3156924632509472774, 1203, 1203, 1, 1203, 1203, 3773689821547683846, 1203, 3539141443515891718, 0, 139, 1203, 139, 139, 139, 139, 139, 139, 3463266619141144606, 487, 139, 139, 139, 139, 139, 139, 1, 2841769269571379294, 139, 139, 139, 139, 139, 139, 1, 487, 151, 151, 3656604975890178054, 1203, 139, 139, 3827908586439311366, 3710709486254563334, 4608732851878245566, 4394667923177689094, 0, 3927058726813884422, 487, 151, 151, 21, 487, 139, 139, 487, 151, 151, 487, 21, 151, 3782811571740794886, 487, 151, 151, 4457982724166881286, 487, 4331890644911706118, 139, 487, 151, 487, 4610494092588184038, 151, 3102380128650092550, 1, 4608095221529632818, 1, 0, 1, 1, 1, 3906008214154653702, 139, 1, 1, 1, 4500233083973066758, 1, 139, 1, 1, 1, 1, 1, 3494176107469783046, 3381533374805139462, 3997818730424770566, 0, 487, 487, 3989555191410450438, 1, 3863471925419753478, 487, 487, 487, 1, 3827170544123895814, 1, 4457362960738209878] ++ tail) = some tail from by
      intro tail
      rfl) suffix308
  | decide +kernel

theorem ok_root_7_9_6_b3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.l.l.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.l T3_7.l.l T4_9.r.l T5_6.r.l suffix309 = some suffix310 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.l.l.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.l T3_7.l.l T4_9.r.l T5_6.r.l ([3184042557448364190] ++ tail) = some tail from by
      intro tail
      rfl) suffix310
  | decide +kernel

theorem ok_root_7_9_6_b3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.l.l.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.l T3_7.l.l T4_9.r.l T5_6.r.r suffix310 = some suffix311 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.l.l.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.l T3_7.l.l T4_9.r.l T5_6.r.r ([2850775798442643990] ++ tail) = some tail from by
      intro tail
      rfl) suffix311
  | decide +kernel

theorem ok_root_7_9_6_b3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.l.l.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.l T3_7.l.l T4_9.r.r T5_6.r.l suffix311 = some suffix312 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.l.l.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.l T3_7.l.l T4_9.r.r T5_6.r.l ([3066949044647419958] ++ tail) = some tail from by
      intro tail
      rfl) suffix312
  | decide +kernel

theorem ok_root_7_9_6_b3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.l.l.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.l T3_7.l.l T4_9.r.r T5_6.r.r suffix312 = some suffix313 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.l.l.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.l T3_7.l.l T4_9.r.r T5_6.r.r ([2670631890875314622] ++ tail) = some tail from by
      intro tail
      rfl) suffix313
  | decide +kernel

theorem ok_root_7_9_6_b3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.l.r.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.l T3_7.l.r T4_9.r.l T5_6.r.l suffix313 = some suffix346 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.l.r.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.l T3_7.l.r T4_9.r.l T5_6.r.l ([0, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 487, 487, 487, 487, 1203, 1203, 487, 487, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 487, 487, 487, 1203, 1203, 1203, 487] ++ tail) = some tail from by
      intro tail
      rfl) suffix346
  | decide +kernel

theorem ok_root_7_9_6_b3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.l.r.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.l T3_7.l.r T4_9.r.l T5_6.r.r suffix346 = some suffix373 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.l.r.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.l T3_7.l.r T4_9.r.l T5_6.r.r ([0, 1203, 1203, 1203, 1203, 1203, 1203, 487, 487, 487, 1203, 487, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 487, 487, 1203, 1203, 487, 1203] ++ tail) = some tail from by
      intro tail
      rfl) suffix373
  | decide +kernel

theorem ok_root_7_9_6_b3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.l.r.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.l T3_7.l.r T4_9.r.r T5_6.r.l suffix373 = some suffix406 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.l.r.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.l T3_7.l.r T4_9.r.r T5_6.r.l ([0, 1203, 487, 139, 151, 139, 1203, 139, 139, 487, 487, 151, 151, 487, 487, 139, 139, 1203, 1203, 151, 1203, 1203, 1203, 139, 139, 487, 487, 151, 151, 487, 487, 139, 151] ++ tail) = some tail from by
      intro tail
      rfl) suffix406
  | decide +kernel

theorem ok_root_7_9_6_b3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.l.r.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.l T3_7.l.r T4_9.r.r T5_6.r.r suffix406 = some suffix439 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.l.r.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.l T3_7.l.r T4_9.r.r T5_6.r.r ([0, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 487, 487, 487, 487, 487, 487, 487, 487, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 487, 487, 487, 487, 487, 487, 487, 487] ++ tail) = some tail from by
      intro tail
      rfl) suffix439
  | decide +kernel

theorem ok_root_7_9_6_b3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.l.l.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.r T3_7.l.l T4_9.r.l T5_6.r.l suffix439 = some suffix440 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.l.l.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.r T3_7.l.l T4_9.r.l T5_6.r.l ([3539730608771571998] ++ tail) = some tail from by
      intro tail
      rfl) suffix440
  | decide +kernel

theorem ok_root_7_9_6_b3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.l.l.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.r T3_7.l.l T4_9.r.l T5_6.r.r suffix440 = some suffix441 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.l.l.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.r T3_7.l.l T4_9.r.l T5_6.r.r ([3174894671942746782] ++ tail) = some tail from by
      intro tail
      rfl) suffix441
  | decide +kernel

theorem ok_root_7_9_6_b3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.l.l.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.r T3_7.l.l T4_9.r.r T5_6.r.l suffix441 = some suffix442 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.l.l.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.r T3_7.l.l T4_9.r.r T5_6.r.l ([3521813070481907798] ++ tail) = some tail from by
      intro tail
      rfl) suffix442
  | decide +kernel

theorem ok_root_7_9_6_b3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.l.l.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.r T3_7.l.l T4_9.r.r T5_6.r.r suffix442 = some suffix443 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.l.l.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.r T3_7.l.l T4_9.r.r T5_6.r.r ([3093970693523341782] ++ tail) = some tail from by
      intro tail
      rfl) suffix443
  | decide +kernel

theorem ok_root_7_9_6_b3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.l.r.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.r T3_7.l.r T4_9.r.l T5_6.r.l suffix443 = some suffix470 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.l.r.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.r T3_7.l.r T4_9.r.l T5_6.r.l ([0, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 1203, 487, 487, 487, 487, 487, 487, 487, 487, 487] ++ tail) = some tail from by
      intro tail
      rfl) suffix470
  | decide +kernel

theorem ok_root_7_9_6_b3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.l.r.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.r T3_7.l.r T4_9.r.l T5_6.r.r suffix470 = some suffix500 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.l.r.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.r T3_7.l.r T4_9.r.l T5_6.r.r ([0, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 1203, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487] ++ tail) = some tail from by
      intro tail
      rfl) suffix500
  | decide +kernel

theorem ok_root_7_9_6_b3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.l.r.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.r T3_7.l.r T4_9.r.r T5_6.r.l suffix500 = some suffix533 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.l.r.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.r T3_7.l.r T4_9.r.r T5_6.r.l ([0, 487, 487, 151, 151, 487, 487, 139, 151, 487, 487, 151, 151, 487, 487, 151, 151, 487, 487, 151, 151, 487, 487, 151, 151, 487, 487, 151, 151, 487, 487, 151, 151] ++ tail) = some tail from by
      intro tail
      rfl) suffix533
  | decide +kernel

theorem ok_root_7_9_6_b3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.l.r.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.r T3_7.l.r T4_9.r.r T5_6.r.r suffix533 = some suffix566 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.l.r.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.r T3_7.l.r T4_9.r.r T5_6.r.r ([0, 487, 487, 151, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487] ++ tail) = some tail from by
      intro tail
      rfl) suffix566
  | decide +kernel

theorem ok_root_7_9_6_b3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.l.l.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.l T3_7.l.l T4_9.r.l T5_6.r.l suffix566 = some suffix567 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.l.l.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.l T3_7.l.l T4_9.r.l T5_6.r.l ([2967535781825015814] ++ tail) = some tail from by
      intro tail
      rfl) suffix567
  | decide +kernel

theorem ok_root_7_9_6_b3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.l.l.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.l T3_7.l.l T4_9.r.l T5_6.r.r suffix567 = some suffix568 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.l.l.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.l T3_7.l.l T4_9.r.l T5_6.r.r ([2706660885303685214] ++ tail) = some tail from by
      intro tail
      rfl) suffix568
  | decide +kernel

theorem ok_root_7_9_6_b3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.l.l.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.l T3_7.l.l T4_9.r.r T5_6.r.l suffix568 = some suffix569 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.l.l.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.l T3_7.l.l T4_9.r.r T5_6.r.l ([2814343103294447622] ++ tail) = some tail from by
      intro tail
      rfl) suffix569
  | decide +kernel

theorem ok_root_7_9_6_b3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.l.l.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.l T3_7.l.l T4_9.r.r T5_6.r.r suffix569 = some suffix570 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.l.l.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.l T3_7.l.l T4_9.r.r T5_6.r.r ([2499495405750317062] ++ tail) = some tail from by
      intro tail
      rfl) suffix570
  | decide +kernel

theorem ok_root_7_9_6_b3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.l.r.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.l T3_7.l.r T4_9.r.l T5_6.r.l suffix570 = some suffix599 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.l.r.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.l T3_7.l.r T4_9.r.l T5_6.r.l ([0, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 487, 1203, 1203, 1203, 1203, 5, 1, 5, 1203, 2373280086971920390, 1203, 2643610791327150230, 2877719133580713990, 2616589227972972662, 1203, 4526581651412443142, 1203] ++ tail) = some tail from by
      intro tail
      rfl) suffix599
  | decide +kernel

theorem ok_root_7_9_6_b3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.l.r.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.l T3_7.l.r T4_9.r.l T5_6.r.r suffix599 = some suffix622 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.l.r.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.l T3_7.l.r T4_9.r.l T5_6.r.r ([0, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 487, 1203, 1203, 1203, 1203, 1203, 5, 1203, 5, 1203, 1203, 1203, 1203, 1203, 1203] ++ tail) = some tail from by
      intro tail
      rfl) suffix622
  | decide +kernel

theorem ok_root_7_9_6_b3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.l.r.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.l T3_7.l.r T4_9.r.r T5_6.r.l suffix622 = some suffix655 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.l.r.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.l T3_7.l.r T4_9.r.r T5_6.r.l ([0, 2580560310862680182, 1203, 1, 2274315295801012470, 1203, 1203, 139, 1203, 487, 487, 487, 487, 1203, 487, 1203, 487, 1, 2274315347315519654, 1, 1507, 3297798028525350918, 1203, 1, 1841969353906311310, 1, 2580560456774135886, 1507, 1507, 3855989729043922950, 1203, 3284415382851584006, 1203] ++ tail) = some tail from by
      intro tail
      rfl) suffix655
  | decide +kernel

theorem ok_root_7_9_6_b3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.l.r.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.l T3_7.l.r T4_9.r.r T5_6.r.r suffix655 = some suffix687 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.l.r.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.l T3_7.l.r T4_9.r.r T5_6.r.r ([0, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 487, 487, 487, 487, 487, 487, 487, 487, 5, 1923034327398609222, 5, 1203, 1203, 1203, 1203, 1203, 1203, 487, 1859983932506386902, 1203, 1203, 1203, 1203] ++ tail) = some tail from by
      intro tail
      rfl) suffix687
  | decide +kernel

theorem ok_root_7_9_6_b3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.l.l.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.r T3_7.l.l T4_9.r.l T5_6.r.l suffix687 = some suffix688 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.l.l.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.r T3_7.l.l T4_9.r.l T5_6.r.l ([3381876155575099398] ++ tail) = some tail from by
      intro tail
      rfl) suffix688
  | decide +kernel

theorem ok_root_7_9_6_b3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.l.l.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.r T3_7.l.l T4_9.r.l T5_6.r.r suffix688 = some suffix689 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.l.l.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.r T3_7.l.l T4_9.r.l T5_6.r.r ([3084840537869627614] ++ tail) = some tail from by
      intro tail
      rfl) suffix689
  | decide +kernel

theorem ok_root_7_9_6_b3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.l.l.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.r T3_7.l.l T4_9.r.r T5_6.r.l suffix689 = some suffix690 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.l.l.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.r T3_7.l.l T4_9.r.r T5_6.r.l ([3228674655215239174] ++ tail) = some tail from by
      intro tail
      rfl) suffix690
  | decide +kernel

theorem ok_root_7_9_6_b3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.l.l.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.r T3_7.l.l T4_9.r.r T5_6.r.r suffix690 = some suffix691 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.l.l.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.r T3_7.l.l T4_9.r.r T5_6.r.r ([2949855797547470862] ++ tail) = some tail from by
      intro tail
      rfl) suffix691
  | decide +kernel

theorem ok_root_7_9_6_b3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.l.r.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.r T3_7.l.r T4_9.r.l T5_6.r.l suffix691 = some suffix713 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.l.r.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.r T3_7.l.r T4_9.r.l T5_6.r.l ([0, 3418213082011525126, 487, 487, 487, 1203, 1203, 487, 487, 487, 487, 487, 487, 487, 3048935212796559390, 3264905976987574278, 487, 1203, 4607769984820732370, 1203, 487, 487] ++ tail) = some tail from by
      intro tail
      rfl) suffix713
  | decide +kernel

theorem ok_root_7_9_6_b3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.l.r.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.r T3_7.l.r T4_9.r.l T5_6.r.r suffix713 = some suffix746 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.l.r.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.r T3_7.l.r T4_9.r.l T5_6.r.r ([0, 487, 1203, 487, 487, 1203, 1203, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 2679639648307835142, 5, 487, 487, 1203, 1203, 487, 1203, 3130000083214008462, 2688646881762898334, 487, 487, 1203, 1203, 487, 487] ++ tail) = some tail from by
      intro tail
      rfl) suffix746
  | decide +kernel

theorem ok_root_7_9_6_b3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.l.r.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.r T3_7.l.r T4_9.r.r T5_6.r.l suffix746 = some suffix779 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.l.r.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.r T3_7.l.r T4_9.r.r T5_6.r.l ([0, 487, 487, 151, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 4499701521213169670, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487] ++ tail) = some tail from by
      intro tail
      rfl) suffix779
  | decide +kernel

theorem ok_root_7_9_6_b3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.l.r.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.r T3_7.l.r T4_9.r.r T5_6.r.r suffix779 = some suffix812 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.l.r.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.r T3_7.l.r T4_9.r.r T5_6.r.r ([0, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487] ++ tail) = some tail from by
      intro tail
      rfl) suffix812
  | decide +kernel

theorem ok_root_7_9_6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_7.l.v).add T4_9.r.v).add T5_6.r.v) T1_1.l T2_8.l T3_7.l T4_9.r T5_6.r suffix308 = some suffix812 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_8.l T3_7.l T4_9.r T5_6.r suffix309 = some suffix812
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix566)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix439)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix313)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix311)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix310)
            · exact ok_root_7_9_6_b3_b0
            · exact ok_root_7_9_6_b3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix312)
            · exact ok_root_7_9_6_b3_b2
            · exact ok_root_7_9_6_b3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix373)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix346)
            · exact ok_root_7_9_6_b3_b4
            · exact ok_root_7_9_6_b3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix406)
            · exact ok_root_7_9_6_b3_b6
            · exact ok_root_7_9_6_b3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix443)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix441)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix440)
            · exact ok_root_7_9_6_b3_b8
            · exact ok_root_7_9_6_b3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix442)
            · exact ok_root_7_9_6_b3_b10
            · exact ok_root_7_9_6_b3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix500)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix470)
            · exact ok_root_7_9_6_b3_b12
            · exact ok_root_7_9_6_b3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix533)
            · exact ok_root_7_9_6_b3_b14
            · exact ok_root_7_9_6_b3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix687)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix570)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix568)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix567)
            · exact ok_root_7_9_6_b3_b16
            · exact ok_root_7_9_6_b3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix569)
            · exact ok_root_7_9_6_b3_b18
            · exact ok_root_7_9_6_b3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix622)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix599)
            · exact ok_root_7_9_6_b3_b20
            · exact ok_root_7_9_6_b3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix655)
            · exact ok_root_7_9_6_b3_b22
            · exact ok_root_7_9_6_b3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix691)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix689)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix688)
            · exact ok_root_7_9_6_b3_b24
            · exact ok_root_7_9_6_b3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix690)
            · exact ok_root_7_9_6_b3_b26
            · exact ok_root_7_9_6_b3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix746)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix713)
            · exact ok_root_7_9_6_b3_b28
            · exact ok_root_7_9_6_b3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix779)
            · exact ok_root_7_9_6_b3_b30
            · exact ok_root_7_9_6_b3_b31

theorem ok_root_7_9_6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_7.r.v).add T4_9.l.v).add T5_6.l.v) T1_1.l T2_8.l T3_7.r T4_9.l T5_6.l suffix812 = some suffix814 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_7.r.v).add T4_9.l.v).add T5_6.l.v) T1_1.l T2_8.l T3_7.r T4_9.l T5_6.l ([0, 4608740192670147746] ++ tail) = some tail from by
      intro tail
      rfl) suffix814
  | decide +kernel

theorem ok_root_7_9_6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_7.r.v).add T4_9.l.v).add T5_6.r.v) T1_1.l T2_8.l T3_7.r T4_9.l T5_6.r suffix814 = some suffix819 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_7.r.v).add T4_9.l.v).add T5_6.r.v) T1_1.l T2_8.l T3_7.r T4_9.l T5_6.r ([0, 3460857990363764634, 3269662119250884338, 2352163242169465178, 3107488921109642010] ++ tail) = some tail from by
      intro tail
      rfl) suffix819
  | decide +kernel

theorem ok_root_7_9_6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_7.r.v).add T4_9.r.v).add T5_6.l.v) T1_1.l T2_8.l T3_7.r T4_9.r T5_6.l suffix819 = some suffix938 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_7.r.v).add T4_9.r.v).add T5_6.l.v) T1_1.l T2_8.l T3_7.r T4_9.r T5_6.l ([0, 4609172889073697230, 0, 4608762586952090574, 1203, 1203, 1203, 1203, 4608450549118378658, 1203, 1203, 1203, 1203, 4609612960079536214, 0, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 2990396014447135682, 4608349343321719790, 4608278291883513074, 0, 4473476734695511498, 0, 1203, 139, 139, 139, 139, 139, 4194904553935607434, 139, 21, 1203, 139, 139, 1203, 139, 139, 21, 4149578415608960674, 139, 0, 139, 21, 139, 139, 4075764323223392598, 3806613853570007046, 0, 1, 4346898702228647942, 139, 139, 139, 139, 139, 4609429757510668478, 4608059569764688234, 139, 139, 4607905286272234198, 139, 139, 1, 1, 139, 3897332753193771014, 3873925040872017926, 4607413048878817598, 139, 2540036687247985346, 4607438733676167722, 4608015962294330530, 0, 4590570968774087882, 4257533251851130154, 139, 4608002442286662690, 139, 4113065953967740714, 4095209902262195914, 3431750886215498634, 4238696487783224690, 4140026314164089978, 4607606944661025506, 4607475218500460874, 4040784222934275834, 3161534745431956362, 4607747398957741246] ++ tail) = some tail from by
      intro tail
      rfl) suffix938
  | decide +kernel

theorem ok_root_7_9_6_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.l T3_7.r.l T4_9.r.l T5_6.r.l suffix939 = some suffix964 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.l T3_7.r.l T4_9.r.l T5_6.r.l ([0, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203] ++ tail) = some tail from by
      intro tail
      rfl) suffix964
  | decide +kernel

theorem ok_root_7_9_6_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.l T3_7.r.l T4_9.r.l T5_6.r.r suffix964 = some suffix978 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.l T3_7.r.l T4_9.r.l T5_6.r.r ([0, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203] ++ tail) = some tail from by
      intro tail
      rfl) suffix978
  | decide +kernel

theorem ok_root_7_9_6_b7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.l T3_7.r.l T4_9.r.r T5_6.r.l suffix978 = some suffix1011 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.l T3_7.r.l T4_9.r.r T5_6.r.l ([0, 139, 1203, 139, 139, 139, 139, 139, 139, 139, 1203, 139, 139, 139, 1203, 139, 139, 139, 1203, 139, 139, 139, 1203, 139, 139, 139, 1203, 139, 139, 139, 1203, 139, 139] ++ tail) = some tail from by
      intro tail
      rfl) suffix1011
  | decide +kernel

theorem ok_root_7_9_6_b7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.l T3_7.r.l T4_9.r.r T5_6.r.r suffix1011 = some suffix1042 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.l T3_7.r.l T4_9.r.r T5_6.r.r ([0, 1203, 1203, 1203, 1203, 1203, 139, 1203, 1203, 1203, 1203, 1203, 1203, 139, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 139, 1203, 1203, 1203, 487, 1203, 1203, 1203, 139, 1203] ++ tail) = some tail from by
      intro tail
      rfl) suffix1042
  | decide +kernel

theorem ok_root_7_9_6_b7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.l T3_7.r.r T4_9.r.l T5_6.r.l suffix1042 = some suffix1043 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.l T3_7.r.r T4_9.r.l T5_6.r.l ([2693157301168557438] ++ tail) = some tail from by
      intro tail
      rfl) suffix1043
  | decide +kernel

theorem ok_root_7_9_6_b7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.l T3_7.r.r T4_9.r.l T5_6.r.r suffix1043 = some suffix1044 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.l T3_7.r.r T4_9.r.l T5_6.r.r ([2234722206815653118] ++ tail) = some tail from by
      intro tail
      rfl) suffix1044
  | decide +kernel

theorem ok_root_7_9_6_b7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.l T3_7.r.r T4_9.r.r T5_6.r.l suffix1044 = some suffix1065 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.l T3_7.r.r T4_9.r.r T5_6.r.l ([0, 139, 1203, 139, 139, 139, 1203, 139, 139, 139, 139, 139, 1203, 139, 139, 139, 1203, 139, 139, 139, 139] ++ tail) = some tail from by
      intro tail
      rfl) suffix1065
  | decide +kernel

theorem ok_root_7_9_6_b7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.l T3_7.r.r T4_9.r.r T5_6.r.r suffix1065 = some suffix1066 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.l T3_7.r.r T4_9.r.r T5_6.r.r ([1946447850425281910] ++ tail) = some tail from by
      intro tail
      rfl) suffix1066
  | decide +kernel

theorem ok_root_7_9_6_b7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.r T3_7.r.l T4_9.r.l T5_6.r.l suffix1066 = some suffix1081 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.r T3_7.r.l T4_9.r.l T5_6.r.l ([0, 1203, 1203, 487, 1203, 1203, 487, 1203, 1203, 1203, 487, 1203, 1203, 487, 1203] ++ tail) = some tail from by
      intro tail
      rfl) suffix1081
  | decide +kernel

theorem ok_root_7_9_6_b7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.r T3_7.r.l T4_9.r.l T5_6.r.r suffix1081 = some suffix1102 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.r T3_7.r.l T4_9.r.l T5_6.r.r ([0, 1203, 487, 1203, 1203, 1203, 487, 487, 1203, 1203, 1203, 1203, 487, 487, 1203, 1203, 1203, 487, 487, 1203, 1203] ++ tail) = some tail from by
      intro tail
      rfl) suffix1102
  | decide +kernel

theorem ok_root_7_9_6_b7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.r T3_7.r.l T4_9.r.r T5_6.r.l suffix1102 = some suffix1135 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.r T3_7.r.l T4_9.r.r T5_6.r.l ([0, 487, 487, 139, 139, 1203, 1203, 139, 139, 487, 487, 487, 487, 1203, 487, 139, 487, 487, 487, 139, 139, 1203, 1203, 139, 139, 487, 487, 487, 487, 1203, 487, 139, 487] ++ tail) = some tail from by
      intro tail
      rfl) suffix1135
  | decide +kernel

theorem ok_root_7_9_6_b7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.r T3_7.r.l T4_9.r.r T5_6.r.r suffix1135 = some suffix1168 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.r T3_7.r.l T4_9.r.r T5_6.r.r ([0, 487, 487, 487, 487, 1203, 1203, 1203, 1203, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 1203, 1203, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487] ++ tail) = some tail from by
      intro tail
      rfl) suffix1168
  | decide +kernel

theorem ok_root_7_9_6_b7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.r T3_7.r.r T4_9.r.l T5_6.r.l suffix1168 = some suffix1169 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.r T3_7.r.r T4_9.r.l T5_6.r.l ([2972381839116266694] ++ tail) = some tail from by
      intro tail
      rfl) suffix1169
  | decide +kernel

theorem ok_root_7_9_6_b7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.r T3_7.r.r T4_9.r.l T5_6.r.r suffix1169 = some suffix1170 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.r T3_7.r.r T4_9.r.l T5_6.r.r ([2684150410924666478] ++ tail) = some tail from by
      intro tail
      rfl) suffix1170
  | decide +kernel

theorem ok_root_7_9_6_b7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.r T3_7.r.r T4_9.r.r T5_6.r.l suffix1170 = some suffix1194 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.r T3_7.r.r T4_9.r.r T5_6.r.l ([0, 1203, 1203, 139, 139, 139, 139, 1203, 139, 1203, 1203, 1203, 1203, 139, 139, 1203, 139, 139, 1203, 1203, 139, 139, 139, 1203] ++ tail) = some tail from by
      intro tail
      rfl) suffix1194
  | decide +kernel

theorem ok_root_7_9_6_b7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.r T3_7.r.r T4_9.r.r T5_6.r.r suffix1194 = some suffix1220 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.r T3_7.r.r T4_9.r.r T5_6.r.r ([0, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 139, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203] ++ tail) = some tail from by
      intro tail
      rfl) suffix1220
  | decide +kernel

theorem ok_root_7_9_6_b7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.l T3_7.r.l T4_9.r.l T5_6.r.l suffix1220 = some suffix1241 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.l T3_7.r.l T4_9.r.l T5_6.r.l ([0, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 4134719221416325358, 1203, 1203, 1203, 1203, 1203, 1203, 1203] ++ tail) = some tail from by
      intro tail
      rfl) suffix1241
  | decide +kernel

theorem ok_root_7_9_6_b7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.l T3_7.r.l T4_9.r.l T5_6.r.r suffix1241 = some suffix1258 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.l T3_7.r.l T4_9.r.l T5_6.r.r ([0, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203] ++ tail) = some tail from by
      intro tail
      rfl) suffix1258
  | decide +kernel

theorem ok_root_7_9_6_b7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.l T3_7.r.l T4_9.r.r T5_6.r.l suffix1258 = some suffix1291 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.l T3_7.r.l T4_9.r.r T5_6.r.l ([0, 1203, 1203, 139, 139, 1203, 1203, 139, 139, 1203, 1203, 139, 139, 1203, 1203, 139, 139, 3680088936324902918, 1203, 3099529445501296646, 1203, 4156836556063023110, 1203, 139, 1203, 1203, 1203, 3680203959826546694, 1203, 1203, 1203, 139, 1203] ++ tail) = some tail from by
      intro tail
      rfl) suffix1291
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay01_08
