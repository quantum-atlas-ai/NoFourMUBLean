import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell10_01.Part006

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay10_01
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_10_3_4_b25_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_10.r.r T2_1.r.r T3_10.l.r T4_3.l.l T5_4.r.r suffix9037 = some suffix9070 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_10.r.r T2_1.r.r T3_10.l.r T4_3.l.l T5_4.r.r ([0, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 2729188756619451218, 203, 203, 203, 203, 203, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix9070
  | decide +kernel

theorem ok_root_10_3_4_b25_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_10.r.r T2_1.r.r T3_10.l.r T4_3.l.r T5_4.r.l suffix9070 = some suffix9103 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_10.r.r T2_1.r.r T3_10.l.r T4_3.l.r T5_4.r.l ([0, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix9103
  | decide +kernel

theorem ok_root_10_3_4_b25_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_10.r.r T2_1.r.r T3_10.l.r T4_3.l.r T5_4.r.r suffix9103 = some suffix9136 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_10.r.r T2_1.r.r T3_10.l.r T4_3.l.r T5_4.r.r ([0, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix9136
  | decide +kernel

theorem ok_root_10_3_4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.r.v).add T3_10.l.v).add T4_3.l.v).add T5_4.r.v) T1_10.r T2_1.r T3_10.l T4_3.l T5_4.r suffix8190 = some suffix9136 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_1.r T3_10.l T4_3.l T5_4.r suffix8191 = some suffix9136
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8620)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8433)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8301)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8244)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8224)
            · exact ok_root_10_3_4_b25_b0
            · exact ok_root_10_3_4_b25_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8277)
            · exact ok_root_10_3_4_b25_b2
            · exact ok_root_10_3_4_b25_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8367)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8334)
            · exact ok_root_10_3_4_b25_b4
            · exact ok_root_10_3_4_b25_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8400)
            · exact ok_root_10_3_4_b25_b6
            · exact ok_root_10_3_4_b25_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8502)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8472)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8462)
            · exact ok_root_10_3_4_b25_b8
            · exact ok_root_10_3_4_b25_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8501)
            · exact ok_root_10_3_4_b25_b10
            · exact ok_root_10_3_4_b25_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8559)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8535)
            · exact ok_root_10_3_4_b25_b12
            · exact ok_root_10_3_4_b25_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8592)
            · exact ok_root_10_3_4_b25_b14
            · exact ok_root_10_3_4_b25_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8884)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8752)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8686)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8653)
            · exact ok_root_10_3_4_b25_b16
            · exact ok_root_10_3_4_b25_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8719)
            · exact ok_root_10_3_4_b25_b18
            · exact ok_root_10_3_4_b25_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8818)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8785)
            · exact ok_root_10_3_4_b25_b20
            · exact ok_root_10_3_4_b25_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8851)
            · exact ok_root_10_3_4_b25_b22
            · exact ok_root_10_3_4_b25_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9004)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8940)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8917)
            · exact ok_root_10_3_4_b25_b24
            · exact ok_root_10_3_4_b25_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8973)
            · exact ok_root_10_3_4_b25_b26
            · exact ok_root_10_3_4_b25_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9070)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9037)
            · exact ok_root_10_3_4_b25_b28
            · exact ok_root_10_3_4_b25_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9103)
            · exact ok_root_10_3_4_b25_b30
            · exact ok_root_10_3_4_b25_b31

theorem ok_root_10_3_4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.r.v).add T3_10.l.v).add T4_3.r.v).add T5_4.l.v) T1_10.r T2_1.r T3_10.l T4_3.r T5_4.l suffix9136 = some suffix9309 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.r.v).add T3_10.l.v).add T4_3.r.v).add T5_4.l.v) T1_10.r T2_1.r T3_10.l T4_3.r T5_4.l ([0, 4385331161644389938, 4457463745811477546, 3408528308589561578, 3327586823808247058, 4367334407246189954, 4610762295746794182, 3485494268562458074, 3319098783020204862, 3382069841167868550, 4213666327459534850, 0, 4384539874946979154, 4438600722791011538, 4610124690940310406, 4610256511892001842, 203, 4547615049224975126, 4583696700111532622, 931, 931, 4565009444047426578, 4610098268410524526, 931, 203, 4610639107369251550, 4610691926893924886, 4150027050259846802, 979, 21, 4393582292925158658, 979, 979, 4610282865802916954, 4610300500980650942, 4132003804210009738, 931, 4312464602941101442, 4375541454706054394, 931, 931, 4592206860450272338, 4610256503469839262, 4610682692596757578, 3827371612329367754, 0, 4043483934188606438, 203, 3800456456740135774, 3809525297365582486, 2985778929662731370, 203, 3003810971897955270, 2958854200591106814, 931, 203, 3899606111775630046, 3890669349984641542, 203, 203, 2985884551532110686, 203, 979, 203, 4088563816438125566, 4097623878150423326, 1175, 203, 3066931503497012330, 2985884353988862894, 931, 203, 4232740706013967230, 4223803952812937862, 3638904582250257418, 203, 3039927523797648410, 2922833976528126822, 3548429927589922058, 4024479873253775242, 0, 931, 931, 4519938194833150994, 931, 931, 203, 931, 931, 931, 931, 931, 931, 931, 931, 931, 931, 931, 4276418153711408506, 931, 931, 931, 931, 931, 931, 931, 931, 931, 931, 931, 931, 931, 4457414946837239250, 4610726724978742118, 0, 4430793725480072298, 931, 4052719788912268062, 3247058188463006954, 3075956544129475666, 17, 17, 931, 17, 931, 17, 4367114316126623298, 931, 4448904820883362766, 3566787244877710930, 3328157942881559978, 3175035572773176434, 5, 931, 4611043366837318502, 3737985818175682018, 931, 17, 0, 931, 203, 931, 931, 931, 203, 2949855771818812182, 203, 931, 203, 931, 931, 931, 203, 931, 931, 931, 203, 931, 931, 931, 203, 931, 931, 931, 931, 931, 931, 931, 203, 931, 931, 3791888130128406010, 3584863405134726014] ++ tail) = some tail from by
      intro tail
      rfl) suffix9309
  | decide +kernel

theorem ok_root_10_3_4_b27_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_10.r.l T2_1.r.l T3_10.l.l T4_3.r.l T5_4.r.l suffix9310 = some suffix9311 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_10.r.l T2_1.r.l T3_10.l.l T4_3.r.l T5_4.r.l ([4583705607873876278] ++ tail) = some tail from by
      intro tail
      rfl) suffix9311
  | decide +kernel

theorem ok_root_10_3_4_b27_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_10.r.l T2_1.r.l T3_10.l.l T4_3.r.l T5_4.r.r suffix9311 = some suffix9312 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_10.r.l T2_1.r.l T3_10.l.l T4_3.r.l T5_4.r.r ([4043049043626295302] ++ tail) = some tail from by
      intro tail
      rfl) suffix9312
  | decide +kernel

theorem ok_root_10_3_4_b27_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_10.r.l T2_1.r.l T3_10.l.l T4_3.r.r T5_4.r.l suffix9312 = some suffix9312 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_10.r.l T2_1.r.l T3_10.l.l T4_3.r.r T5_4.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9312
  | decide +kernel

theorem ok_root_10_3_4_b27_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_10.r.l T2_1.r.l T3_10.l.l T4_3.r.r T5_4.r.r suffix9312 = some suffix9312 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_10.r.l T2_1.r.l T3_10.l.l T4_3.r.r T5_4.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9312
  | decide +kernel

theorem ok_root_10_3_4_b27_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_10.r.l T2_1.r.l T3_10.l.r T4_3.r.l T5_4.r.l suffix9312 = some suffix9313 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_10.r.l T2_1.r.l T3_10.l.r T4_3.r.l T5_4.r.l ([3237699798322799198] ++ tail) = some tail from by
      intro tail
      rfl) suffix9313
  | decide +kernel

theorem ok_root_10_3_4_b27_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_10.r.l T2_1.r.l T3_10.l.r T4_3.r.l T5_4.r.r suffix9313 = some suffix9314 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_10.r.l T2_1.r.l T3_10.l.r T4_3.r.l T5_4.r.r ([2967369583551913990] ++ tail) = some tail from by
      intro tail
      rfl) suffix9314
  | decide +kernel

theorem ok_root_10_3_4_b27_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_10.r.l T2_1.r.l T3_10.l.r T4_3.r.r T5_4.r.l suffix9314 = some suffix9315 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_10.r.l T2_1.r.l T3_10.l.r T4_3.r.r T5_4.r.l ([3300811611138507190] ++ tail) = some tail from by
      intro tail
      rfl) suffix9315
  | decide +kernel

theorem ok_root_10_3_4_b27_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_10.r.l T2_1.r.l T3_10.l.r T4_3.r.r T5_4.r.r suffix9315 = some suffix9316 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_10.r.l T2_1.r.l T3_10.l.r T4_3.r.r T5_4.r.r ([3084498152094023686] ++ tail) = some tail from by
      intro tail
      rfl) suffix9316
  | decide +kernel

theorem ok_root_10_3_4_b27_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_10.r.l T2_1.r.r T3_10.l.l T4_3.r.l T5_4.r.l suffix9316 = some suffix9317 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_10.r.l T2_1.r.r T3_10.l.l T4_3.r.l T5_4.r.l ([4439669602284744710] ++ tail) = some tail from by
      intro tail
      rfl) suffix9317
  | decide +kernel

theorem ok_root_10_3_4_b27_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_10.r.l T2_1.r.r T3_10.l.l T4_3.r.l T5_4.r.r suffix9317 = some suffix9318 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_10.r.l T2_1.r.r T3_10.l.l T4_3.r.l T5_4.r.r ([3682716870149234694] ++ tail) = some tail from by
      intro tail
      rfl) suffix9318
  | decide +kernel

theorem ok_root_10_3_4_b27_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_10.r.l T2_1.r.r T3_10.l.l T4_3.r.r T5_4.r.l suffix9318 = some suffix9318 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_10.r.l T2_1.r.r T3_10.l.l T4_3.r.r T5_4.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9318
  | decide +kernel

theorem ok_root_10_3_4_b27_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_10.r.l T2_1.r.r T3_10.l.l T4_3.r.r T5_4.r.r suffix9318 = some suffix9318 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_10.r.l T2_1.r.r T3_10.l.l T4_3.r.r T5_4.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9318
  | decide +kernel

theorem ok_root_10_3_4_b27_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_10.r.l T2_1.r.r T3_10.l.r T4_3.r.l T5_4.r.l suffix9318 = some suffix9319 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_10.r.l T2_1.r.r T3_10.l.r T4_3.r.l T5_4.r.l ([3021914173419454518] ++ tail) = some tail from by
      intro tail
      rfl) suffix9319
  | decide +kernel

theorem ok_root_10_3_4_b27_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_10.r.l T2_1.r.r T3_10.l.r T4_3.r.l T5_4.r.r suffix9319 = some suffix9320 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_10.r.l T2_1.r.r T3_10.l.r T4_3.r.l T5_4.r.r ([2561913538916966406] ++ tail) = some tail from by
      intro tail
      rfl) suffix9320
  | decide +kernel

theorem ok_root_10_3_4_b27_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_10.r.l T2_1.r.r T3_10.l.r T4_3.r.r T5_4.r.l suffix9320 = some suffix9321 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_10.r.l T2_1.r.r T3_10.l.r T4_3.r.r T5_4.r.l ([3174957172557987846] ++ tail) = some tail from by
      intro tail
      rfl) suffix9321
  | decide +kernel

theorem ok_root_10_3_4_b27_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_10.r.l T2_1.r.r T3_10.l.r T4_3.r.r T5_4.r.r suffix9321 = some suffix9322 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_10.r.l T2_1.r.r T3_10.l.r T4_3.r.r T5_4.r.r ([2796126944501514246] ++ tail) = some tail from by
      intro tail
      rfl) suffix9322
  | decide +kernel

theorem ok_root_10_3_4_b27_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_10.r.r T2_1.r.l T3_10.l.l T4_3.r.l T5_4.r.l suffix9322 = some suffix9355 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_10.r.r T2_1.r.l T3_10.l.l T4_3.r.l T5_4.r.l ([0, 4510684773819094090, 295, 4610159883927573238, 4610203873016255070, 203, 203, 4610771134571884926, 295, 931, 203, 4610151062165394134, 4610203838748783150, 203, 203, 4610744737837060422, 203, 979, 295, 4465666352543175794, 295, 203, 203, 4610318136158393102, 295, 931, 295, 4447643106493338714, 295, 203, 203, 4610291730816856798, 295] ++ tail) = some tail from by
      intro tail
      rfl) suffix9355
  | decide +kernel

theorem ok_root_10_3_4_b27_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_10.r.r T2_1.r.l T3_10.l.l T4_3.r.l T5_4.r.r suffix9355 = some suffix9386 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_10.r.r T2_1.r.l T3_10.l.l T4_3.r.l T5_4.r.r ([0, 295, 295, 295, 203, 203, 295, 295, 295, 295, 295, 203, 203, 203, 295, 295, 295, 295, 295, 203, 295, 295, 295, 295, 295, 295, 295, 203, 203, 295, 295] ++ tail) = some tail from by
      intro tail
      rfl) suffix9386
  | decide +kernel

theorem ok_root_10_3_4_b27_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_10.r.r T2_1.r.l T3_10.l.l T4_3.r.r T5_4.r.l suffix9386 = some suffix9387 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_10.r.r T2_1.r.l T3_10.l.l T4_3.r.r T5_4.r.l ([4610762063735329142] ++ tail) = some tail from by
      intro tail
      rfl) suffix9387
  | decide +kernel

theorem ok_root_10_3_4_b27_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_10.r.r T2_1.r.l T3_10.l.l T4_3.r.r T5_4.r.r suffix9387 = some suffix9388 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_10.r.r T2_1.r.l T3_10.l.l T4_3.r.r T5_4.r.r ([4088128771374497798] ++ tail) = some tail from by
      intro tail
      rfl) suffix9388
  | decide +kernel

theorem ok_root_10_3_4_b27_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_10.r.r T2_1.r.l T3_10.l.r T4_3.r.l T5_4.r.l suffix9388 = some suffix9421 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_10.r.r T2_1.r.l T3_10.l.r T4_3.r.l T5_4.r.l ([0, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 979, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix9421
  | decide +kernel

theorem ok_root_10_3_4_b27_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_10.r.r T2_1.r.l T3_10.l.r T4_3.r.l T5_4.r.r suffix9421 = some suffix9454 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_10.r.r T2_1.r.l T3_10.l.r T4_3.r.l T5_4.r.r ([0, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 295, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix9454
  | decide +kernel

theorem ok_root_10_3_4_b27_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_10.r.r T2_1.r.l T3_10.l.r T4_3.r.r T5_4.r.l suffix9454 = some suffix9455 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_10.r.r T2_1.r.l T3_10.l.r T4_3.r.r T5_4.r.l ([3503631649166549486] ++ tail) = some tail from by
      intro tail
      rfl) suffix9455
  | decide +kernel

theorem ok_root_10_3_4_b27_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_10.r.r T2_1.r.l T3_10.l.r T4_3.r.r T5_4.r.r suffix9455 = some suffix9456 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_10.r.r T2_1.r.l T3_10.l.r T4_3.r.r T5_4.r.r ([3147530731537416198] ++ tail) = some tail from by
      intro tail
      rfl) suffix9456
  | decide +kernel

theorem ok_root_10_3_4_b27_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_10.r.r T2_1.r.r T3_10.l.l T4_3.r.l T5_4.r.l suffix9456 = some suffix9489 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_10.r.r T2_1.r.r T3_10.l.l T4_3.r.l T5_4.r.l ([0, 931, 931, 931, 4610212617754194414, 203, 203, 931, 203, 931, 931, 931, 931, 203, 203, 931, 931, 931, 295, 931, 931, 203, 203, 931, 295, 931, 931, 931, 931, 931, 203, 931, 931] ++ tail) = some tail from by
      intro tail
      rfl) suffix9489
  | decide +kernel

theorem ok_root_10_3_4_b27_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_10.r.r T2_1.r.r T3_10.l.l T4_3.r.l T5_4.r.r suffix9489 = some suffix9514 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_10.r.r T2_1.r.r T3_10.l.l T4_3.r.l T5_4.r.r ([0, 295, 295, 203, 203, 203, 295, 931, 203, 203, 931, 295, 295, 295, 203, 203, 295, 295, 295, 295, 931, 203, 203, 295, 295] ++ tail) = some tail from by
      intro tail
      rfl) suffix9514
  | decide +kernel

theorem ok_root_10_3_4_b27_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_10.r.r T2_1.r.r T3_10.l.l T4_3.r.r T5_4.r.l suffix9514 = some suffix9515 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_10.r.r T2_1.r.r T3_10.l.l T4_3.r.r T5_4.r.l ([4610885295280746526] ++ tail) = some tail from by
      intro tail
      rfl) suffix9515
  | decide +kernel

theorem ok_root_10_3_4_b27_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_10.r.r T2_1.r.r T3_10.l.l T4_3.r.r T5_4.r.r suffix9515 = some suffix9516 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_10.r.r T2_1.r.r T3_10.l.l T4_3.r.r T5_4.r.r ([3772832628463747078] ++ tail) = some tail from by
      intro tail
      rfl) suffix9516
  | decide +kernel

theorem ok_root_10_3_4_b27_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_10.r.r T2_1.r.r T3_10.l.r T4_3.r.l T5_4.r.l suffix9516 = some suffix9549 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_10.r.r T2_1.r.r T3_10.l.r T4_3.r.l T5_4.r.l ([0, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 931, 203, 203, 203, 203, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix9549
  | decide +kernel

theorem ok_root_10_3_4_b27_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_10.r.r T2_1.r.r T3_10.l.r T4_3.r.l T5_4.r.r suffix9549 = some suffix9582 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_10.r.r T2_1.r.r T3_10.l.r T4_3.r.l T5_4.r.r ([0, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix9582
  | decide +kernel

theorem ok_root_10_3_4_b27_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_10.r.r T2_1.r.r T3_10.l.r T4_3.r.r T5_4.r.l suffix9582 = some suffix9583 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_10.r.r T2_1.r.r T3_10.l.r T4_3.r.r T5_4.r.l ([3292129601473667214] ++ tail) = some tail from by
      intro tail
      rfl) suffix9583
  | decide +kernel

theorem ok_root_10_3_4_b27_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_10.r.r T2_1.r.r T3_10.l.r T4_3.r.r T5_4.r.r suffix9583 = some suffix9584 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_10.r.r T2_1.r.r T3_10.l.r T4_3.r.r T5_4.r.r ([2796126738548596742] ++ tail) = some tail from by
      intro tail
      rfl) suffix9584
  | decide +kernel

theorem ok_root_10_3_4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.r.v).add T3_10.l.v).add T4_3.r.v).add T5_4.r.v) T1_10.r T2_1.r T3_10.l T4_3.r T5_4.r suffix9309 = some suffix9584 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_1.r T3_10.l T4_3.r T5_4.r suffix9310 = some suffix9584
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9322)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9316)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9312)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9312)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9311)
            · exact ok_root_10_3_4_b27_b0
            · exact ok_root_10_3_4_b27_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9312)
            · exact ok_root_10_3_4_b27_b2
            · exact ok_root_10_3_4_b27_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9314)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9313)
            · exact ok_root_10_3_4_b27_b4
            · exact ok_root_10_3_4_b27_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9315)
            · exact ok_root_10_3_4_b27_b6
            · exact ok_root_10_3_4_b27_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9318)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9318)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9317)
            · exact ok_root_10_3_4_b27_b8
            · exact ok_root_10_3_4_b27_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9318)
            · exact ok_root_10_3_4_b27_b10
            · exact ok_root_10_3_4_b27_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9320)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9319)
            · exact ok_root_10_3_4_b27_b12
            · exact ok_root_10_3_4_b27_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9321)
            · exact ok_root_10_3_4_b27_b14
            · exact ok_root_10_3_4_b27_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9456)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9388)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9386)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9355)
            · exact ok_root_10_3_4_b27_b16
            · exact ok_root_10_3_4_b27_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9387)
            · exact ok_root_10_3_4_b27_b18
            · exact ok_root_10_3_4_b27_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9454)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9421)
            · exact ok_root_10_3_4_b27_b20
            · exact ok_root_10_3_4_b27_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9455)
            · exact ok_root_10_3_4_b27_b22
            · exact ok_root_10_3_4_b27_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9516)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9514)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9489)
            · exact ok_root_10_3_4_b27_b24
            · exact ok_root_10_3_4_b27_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9515)
            · exact ok_root_10_3_4_b27_b26
            · exact ok_root_10_3_4_b27_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9582)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9549)
            · exact ok_root_10_3_4_b27_b28
            · exact ok_root_10_3_4_b27_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9583)
            · exact ok_root_10_3_4_b27_b30
            · exact ok_root_10_3_4_b27_b31

theorem ok_root_10_3_4_b28_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.r.l.v).add T4_3.l.l.v).add T5_4.l.l.v) T1_10.r.l T2_1.r.l T3_10.r.l T4_3.l.l T5_4.l.l suffix9585 = some suffix9586 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.r.l.v).add T4_3.l.l.v).add T5_4.l.l.v) T1_10.r.l T2_1.r.l T3_10.r.l T4_3.l.l T5_4.l.l ([1269044707868749822] ++ tail) = some tail from by
      intro tail
      rfl) suffix9586
  | decide +kernel

theorem ok_root_10_3_4_b28_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.r.l.v).add T4_3.l.l.v).add T5_4.l.r.v) T1_10.r.l T2_1.r.l T3_10.r.l T4_3.l.l T5_4.l.r suffix9586 = some suffix9619 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.r.l.v).add T4_3.l.l.v).add T5_4.l.r.v) T1_10.r.l T2_1.r.l T3_10.r.l T4_3.l.l T5_4.l.r ([0, 203, 203, 203, 203, 1175, 203, 203, 203, 203, 203, 203, 203, 215377428950808850, 203, 203, 203, 203, 203, 203, 203, 1175, 203, 203, 203, 203, 203, 203, 203, 1175, 203, 203, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix9619
  | decide +kernel

theorem ok_root_10_3_4_b28_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.r.l.v).add T4_3.l.r.v).add T5_4.l.l.v) T1_10.r.l T2_1.r.l T3_10.r.l T4_3.l.r T5_4.l.l suffix9619 = some suffix9620 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.r.l.v).add T4_3.l.r.v).add T5_4.l.l.v) T1_10.r.l T2_1.r.l T3_10.r.l T4_3.l.r T5_4.l.l ([1896012247741516226] ++ tail) = some tail from by
      intro tail
      rfl) suffix9620
  | decide +kernel

theorem ok_root_10_3_4_b28_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.r.l.v).add T4_3.l.r.v).add T5_4.l.r.v) T1_10.r.l T2_1.r.l T3_10.r.l T4_3.l.r T5_4.l.r suffix9620 = some suffix9651 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.r.l.v).add T4_3.l.r.v).add T5_4.l.r.v) T1_10.r.l T2_1.r.l T3_10.r.l T4_3.l.r T5_4.l.r ([0, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 1175, 203, 203, 203, 203, 203, 203, 203, 203, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix9651
  | decide +kernel

theorem ok_root_10_3_4_b28_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.r.r.v).add T4_3.l.l.v).add T5_4.l.l.v) T1_10.r.l T2_1.r.l T3_10.r.r T4_3.l.l T5_4.l.l suffix9651 = some suffix9651 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.r.r.v).add T4_3.l.l.v).add T5_4.l.l.v) T1_10.r.l T2_1.r.l T3_10.r.r T4_3.l.l T5_4.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9651
  | decide +kernel

theorem ok_root_10_3_4_b28_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.r.r.v).add T4_3.l.l.v).add T5_4.l.r.v) T1_10.r.l T2_1.r.l T3_10.r.r T4_3.l.l T5_4.l.r suffix9651 = some suffix9652 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.r.r.v).add T4_3.l.l.v).add T5_4.l.r.v) T1_10.r.l T2_1.r.l T3_10.r.r T4_3.l.l T5_4.l.r ([8167719622851242] ++ tail) = some tail from by
      intro tail
      rfl) suffix9652
  | decide +kernel

theorem ok_root_10_3_4_b28_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.r.r.v).add T4_3.l.r.v).add T5_4.l.l.v) T1_10.r.l T2_1.r.l T3_10.r.r T4_3.l.r T5_4.l.l suffix9652 = some suffix9652 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.r.r.v).add T4_3.l.r.v).add T5_4.l.l.v) T1_10.r.l T2_1.r.l T3_10.r.r T4_3.l.r T5_4.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9652
  | decide +kernel

theorem ok_root_10_3_4_b28_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.r.r.v).add T4_3.l.r.v).add T5_4.l.r.v) T1_10.r.l T2_1.r.l T3_10.r.r T4_3.l.r T5_4.l.r suffix9652 = some suffix9653 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.r.r.v).add T4_3.l.r.v).add T5_4.l.r.v) T1_10.r.l T2_1.r.l T3_10.r.r T4_3.l.r T5_4.l.r ([486156158298487138] ++ tail) = some tail from by
      intro tail
      rfl) suffix9653
  | decide +kernel

theorem ok_root_10_3_4_b28_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.r.l.v).add T4_3.l.l.v).add T5_4.l.l.v) T1_10.r.l T2_1.r.r T3_10.r.l T4_3.l.l T5_4.l.l suffix9653 = some suffix9654 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.r.l.v).add T4_3.l.l.v).add T5_4.l.l.v) T1_10.r.l T2_1.r.r T3_10.r.l T4_3.l.l T5_4.l.l ([481781381942263806] ++ tail) = some tail from by
      intro tail
      rfl) suffix9654
  | decide +kernel

theorem ok_root_10_3_4_b28_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.r.l.v).add T4_3.l.l.v).add T5_4.l.r.v) T1_10.r.l T2_1.r.r T3_10.r.l T4_3.l.l T5_4.l.r suffix9654 = some suffix9686 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.r.l.v).add T4_3.l.l.v).add T5_4.l.r.v) T1_10.r.l T2_1.r.r T3_10.r.l T4_3.l.l T5_4.l.r ([0, 203, 203, 203, 203, 21, 203, 359809404964435938, 203, 8590344253790266, 203, 549435977366296170, 203, 21, 251696660097267666, 203, 203, 203, 203, 203, 7705805067344482, 203, 215298075344763194, 203, 8398243642592906, 203, 220674223009344870, 203, 21, 21, 116201342980061474, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix9686
  | decide +kernel

theorem ok_root_10_3_4_b28_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.r.l.v).add T4_3.l.r.v).add T5_4.l.l.v) T1_10.r.l T2_1.r.r T3_10.r.l T4_3.l.r T5_4.l.l suffix9686 = some suffix9697 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.r.l.v).add T4_3.l.r.v).add T5_4.l.l.v) T1_10.r.l T2_1.r.r T3_10.r.l T4_3.l.r T5_4.l.l ([0, 1427638161952314850, 17, 17, 1337565692789315490, 1107882077542979394, 1625796416715912682, 522061810384238666, 1008802946012935946, 17, 413949065525458994] ++ tail) = some tail from by
      intro tail
      rfl) suffix9697
  | decide +kernel

theorem ok_root_10_3_4_b28_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.r.l.v).add T4_3.l.r.v).add T5_4.l.r.v) T1_10.r.l T2_1.r.r T3_10.r.l T4_3.l.r T5_4.l.r suffix9697 = some suffix9728 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.r.l.v).add T4_3.l.r.v).add T5_4.l.r.v) T1_10.r.l T2_1.r.r T3_10.r.l T4_3.l.r T5_4.l.r ([0, 203, 203, 203, 203, 621361333689906890, 203, 203, 1175436643142186306, 203, 17, 203, 17, 203, 203, 203, 203, 203, 203, 203, 203, 756477929667426002, 203, 203, 203, 931, 203, 377788456060844018, 203, 17, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix9728
  | decide +kernel

theorem ok_root_10_3_4_b28_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.r.r.v).add T4_3.l.l.v).add T5_4.l.l.v) T1_10.r.l T2_1.r.r T3_10.r.r T4_3.l.l T5_4.l.l suffix9728 = some suffix9728 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.r.r.v).add T4_3.l.l.v).add T5_4.l.l.v) T1_10.r.l T2_1.r.r T3_10.r.r T4_3.l.l T5_4.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9728
  | decide +kernel

theorem ok_root_10_3_4_b28_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.r.r.v).add T4_3.l.l.v).add T5_4.l.r.v) T1_10.r.l T2_1.r.r T3_10.r.r T4_3.l.l T5_4.l.r suffix9728 = some suffix9729 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.r.r.v).add T4_3.l.l.v).add T5_4.l.r.v) T1_10.r.l T2_1.r.r T3_10.r.r T4_3.l.l T5_4.l.r ([7983337070795218] ++ tail) = some tail from by
      intro tail
      rfl) suffix9729
  | decide +kernel

theorem ok_root_10_3_4_b28_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.r.r.v).add T4_3.l.r.v).add T5_4.l.l.v) T1_10.r.l T2_1.r.r T3_10.r.r T4_3.l.r T5_4.l.l suffix9729 = some suffix9729 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.r.r.v).add T4_3.l.r.v).add T5_4.l.l.v) T1_10.r.l T2_1.r.r T3_10.r.r T4_3.l.r T5_4.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9729
  | decide +kernel

theorem ok_root_10_3_4_b28_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.r.r.v).add T4_3.l.r.v).add T5_4.l.r.v) T1_10.r.l T2_1.r.r T3_10.r.r T4_3.l.r T5_4.l.r suffix9729 = some suffix9730 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.r.r.v).add T4_3.l.r.v).add T5_4.l.r.v) T1_10.r.l T2_1.r.r T3_10.r.r T4_3.l.r T5_4.l.r ([53775470340077786] ++ tail) = some tail from by
      intro tail
      rfl) suffix9730
  | decide +kernel

theorem ok_root_10_3_4_b28_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.r.l.v).add T4_3.l.l.v).add T5_4.l.l.v) T1_10.r.r T2_1.r.l T3_10.r.l T4_3.l.l T5_4.l.l suffix9730 = some suffix9739 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.r.l.v).add T4_3.l.l.v).add T5_4.l.l.v) T1_10.r.r T2_1.r.l T3_10.r.l T4_3.l.l T5_4.l.l ([0, 1175, 1175, 1175, 755346902441311502, 1175, 1175, 1175, 1175] ++ tail) = some tail from by
      intro tail
      rfl) suffix9739
  | decide +kernel

theorem ok_root_10_3_4_b28_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.r.l.v).add T4_3.l.l.v).add T5_4.l.r.v) T1_10.r.r T2_1.r.l T3_10.r.l T4_3.l.l T5_4.l.r suffix9739 = some suffix9770 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.r.l.v).add T4_3.l.l.v).add T5_4.l.r.v) T1_10.r.r T2_1.r.l T3_10.r.l T4_3.l.l T5_4.l.r ([0, 203, 203, 203, 203, 1175, 203, 1175, 203, 203, 203, 203, 203, 1175, 203, 1175, 203, 1175, 203, 1175, 203, 1175, 1175, 203, 1175, 203, 1175, 203, 1175, 1175, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix9770
  | decide +kernel

theorem ok_root_10_3_4_b28_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.r.l.v).add T4_3.l.r.v).add T5_4.l.l.v) T1_10.r.r T2_1.r.l T3_10.r.l T4_3.l.r T5_4.l.l suffix9770 = some suffix9771 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.r.l.v).add T4_3.l.r.v).add T5_4.l.l.v) T1_10.r.r T2_1.r.l T3_10.r.l T4_3.l.r T5_4.l.l ([1769690358132436358] ++ tail) = some tail from by
      intro tail
      rfl) suffix9771
  | decide +kernel

theorem ok_root_10_3_4_b28_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.r.l.v).add T4_3.l.r.v).add T5_4.l.r.v) T1_10.r.r T2_1.r.l T3_10.r.l T4_3.l.r T5_4.l.r suffix9771 = some suffix9804 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.r.l.v).add T4_3.l.r.v).add T5_4.l.r.v) T1_10.r.r T2_1.r.l T3_10.r.l T4_3.l.r T5_4.l.r ([0, 203, 203, 203, 203, 1175, 203, 1175, 203, 203, 203, 203, 203, 203, 203, 1175, 203, 1175, 203, 1175, 203, 1175, 203, 1175, 203, 203, 203, 1175, 203, 1175, 203, 1175, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix9804
  | decide +kernel

theorem ok_root_10_3_4_b28_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.r.r.v).add T4_3.l.l.v).add T5_4.l.l.v) T1_10.r.r T2_1.r.l T3_10.r.r T4_3.l.l T5_4.l.l suffix9804 = some suffix9804 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.r.r.v).add T4_3.l.l.v).add T5_4.l.l.v) T1_10.r.r T2_1.r.l T3_10.r.r T4_3.l.l T5_4.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9804
  | decide +kernel

theorem ok_root_10_3_4_b28_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.r.r.v).add T4_3.l.l.v).add T5_4.l.r.v) T1_10.r.r T2_1.r.l T3_10.r.r T4_3.l.l T5_4.l.r suffix9804 = some suffix9805 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.r.r.v).add T4_3.l.l.v).add T5_4.l.r.v) T1_10.r.r T2_1.r.l T3_10.r.r T4_3.l.l T5_4.l.r ([43514279029996646] ++ tail) = some tail from by
      intro tail
      rfl) suffix9805
  | decide +kernel

theorem ok_root_10_3_4_b28_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.r.r.v).add T4_3.l.r.v).add T5_4.l.l.v) T1_10.r.r T2_1.r.l T3_10.r.r T4_3.l.r T5_4.l.l suffix9805 = some suffix9805 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.r.r.v).add T4_3.l.r.v).add T5_4.l.l.v) T1_10.r.r T2_1.r.l T3_10.r.r T4_3.l.r T5_4.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9805
  | decide +kernel

theorem ok_root_10_3_4_b28_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.r.r.v).add T4_3.l.r.v).add T5_4.l.r.v) T1_10.r.r T2_1.r.l T3_10.r.r T4_3.l.r T5_4.l.r suffix9805 = some suffix9806 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.r.r.v).add T4_3.l.r.v).add T5_4.l.r.v) T1_10.r.r T2_1.r.l T3_10.r.r T4_3.l.r T5_4.l.r ([557544760445590242] ++ tail) = some tail from by
      intro tail
      rfl) suffix9806
  | decide +kernel

theorem ok_root_10_3_4_b28_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.r.l.v).add T4_3.l.l.v).add T5_4.l.l.v) T1_10.r.r T2_1.r.r T3_10.r.l T4_3.l.l T5_4.l.l suffix9806 = some suffix9816 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.r.l.v).add T4_3.l.l.v).add T5_4.l.l.v) T1_10.r.r T2_1.r.r T3_10.r.l T4_3.l.l T5_4.l.l ([0, 132715459068075718, 575246897970961678, 1219522580467187710, 106810964308900658, 6641126617620142, 792116100120322046, 627060526092595198, 546844314688306942, 393704335330996022] ++ tail) = some tail from by
      intro tail
      rfl) suffix9816
  | decide +kernel

theorem ok_root_10_3_4_b28_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.r.l.v).add T4_3.l.l.v).add T5_4.l.r.v) T1_10.r.r T2_1.r.r T3_10.r.l T4_3.l.l T5_4.l.r suffix9816 = some suffix9848 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.r.l.v).add T4_3.l.l.v).add T5_4.l.r.v) T1_10.r.r T2_1.r.r T3_10.r.l T4_3.l.l T5_4.l.r ([0, 1175, 203, 203, 203, 7107439350340578, 203, 1175, 203, 233067648308199422, 203, 931, 203, 7116364292316050, 21, 7617655343119018, 203, 1175, 203, 1175, 203, 1175, 1175, 1175, 203, 221657360675819518, 5484621562281862, 931, 203, 6482994537340078, 7001714603154486, 6949118433639378] ++ tail) = some tail from by
      intro tail
      rfl) suffix9848
  | decide +kernel

theorem ok_root_10_3_4_b28_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.r.l.v).add T4_3.l.r.v).add T5_4.l.l.v) T1_10.r.r T2_1.r.r T3_10.r.l T4_3.l.r T5_4.l.l suffix9848 = some suffix9849 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.r.l.v).add T4_3.l.r.v).add T5_4.l.l.v) T1_10.r.r T2_1.r.r T3_10.r.l T4_3.l.r T5_4.l.l ([1513025612725338110] ++ tail) = some tail from by
      intro tail
      rfl) suffix9849
  | decide +kernel

theorem ok_root_10_3_4_b28_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.r.l.v).add T4_3.l.r.v).add T5_4.l.r.v) T1_10.r.r T2_1.r.r T3_10.r.l T4_3.l.r T5_4.l.r suffix9849 = some suffix9882 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.r.l.v).add T4_3.l.r.v).add T5_4.l.r.v) T1_10.r.r T2_1.r.r T3_10.r.l T4_3.l.r T5_4.l.r ([0, 203, 203, 203, 203, 341363457276246394, 203, 621008975059482650, 203, 931, 203, 931, 203, 242266724911544666, 203, 521894641943967746, 203, 931, 203, 931, 203, 1175, 203, 485469643150981522, 203, 931, 203, 931, 203, 115659834090560242, 203, 386372910786279794, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix9882
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay10_01
