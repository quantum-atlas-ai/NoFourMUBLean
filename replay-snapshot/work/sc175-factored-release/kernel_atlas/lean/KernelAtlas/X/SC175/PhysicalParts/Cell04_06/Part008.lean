import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell04_06.Part007

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay04_06
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_3_6_1_b19_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_1.r.l.v) T1_4.r.r T2_6.l.r T3_3.l.r T4_6.r.r T5_1.r.l suffix9200 = some suffix9201 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_1.r.l.v) T1_4.r.r T2_6.l.r T3_3.l.r T4_6.r.r T5_1.r.l ([1721474567550038142] ++ tail) = some tail from by
      intro tail
      rfl) suffix9201
  | decide +kernel

theorem ok_root_3_6_1_b19_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_1.r.r.v) T1_4.r.r T2_6.l.r T3_3.l.r T4_6.r.r T5_1.r.r suffix9201 = some suffix9202 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_1.r.r.v) T1_4.r.r T2_6.l.r T3_3.l.r T4_6.r.r T5_1.r.r ([1433925887524898074] ++ tail) = some tail from by
      intro tail
      rfl) suffix9202
  | decide +kernel

theorem ok_root_3_6_1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_3.l.v).add T4_6.r.v).add T5_1.r.v) T1_4.r T2_6.l T3_3.l T4_6.r T5_1.r suffix8909 = some suffix9202 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_6.l T3_3.l T4_6.r T5_1.r suffix8910 = some suffix9202
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8967)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8963)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8933)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8931)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8930)
            · exact ok_root_3_6_1_b19_b0
            · exact ok_root_3_6_1_b19_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8932)
            · exact ok_root_3_6_1_b19_b2
            · exact ok_root_3_6_1_b19_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8961)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8960)
            · exact ok_root_3_6_1_b19_b4
            · exact ok_root_3_6_1_b19_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8962)
            · exact ok_root_3_6_1_b19_b6
            · exact ok_root_3_6_1_b19_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8965)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8965)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8964)
            · exact ok_root_3_6_1_b19_b8
            · exact ok_root_3_6_1_b19_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8965)
            · exact ok_root_3_6_1_b19_b10
            · exact ok_root_3_6_1_b19_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8967)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8966)
            · exact ok_root_3_6_1_b19_b12
            · exact ok_root_3_6_1_b19_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8967)
            · exact ok_root_3_6_1_b19_b14
            · exact ok_root_3_6_1_b19_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9136)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9044)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9027)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9000)
            · exact ok_root_3_6_1_b19_b16
            · exact ok_root_3_6_1_b19_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9043)
            · exact ok_root_3_6_1_b19_b18
            · exact ok_root_3_6_1_b19_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9110)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9077)
            · exact ok_root_3_6_1_b19_b20
            · exact ok_root_3_6_1_b19_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9135)
            · exact ok_root_3_6_1_b19_b22
            · exact ok_root_3_6_1_b19_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9158)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9156)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9150)
            · exact ok_root_3_6_1_b19_b24
            · exact ok_root_3_6_1_b19_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9157)
            · exact ok_root_3_6_1_b19_b26
            · exact ok_root_3_6_1_b19_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9200)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9183)
            · exact ok_root_3_6_1_b19_b28
            · exact ok_root_3_6_1_b19_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9201)
            · exact ok_root_3_6_1_b19_b30
            · exact ok_root_3_6_1_b19_b31

theorem ok_root_3_6_1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_3.r.v).add T4_6.l.v).add T5_1.l.v) T1_4.r T2_6.l T3_3.r T4_6.l T5_1.l suffix9202 = some suffix9279 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_3.r.v).add T4_6.l.v).add T5_1.l.v) T1_4.r T2_6.l T3_3.r T4_6.l T5_1.l ([0, 17, 0, 695, 695, 695, 695, 695, 695, 17, 0, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 17, 17, 4021720707466462442, 0, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 3634411689235489286, 0, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 4463073238424602570, 4607276797568308922, 3850584505464686098, 3508311388984476638, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix9279
  | decide +kernel

theorem ok_root_3_6_1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_3.r.v).add T4_6.l.v).add T5_1.r.v) T1_4.r T2_6.l T3_3.r T4_6.l T5_1.r suffix9279 = some suffix9451 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_3.r.v).add T4_6.l.v).add T5_1.r.v) T1_4.r T2_6.l T3_3.r T4_6.l T5_1.r ([0, 0, 17, 695, 3251817876521148414, 17, 4607953480467396986, 4608714144043089046, 695, 4590383678101659382, 695, 4608521023976062910, 17, 17, 695, 4382009201221351530, 17, 3617277635648299006, 0, 695, 879516939350428650, 695, 105495937877899666, 695, 17, 695, 905944802459293226, 695, 695, 695, 695, 695, 695, 695, 695, 695, 1387, 695, 695, 695, 3143520230682945450, 695, 695, 2307280693687373318, 3769519916598209550, 3743413308545314814, 2891319100765055674, 2595677654440930646, 17, 3661434161698962282, 2819261259384375050, 2864297881783192146, 17, 3035434340912466650, 0, 4608599645240113530, 4609188836772256722, 695, 4609189038241438870, 695, 4609241715788979486, 21, 4608388835465025866, 695, 4608085688108611778, 695, 4608050426313988386, 21, 4609487714998377306, 695, 4609549390477106074, 695, 4609575692705954810, 695, 4608696629862938858, 695, 21, 4221651853319872110, 0, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 0, 1387, 1387, 1387, 1387, 4099123053665656122, 9, 1387, 9, 1387, 1387, 1387, 1387, 4590533537798561374, 3573995334265085950, 1387, 1387, 1387, 1387, 1387, 1387, 4106250277408088062, 9, 695, 1387, 1387, 1387, 1387, 1387, 4609259638737673270, 4168663338319879878, 1387, 1387, 4607883428322270114, 4608785258270408702, 0, 695, 695, 695, 695, 695, 4607364932043700482, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 4135235267539770386, 4273923007590463538, 4391588489183894346, 4521622200903050774, 4345981961760864898, 4111793248959408298, 4607356513328364582, 3706469849172281026, 4246902348649986842] ++ tail) = some tail from by
      intro tail
      rfl) suffix9451
  | decide +kernel

theorem ok_root_3_6_1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_3.r.v).add T4_6.r.v).add T5_1.l.v) T1_4.r T2_6.l T3_3.r T4_6.r T5_1.l suffix9451 = some suffix9488 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_3.r.v).add T4_6.r.v).add T5_1.l.v) T1_4.r T2_6.l T3_3.r T4_6.r T5_1.l ([0, 1585275751525561142, 2936785296390434822, 0, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 1793659146423906310, 0, 695, 695, 695, 3017419617970372838, 3062455394999468574] ++ tail) = some tail from by
      intro tail
      rfl) suffix9488
  | decide +kernel

theorem ok_root_3_6_1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_3.r.v).add T4_6.r.v).add T5_1.r.v) T1_4.r T2_6.l T3_3.r T4_6.r T5_1.r suffix9488 = some suffix9646 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_3.r.v).add T4_6.r.v).add T5_1.r.v) T1_4.r T2_6.l T3_3.r T4_6.r T5_1.r ([0, 0, 695, 6671601096923282, 695, 695, 695, 695, 695, 695, 695, 695, 695, 1387, 695, 695, 1254054279193889594, 519624793934845514, 1559151464867485770, 9, 1963578137353438466, 1748179504798779506, 0, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 0, 1387, 1387, 1387, 1387, 695, 1387, 1387, 1387, 1387, 1387, 1387, 1387, 1387, 1387, 1387, 695, 1387, 1375, 1387, 695, 1387, 695, 1387, 1387, 1387, 1387, 1387, 695, 1387, 695, 1387, 1190960205315748838, 1335804858504800522, 0, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 3212380570976356706, 1470183381567018114, 9, 0, 695, 695, 695, 1387, 695, 695, 695, 1387, 695, 695, 695, 695, 695, 695, 695, 695, 3089476907660837118, 1387, 1387, 3098484183989977614, 1387, 0, 1387, 1387, 1387, 1387, 1387, 1387, 1387, 1387, 1387, 1387, 1387, 1387, 1387, 1387, 1387, 1387, 1387, 1387, 1387, 1387, 1387, 1387, 1883296290661667126, 1595879551864096234, 4003708436183205042, 3026964303843436722, 2072201184129970630, 1802930785031685810] ++ tail) = some tail from by
      intro tail
      rfl) suffix9646
  | decide +kernel

theorem ok_root_3_6_1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_3.l.v).add T4_6.l.v).add T5_1.l.v) T1_4.r T2_6.r T3_3.l T4_6.l T5_1.l suffix9646 = some suffix9647 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_3.l.v).add T4_6.l.v).add T5_1.l.v) T1_4.r T2_6.r T3_3.l T4_6.l T5_1.l ([3517319159096132826] ++ tail) = some tail from by
      intro tail
      rfl) suffix9647
  | decide +kernel

theorem ok_root_3_6_1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_3.l.v).add T4_6.l.v).add T5_1.r.v) T1_4.r T2_6.r T3_3.l T4_6.l T5_1.r suffix9647 = some suffix9648 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_3.l.v).add T4_6.l.v).add T5_1.r.v) T1_4.r T2_6.r T3_3.l T4_6.l T5_1.r ([3949665667845756810] ++ tail) = some tail from by
      intro tail
      rfl) suffix9648
  | decide +kernel

theorem ok_root_3_6_1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_3.l.v).add T4_6.r.v).add T5_1.l.v) T1_4.r T2_6.r T3_3.l T4_6.r T5_1.l suffix9648 = some suffix9648 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_3.l.v).add T4_6.r.v).add T5_1.l.v) T1_4.r T2_6.r T3_3.l T4_6.r T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9648
  | decide +kernel

theorem ok_root_3_6_1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_3.l.v).add T4_6.r.v).add T5_1.r.v) T1_4.r T2_6.r T3_3.l T4_6.r T5_1.r suffix9648 = some suffix9651 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_3.l.v).add T4_6.r.v).add T5_1.r.v) T1_4.r T2_6.r T3_3.l T4_6.r T5_1.r ([0, 3134513732359536918, 3089759614172185558] ++ tail) = some tail from by
      intro tail
      rfl) suffix9651
  | decide +kernel

theorem ok_root_3_6_1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_3.r.v).add T4_6.l.v).add T5_1.l.v) T1_4.r T2_6.r T3_3.r T4_6.l T5_1.l suffix9651 = some suffix9652 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_3.r.v).add T4_6.l.v).add T5_1.l.v) T1_4.r T2_6.r T3_3.r T4_6.l T5_1.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix9652
  | decide +kernel

theorem ok_root_3_6_1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_3.r.v).add T4_6.l.v).add T5_1.r.v) T1_4.r T2_6.r T3_3.r T4_6.l T5_1.r suffix9652 = some suffix9653 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_3.r.v).add T4_6.l.v).add T5_1.r.v) T1_4.r T2_6.r T3_3.r T4_6.l T5_1.r ([3472283084724324562] ++ tail) = some tail from by
      intro tail
      rfl) suffix9653
  | decide +kernel

theorem ok_root_3_6_1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_3.r.v).add T4_6.r.v).add T5_1.l.v) T1_4.r T2_6.r T3_3.r T4_6.r T5_1.l suffix9653 = some suffix9653 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_3.r.v).add T4_6.r.v).add T5_1.l.v) T1_4.r T2_6.r T3_3.r T4_6.r T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9653
  | decide +kernel

theorem ok_root_3_6_1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_3.r.v).add T4_6.r.v).add T5_1.r.v) T1_4.r T2_6.r T3_3.r T4_6.r T5_1.r suffix9653 = some suffix9657 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_3.r.v).add T4_6.r.v).add T5_1.r.v) T1_4.r T2_6.r T3_3.r T4_6.r T5_1.r ([0, 3089477392211813078, 3152528327602472162, 3161535174410135042] ++ tail) = some tail from by
      intro tail
      rfl) suffix9657
  | decide +kernel

theorem ok_root_3_6_1 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_6.v).add T3_3.v).add T4_6.v).add T5_1.v) T1_4 T2_6 T3_3 T4_6 T5_1 suffix8037 = some suffix9657 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_4 T2_6 T3_3 T4_6 T5_1 suffix8038 = some suffix9657
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8103)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8102)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8094)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8088)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8050)
            · exact ok_root_3_6_1_b0
            · exact ok_root_3_6_1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8089)
            · exact ok_root_3_6_1_b2
            · exact ok_root_3_6_1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8101)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8096)
            · exact ok_root_3_6_1_b4
            · exact ok_root_3_6_1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8101)
            · exact ok_root_3_6_1_b6
            · exact ok_root_3_6_1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8103)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8103)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8102)
            · exact ok_root_3_6_1_b8
            · exact ok_root_3_6_1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8103)
            · exact ok_root_3_6_1_b10
            · exact ok_root_3_6_1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8103)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8103)
            · exact ok_root_3_6_1_b12
            · exact ok_root_3_6_1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8103)
            · exact ok_root_3_6_1_b14
            · exact ok_root_3_6_1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9646)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9202)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8783)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8374)
            · exact ok_root_3_6_1_b16
            · exact ok_root_3_6_1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8909)
            · exact ok_root_3_6_1_b18
            · exact ok_root_3_6_1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9451)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9279)
            · exact ok_root_3_6_1_b20
            · exact ok_root_3_6_1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9488)
            · exact ok_root_3_6_1_b22
            · exact ok_root_3_6_1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9651)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9648)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9647)
            · exact ok_root_3_6_1_b24
            · exact ok_root_3_6_1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9648)
            · exact ok_root_3_6_1_b26
            · exact ok_root_3_6_1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9653)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9652)
            · exact ok_root_3_6_1_b28
            · exact ok_root_3_6_1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9653)
            · exact ok_root_3_6_1_b30
            · exact ok_root_3_6_1_b31

theorem ok_root_3_6_2 : run_root_3_6 T5_2 suffix9657 = some suffix9722 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_6 T5_2 ([0, 2108999637964324526, 2028585755319779310, 1114240681806326990, 2865159828330172054, 2676769299868241574, 2253430943486323798, 0, 2839496296199364142, 1578815027275030526, 3055475606608224254, 1956923323540647670, 2334311561595902990, 3405846167852948702, 2541120902209723686, 2804100843165457862, 3443224266814791110, 2984244887601356694, 3136566918266231490, 5, 3343468742486006778, 2767685443490159822, 0, 439624301144870166, 1105998200925383846, 13, 1660503887864356150, 1939497962616286398, 1228008540948613922, 2217983230974835250, 2361887312269024074, 13, 2353636413150551510, 0, 3145424255941443582, 2236058135780904478, 2810958647286103662, 3726880596677369750, 2939023864137318030, 2750022153239609046, 9, 3861082915521699006, 3689859074054168014, 3325726987464482574, 4121839676858482670, 3145697677535559182, 0, 1560782229085514822, 1631802795040426946, 2146531316317490270, 9, 9, 9, 2541828986570370166, 2398284865936043446, 1452432831411390986, 2676962753785695294, 1830725897211431506, 2767641358923729958, 3235224305658763842, 2884111355764742274, 4057954367406382222, 3379322072286108982, 3387771243428112826, 3181348878209662254] ++ tail) = some tail from by
      intro tail
      rfl) suffix9722
  | decide +kernel

theorem ok_root_3_6_3 : run_root_3_6 T5_3 suffix9722 = some suffix9723 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_6 T5_3 ([2371342554089135630] ++ tail) = some tail from by
      intro tail
      rfl) suffix9723
  | decide +kernel

theorem ok_root_3_6_4 : run_root_3_6 T5_4 suffix9723 = some suffix9724 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_6 T5_4 ([393980843934449662] ++ tail) = some tail from by
      intro tail
      rfl) suffix9724
  | decide +kernel

theorem ok_root_3_6_5 : run_root_3_6 T5_5 suffix9724 = some suffix9725 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_6 T5_5 ([6696930299825326] ++ tail) = some tail from by
      intro tail
      rfl) suffix9725
  | decide +kernel

theorem ok_root_3_6_6 : run_root_3_6 T5_6 suffix9725 = some suffix9725 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_6 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9725
  | decide +kernel

theorem ok_root_3_6_7 : run_root_3_6 T5_7 suffix9725 = some suffix9725 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_6 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9725
  | decide +kernel

theorem ok_root_3_6_8 : run_root_3_6 T5_8 suffix9725 = some suffix9725 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_6 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9725
  | decide +kernel

theorem ok_root_3_6_9 : run_root_3_6 T5_9 suffix9725 = some suffix9725 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_6 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9725
  | decide +kernel

theorem ok_root_3_6_10 : run_root_3_6 T5_10 suffix9725 = some suffix9725 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_6 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9725
  | decide +kernel

theorem ok_root_3_6_11 : run_root_3_6 T5_11 suffix9725 = some suffix9725 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_6 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9725
  | decide +kernel

theorem ok_root_3_6 : run_root_3 T4_6 suffix8032 = some suffix9725 := by
  have h12 : allH [] run_root_3_6 suffix9725 = some suffix9725 := rfl
  have h11 := prepend (f := run_root_3_6) ok_root_3_6_11 h12
  have h10 := prepend (f := run_root_3_6) ok_root_3_6_10 h11
  have h9 := prepend (f := run_root_3_6) ok_root_3_6_9 h10
  have h8 := prepend (f := run_root_3_6) ok_root_3_6_8 h9
  have h7 := prepend (f := run_root_3_6) ok_root_3_6_7 h8
  have h6 := prepend (f := run_root_3_6) ok_root_3_6_6 h7
  have h5 := prepend (f := run_root_3_6) ok_root_3_6_5 h6
  have h4 := prepend (f := run_root_3_6) ok_root_3_6_4 h5
  have h3 := prepend (f := run_root_3_6) ok_root_3_6_3 h4
  have h2 := prepend (f := run_root_3_6) ok_root_3_6_2 h3
  have h1 := prepend (f := run_root_3_6) ok_root_3_6_1 h2
  have h0 := prepend (f := run_root_3_6) ok_root_3_6_0 h1
  exact h0

theorem ok_root_3_7 : run_root_3 T4_7 suffix9725 = some suffix9733 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_7 ([0, 2137207537218306054, 1498207734715134182, 2578666697731842854, 0, 1624343518818371610, 2560713227627546794, 2011257065016172262] ++ tail) = some tail from by
      intro tail
      rfl) suffix9733
  | decide +kernel

theorem ok_root_3_8 : run_root_3 T4_8 suffix9733 = some suffix9735 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_8 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix9735
  | decide +kernel

theorem ok_root_3_9 : run_root_3 T4_9 suffix9735 = some suffix9737 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_9 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix9737
  | decide +kernel

theorem ok_root_3_10 : run_root_3 T4_10 suffix9737 = some suffix9738 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_10 ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix9738
  | decide +kernel

theorem ok_root_3_11 : run_root_3 T4_11 suffix9738 = some suffix9738 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9738
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix7987 = some suffix9738 := by
  have h12 : allH [] run_root_3 suffix9738 = some suffix9738 := rfl
  have h11 := prepend (f := run_root_3) ok_root_3_11 h12
  have h10 := prepend (f := run_root_3) ok_root_3_10 h11
  have h9 := prepend (f := run_root_3) ok_root_3_9 h10
  have h8 := prepend (f := run_root_3) ok_root_3_8 h9
  have h7 := prepend (f := run_root_3) ok_root_3_7 h8
  have h6 := prepend (f := run_root_3) ok_root_3_6 h7
  have h5 := prepend (f := run_root_3) ok_root_3_5 h6
  have h4 := prepend (f := run_root_3) ok_root_3_4 h5
  have h3 := prepend (f := run_root_3) ok_root_3_3 h4
  have h2 := prepend (f := run_root_3) ok_root_3_2 h3
  have h1 := prepend (f := run_root_3) ok_root_3_1 h2
  have h0 := prepend (f := run_root_3) ok_root_3_0 h1
  exact h0

theorem ok_root_4 : run_root T3_4 suffix9738 = some suffix9780 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([2837276034374192278, 2432647483906956374, 1200265932446899186, 2703118550197833918, 0, 2396706332183893634, 0, 0, 0, 0, 4607447197379941870, 0, 0, 3009468633531056022, 1568035210590494718, 0, 0, 4476584112537925354, 4607329813746539230, 4336974070407410270, 0, 3091135070139803562, 9, 3387216942860650970, 17, 3625405634509596442, 0, 3491981696404450274, 3145723451635911194, 4003708191368318014, 3860191523318229682, 2839118513901407638, 1316303981589450750, 5721152116436742, 0, 0, 2857572257500957666, 951925690366210046, 6397974512995566, 8293699317576694, 2732281391980879878, 2893557303865696262] ++ tail) = some tail from by
      intro tail
      rfl) suffix9780
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix9780 = some suffix9803 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([2251807834932881954, 2397023265867022342, 2983075070293008390, 1, 1352196880351860458, 3441390997108310022, 3081925160482324486, 3404728391824270254, 3377812467695968262, 3108656049182990342, 2918339777678402502, 4607787227746879730, 3545980567871105642, 3535825538606656958, 2936354242331880886, 4554373184562636738, 3406808732534016490, 3154000351831755910, 2765314646383947774, 2026627603190124142, 2405923744446377646, 1369295863140732926, 2686286476910125062] ++ tail) = some tail from by
      intro tail
      rfl) suffix9803
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix9803 = some suffix9821 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([3235373045839380486, 3377705650387380594, 4427097923244851206, 3581432734928977926, 4508107924699884538, 3607389859148670154, 3517317970033197542, 3744690320639863730, 4311661224001375082, 4571852916250341094, 4103267449639161686, 9, 3599767688859929806, 3877622618042785790, 3368698672747204246, 9, 2991390742522527062, 3188555399627579006] ++ tail) = some tail from by
      intro tail
      rfl) suffix9821
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix9821 = some suffix9896 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([3913632653306288762, 0, 3415672461161916922, 4571707784014895318, 3407193027412323082, 3537911766141369686, 3528658275302754674, 0, 3253709999916084210, 3001482032722070838, 0, 4473107976322956318, 4229984891790973938, 13, 4023728778234927178, 3870835088949418538, 0, 3298244617181953574, 2901734336501276366, 13, 13, 4139463372316724774, 4436050473396314006, 3607388581094678430, 13, 3654187318479338002, 3352191057041222634, 3914885923135311566, 3662531287202275230, 3036416796885921790, 13, 3379775604221971434, 2965294905316421046, 0, 3099708003216690638, 2613873397270286190, 0, 4131921296629954482, 0, 2812103371475565686, 2568495201815363054, 2920795469824940682, 2497307571744537434, 5, 3315728668213877798, 3332696151265533646, 2802204382391425986, 3726166124501399978, 3387885730381429754, 3100492455259068562, 0, 5, 5, 5, 5, 1732082662932684358, 2802956242185620670, 2586202797673455454, 3010604240066985166, 2451805613508362238, 2263263141535464170, 1812656596136402150, 0, 2172934049767013422, 5, 2900324345760300638, 3018049472899620478, 2514131366208076570, 1, 1956260491301883902, 1105177669168750590, 0, 5, 0, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix9896
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix9896 = some suffix10015 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([0, 13, 0, 13, 13, 13, 13, 0, 0, 3907286099167794306, 0, 13, 13, 2263683341360076922, 3474747021053023858, 0, 5, 13, 3582851356500685382, 3537595105940550606, 13, 13, 13, 13, 13, 2939258607167862026, 2614805782863615938, 13, 13, 3407343057643762930, 0, 5, 5, 5, 5, 3326497781253665206, 5, 5, 5, 2290582703810016946, 5, 2822560944339546838, 2561299149118854290, 5, 5, 3398440914647069954, 13, 3529230021576643310, 3074208129613231394, 3047124958451054858, 0, 13, 13, 1732905097588832650, 1291345626473372854, 13, 13, 13, 8712698245881718, 224243890505994238, 2408019134706088218, 0, 1435497307649865914, 764570523601468338, 5, 5, 1814260351240238626, 1381879414030735506, 5, 1062115911210629106, 107371175931026710, 8028050552880742, 8686525641653518, 13, 13, 2903475963607619018, 2281873662174083090, 0, 1840248219682634138, 0, 2308358698423032442, 13, 0, 5, 5, 3137179359651861366, 5, 1966191151375448330, 5, 2281908846730843858, 5, 2136465448550193962, 13, 2668752221888616218, 2164199529823030406, 998075088886332878, 565509623037370182, 1795396941756045818, 559594252174527914, 0, 5, 2813184463956079374, 1061417492989082074, 1174476963448878946, 0, 0, 5, 1722232053040150754, 2263560376991872346, 1686941115027920810, 5, 511802047910116154, 7213974898334830, 323269799524170186, 7767214819670882, 21, 0, 0, 510179789118633890] ++ tail) = some tail from by
      intro tail
      rfl) suffix10015
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix10015 = some suffix10025 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([3538246017561248550, 0, 3218446463368565766, 0, 0, 0, 2570016078100321370, 0, 25531986856636802, 7337499662354810] ++ tail) = some tail from by
      intro tail
      rfl) suffix10025
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix10025 = some suffix10026 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([7557015768123506] ++ tail) = some tail from by
      intro tail
      rfl) suffix10026
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix10026 = some suffix10028 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([9, 521143085357107234] ++ tail) = some tail from by
      intro tail
      rfl) suffix10028
  | decide +kernel

theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_4.v).add T2_6.v) T1_4 T2_6 L3 L4 L5 suffix0 = some suffix10028 := by
  have h12 : allH [] run_root suffix10028 = some suffix10028 := rfl
  have h11 := prepend (f := run_root) ok_root_11 h12
  have h10 := prepend (f := run_root) ok_root_10 h11
  have h9 := prepend (f := run_root) ok_root_9 h10
  have h8 := prepend (f := run_root) ok_root_8 h9
  have h7 := prepend (f := run_root) ok_root_7 h8
  have h6 := prepend (f := run_root) ok_root_6 h7
  have h5 := prepend (f := run_root) ok_root_5 h6
  have h4 := prepend (f := run_root) ok_root_4 h5
  have h3 := prepend (f := run_root) ok_root_3 h4
  have h2 := prepend (f := run_root) ok_root_2 h3
  have h1 := prepend (f := run_root) ok_root_1 h2
  have h0 := prepend (f := run_root) ok_root_0 h1
  exact h0

end NoFourMUBs.KernelAtlas.X.SC175.Replay04_06
