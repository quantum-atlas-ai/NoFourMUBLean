import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell08_01.Part013

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay08_01
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_3_10_9_b16_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.l.r.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.r.r T2_1.l.r T3_3.l.r T4_10.l.r T5_9.l.r suffix14976 = some suffix15004 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.l.r.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.r.r T2_1.l.r T3_3.l.r T4_10.l.r T5_9.l.r ([0, 1279028594259029734, 1612294958085942902, 1990597816167615998, 17, 1179949462536212158, 1909533065774403046, 299, 299, 299, 999, 999, 999, 999, 17, 410026839175311358, 977286972733484950, 1161935012453486454, 1585273360279776958, 1076366696784244550, 999, 999, 999, 999, 999, 999, 999, 999] ++ tail) = some tail from by
      intro tail
      rfl) suffix15004
  | decide +kernel

theorem ok_root_3_10_9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_3.l.v).add T4_10.l.v).add T5_9.l.v) T1_8.r T2_1.l T3_3.l T4_10.l T5_9.l suffix14550 = some suffix15004 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_1.l T3_3.l T4_10.l T5_9.l suffix14551 = some suffix15004
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14801)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14592)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14588)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14570)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14569)
            · exact ok_root_3_10_9_b16_b0
            · exact ok_root_3_10_9_b16_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14587)
            · exact ok_root_3_10_9_b16_b2
            · exact ok_root_3_10_9_b16_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14590)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14589)
            · exact ok_root_3_10_9_b16_b4
            · exact ok_root_3_10_9_b16_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14591)
            · exact ok_root_3_10_9_b16_b6
            · exact ok_root_3_10_9_b16_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14724)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14658)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14625)
            · exact ok_root_3_10_9_b16_b8
            · exact ok_root_3_10_9_b16_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14691)
            · exact ok_root_3_10_9_b16_b10
            · exact ok_root_3_10_9_b16_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14760)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14743)
            · exact ok_root_3_10_9_b16_b12
            · exact ok_root_3_10_9_b16_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14779)
            · exact ok_root_3_10_9_b16_b14
            · exact ok_root_3_10_9_b16_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14808)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14805)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14803)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14802)
            · exact ok_root_3_10_9_b16_b16
            · exact ok_root_3_10_9_b16_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14804)
            · exact ok_root_3_10_9_b16_b18
            · exact ok_root_3_10_9_b16_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14806)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14806)
            · exact ok_root_3_10_9_b16_b20
            · exact ok_root_3_10_9_b16_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14807)
            · exact ok_root_3_10_9_b16_b22
            · exact ok_root_3_10_9_b16_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14933)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14867)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14838)
            · exact ok_root_3_10_9_b16_b24
            · exact ok_root_3_10_9_b16_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14900)
            · exact ok_root_3_10_9_b16_b26
            · exact ok_root_3_10_9_b16_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14948)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14947)
            · exact ok_root_3_10_9_b16_b28
            · exact ok_root_3_10_9_b16_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14976)
            · exact ok_root_3_10_9_b16_b30
            · exact ok_root_3_10_9_b16_b31

theorem ok_root_3_10_9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_3.l.v).add T4_10.l.v).add T5_9.r.v) T1_8.r T2_1.l T3_3.l T4_10.l T5_9.r suffix15004 = some suffix15013 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_3.l.v).add T4_10.l.v).add T5_9.r.v) T1_8.r T2_1.l T3_3.l T4_10.l T5_9.r ([0, 1918539767215967422, 2449965081230118022, 1801446400083479566, 2314857161019739130, 1031330013794307766, 1783431898393849326, 1013316044555152822, 1711374510371941678] ++ tail) = some tail from by
      intro tail
      rfl) suffix15013
  | decide +kernel

theorem ok_root_3_10_9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_3.l.v).add T4_10.r.v).add T5_9.l.v) T1_8.r T2_1.l T3_3.l T4_10.r T5_9.l suffix15013 = some suffix15167 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_3.l.v).add T4_10.r.v).add T5_9.l.v) T1_8.r T2_1.l T3_3.l T4_10.r T5_9.l ([0, 2440959543300300278, 2585073825549630774, 0, 551, 3553814208762092234, 3589781467481250506, 299, 299, 551, 551, 299, 299, 13, 551, 551, 3572277568298031538, 3490702292858968850, 3459371072959289954, 3341678876479773742, 3535694351592069890, 551, 299, 551, 551, 551, 299, 551, 2981390914762923182, 3261705501871708866, 3305967004644547606, 2756642774413089426, 2774225203021863906, 1067590002907852798, 1828468830403636894, 1954720565537783742, 2359893994186292798, 905231795213791078, 1747404062788799990, 0, 551, 551, 551, 3206570904796568774, 551, 2621102571095997798, 3297215329796627210, 3215578138360790150, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 1954984448227761998, 2386915381782158990, 347471141278879742, 1495202140352122766, 1982085210804264470, 2386915459024543278, 551, 551, 551, 551, 551, 551, 551, 551, 0, 2612094908257574270, 2576065913770941782, 3017419209614728406, 2891318162463800534, 2603087743312305502, 2567058731654176070, 3026426434588982454, 17, 551, 551, 551, 3017419123769973926, 551, 2648123636582341918, 551, 3017419123736476814, 1963576123947552446, 2143719997465505326, 2495001309297360350, 2522022692447567238, 1945561785508957846, 2125705641855413782, 2504008560037223862, 2531029926011743606, 551, 551, 551, 2576065999603121534, 551, 2125705684796673550, 551, 2585073233167310166, 2406021709540449542, 2684153562199948886, 0, 2495134929013669022, 2576066626303294766, 3215578172661890126, 551, 551, 3490614812621150962, 2801247230089583622, 5021982645317630, 1423144649318043446, 1964149977090276646, 2368901133454106078, 1324065551929831142, 551, 551, 2325717777997080866, 2621103433696402798, 303812651256752634, 1161936484683280030, 2567060289657404646, 0, 2567058972012887358, 17, 3026426460308511902, 2711174383347195102, 2621102055964507398, 3233592330812685350, 17, 2657131204956789942, 17, 3215577932261350406, 17, 1909533048560889446, 17, 2495001403673501070, 17, 1846482713848622662, 1909533185932709454, 999, 2612095234385714510, 2585073267485154614, 999, 999, 2585073679520922902, 17, 2315633057795636318, 2558052609458879814] ++ tail) = some tail from by
      intro tail
      rfl) suffix15167
  | decide +kernel

theorem ok_root_3_10_9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_3.l.v).add T4_10.r.v).add T5_9.r.v) T1_8.r T2_1.l T3_3.l T4_10.r T5_9.r suffix15167 = some suffix15174 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_3.l.v).add T4_10.r.v).add T5_9.r.v) T1_8.r T2_1.l T3_3.l T4_10.r T5_9.r ([0, 2864296701975125102, 17, 2314857203839077758, 2711174400300686646, 2224785271337594078, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix15174
  | decide +kernel

theorem ok_root_3_10_9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_3.r.v).add T4_10.l.v).add T5_9.l.v) T1_8.r T2_1.l T3_3.r T4_10.l T5_9.l suffix15174 = some suffix15182 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_3.r.v).add T4_10.l.v).add T5_9.l.v) T1_8.r T2_1.l T3_3.r T4_10.l T5_9.l ([0, 1148424900682836762, 1297045186536524186, 1954569628711562026, 6054257265834506, 4747737655680230, 5320637894777714, 959273896314973430] ++ tail) = some tail from by
      intro tail
      rfl) suffix15182
  | decide +kernel

theorem ok_root_3_10_9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_3.r.v).add T4_10.l.v).add T5_9.r.v) T1_8.r T2_1.l T3_3.r T4_10.l T5_9.r suffix15182 = some suffix15183 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_3.r.v).add T4_10.l.v).add T5_9.r.v) T1_8.r T2_1.l T3_3.r T4_10.l T5_9.r ([1900526063673993906] ++ tail) = some tail from by
      intro tail
      rfl) suffix15183
  | decide +kernel

theorem ok_root_3_10_9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_3.r.v).add T4_10.r.v).add T5_9.l.v) T1_8.r T2_1.l T3_3.r T4_10.r T5_9.l suffix15183 = some suffix15187 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_3.r.v).add T4_10.r.v).add T5_9.l.v) T1_8.r T2_1.l T3_3.r T4_10.r T5_9.l ([0, 941454629728922774, 1810454629219945654, 2431951699633835150] ++ tail) = some tail from by
      intro tail
      rfl) suffix15187
  | decide +kernel

theorem ok_root_3_10_9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_3.r.v).add T4_10.r.v).add T5_9.r.v) T1_8.r T2_1.l T3_3.r T4_10.r T5_9.r suffix15187 = some suffix15188 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_3.r.v).add T4_10.r.v).add T5_9.r.v) T1_8.r T2_1.l T3_3.r T4_10.r T5_9.r ([2287835811621956394] ++ tail) = some tail from by
      intro tail
      rfl) suffix15188
  | decide +kernel

theorem ok_root_3_10_9_b24_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.l T3_3.l.l T4_10.l.l T5_9.l.l suffix15189 = some suffix15222 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.l T3_3.l.l T4_10.l.l T5_9.l.l ([0, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299] ++ tail) = some tail from by
      intro tail
      rfl) suffix15222
  | decide +kernel

theorem ok_root_3_10_9_b24_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.l T3_3.l.l T4_10.l.l T5_9.l.r suffix15222 = some suffix15255 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.l T3_3.l.l T4_10.l.l T5_9.l.r ([0, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299] ++ tail) = some tail from by
      intro tail
      rfl) suffix15255
  | decide +kernel

theorem ok_root_3_10_9_b24_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.l T3_3.l.l T4_10.l.r T5_9.l.l suffix15255 = some suffix15288 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.l T3_3.l.l T4_10.l.r T5_9.l.l ([0, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299] ++ tail) = some tail from by
      intro tail
      rfl) suffix15288
  | decide +kernel

theorem ok_root_3_10_9_b24_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.l T3_3.l.l T4_10.l.r T5_9.l.r suffix15288 = some suffix15321 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.l T3_3.l.l T4_10.l.r T5_9.l.r ([0, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299] ++ tail) = some tail from by
      intro tail
      rfl) suffix15321
  | decide +kernel

theorem ok_root_3_10_9_b24_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.l T3_3.l.r T4_10.l.l T5_9.l.l suffix15321 = some suffix15353 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.l T3_3.l.r T4_10.l.l T5_9.l.l ([0, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 322862366049957234, 299, 299, 299, 299, 299, 299, 299, 327, 299, 299, 299] ++ tail) = some tail from by
      intro tail
      rfl) suffix15353
  | decide +kernel

theorem ok_root_3_10_9_b24_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.l T3_3.l.r T4_10.l.l T5_9.l.r suffix15353 = some suffix15386 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.l T3_3.l.r T4_10.l.l T5_9.l.r ([0, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 327, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299] ++ tail) = some tail from by
      intro tail
      rfl) suffix15386
  | decide +kernel

theorem ok_root_3_10_9_b24_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.l T3_3.l.r T4_10.l.r T5_9.l.l suffix15386 = some suffix15417 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.l T3_3.l.r T4_10.l.r T5_9.l.l ([0, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 1555272389282235638, 299, 299, 299, 299, 299, 299, 299, 299, 299] ++ tail) = some tail from by
      intro tail
      rfl) suffix15417
  | decide +kernel

theorem ok_root_3_10_9_b24_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.l T3_3.l.r T4_10.l.r T5_9.l.r suffix15417 = some suffix15450 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.l T3_3.l.r T4_10.l.r T5_9.l.r ([0, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299] ++ tail) = some tail from by
      intro tail
      rfl) suffix15450
  | decide +kernel

theorem ok_root_3_10_9_b24_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.r T3_3.l.l T4_10.l.l T5_9.l.l suffix15450 = some suffix15483 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.r T3_3.l.l T4_10.l.l T5_9.l.l ([0, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 327, 299, 299, 299, 327, 299, 299, 299] ++ tail) = some tail from by
      intro tail
      rfl) suffix15483
  | decide +kernel

theorem ok_root_3_10_9_b24_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.r T3_3.l.l T4_10.l.l T5_9.l.r suffix15483 = some suffix15516 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.r T3_3.l.l T4_10.l.l T5_9.l.r ([0, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 327, 299, 299, 299, 299, 299, 299] ++ tail) = some tail from by
      intro tail
      rfl) suffix15516
  | decide +kernel

theorem ok_root_3_10_9_b24_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.r T3_3.l.l T4_10.l.r T5_9.l.l suffix15516 = some suffix15549 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.r T3_3.l.l T4_10.l.r T5_9.l.l ([0, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 327, 299, 299, 299, 299, 299] ++ tail) = some tail from by
      intro tail
      rfl) suffix15549
  | decide +kernel

theorem ok_root_3_10_9_b24_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.r T3_3.l.l T4_10.l.r T5_9.l.r suffix15549 = some suffix15582 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.r T3_3.l.l T4_10.l.r T5_9.l.r ([0, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299] ++ tail) = some tail from by
      intro tail
      rfl) suffix15582
  | decide +kernel

theorem ok_root_3_10_9_b24_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.r T3_3.l.r T4_10.l.l T5_9.l.l suffix15582 = some suffix15609 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.r T3_3.l.r T4_10.l.l T5_9.l.l ([0, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 327, 327, 327, 299, 327, 327, 327, 299, 327, 327, 327] ++ tail) = some tail from by
      intro tail
      rfl) suffix15609
  | decide +kernel

theorem ok_root_3_10_9_b24_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.r T3_3.l.r T4_10.l.l T5_9.l.r suffix15609 = some suffix15642 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.r T3_3.l.r T4_10.l.l T5_9.l.r ([0, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 327, 327, 299, 299, 299, 299, 299, 299, 299, 327, 299, 299, 299, 327, 299, 299, 327, 327, 299, 299] ++ tail) = some tail from by
      intro tail
      rfl) suffix15642
  | decide +kernel

theorem ok_root_3_10_9_b24_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.r T3_3.l.r T4_10.l.r T5_9.l.l suffix15642 = some suffix15672 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.r T3_3.l.r T4_10.l.r T5_9.l.l ([0, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 327, 299, 299, 299, 327, 299, 327, 299, 327, 299] ++ tail) = some tail from by
      intro tail
      rfl) suffix15672
  | decide +kernel

theorem ok_root_3_10_9_b24_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.r T3_3.l.r T4_10.l.r T5_9.l.r suffix15672 = some suffix15705 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.r T3_3.l.r T4_10.l.r T5_9.l.r ([0, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299] ++ tail) = some tail from by
      intro tail
      rfl) suffix15705
  | decide +kernel

theorem ok_root_3_10_9_b24_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.l T3_3.l.l T4_10.l.l T5_9.l.l suffix15705 = some suffix15738 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.l T3_3.l.l T4_10.l.l T5_9.l.l ([0, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 551, 551, 551, 551, 79799184563107962, 7160774027803194, 551, 551, 551, 551, 551, 551, 551, 286929342649333834, 551, 551] ++ tail) = some tail from by
      intro tail
      rfl) suffix15738
  | decide +kernel

theorem ok_root_3_10_9_b24_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.l T3_3.l.l T4_10.l.l T5_9.l.r suffix15738 = some suffix15771 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.l T3_3.l.l T4_10.l.l T5_9.l.r ([0, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 6562210754894926, 5875901295918598, 551, 5273412175347630, 6500835651230726, 5814526179663310, 551, 999, 535, 535, 535, 535, 115211645873027634, 6430037649587246, 299, 999] ++ tail) = some tail from by
      intro tail
      rfl) suffix15771
  | decide +kernel

theorem ok_root_3_10_9_b24_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.l T3_3.l.l T4_10.l.r T5_9.l.l suffix15771 = some suffix15804 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.l T3_3.l.l T4_10.l.r T5_9.l.l ([0, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 299, 551, 551] ++ tail) = some tail from by
      intro tail
      rfl) suffix15804
  | decide +kernel

theorem ok_root_3_10_9_b24_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.l T3_3.l.l T4_10.l.r T5_9.l.r suffix15804 = some suffix15837 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.l T3_3.l.l T4_10.l.r T5_9.l.r ([0, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 551, 551, 551, 551, 299, 551, 551, 551, 299, 535, 551, 551, 299, 299, 299, 299] ++ tail) = some tail from by
      intro tail
      rfl) suffix15837
  | decide +kernel

theorem ok_root_3_10_9_b24_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.l T3_3.l.r T4_10.l.l T5_9.l.l suffix15837 = some suffix15868 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.l T3_3.l.r T4_10.l.l T5_9.l.l ([0, 169818714068219714, 299, 299, 299, 142718088930916106, 6844531408263522, 214890418389644858, 5567423100593258, 327, 299, 299, 299, 593645502319293618, 327, 327, 299, 21, 7099373166926322, 97857936939808730, 999, 21, 70757311810893722, 999, 413448414324323938, 250839127614814218, 551, 551, 214740099315791818, 503643938410722658, 999] ++ tail) = some tail from by
      intro tail
      rfl) suffix15868
  | decide +kernel

theorem ok_root_3_10_9_b24_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.l T3_3.l.r T4_10.l.l T5_9.l.r suffix15868 = some suffix15901 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.l T3_3.l.r T4_10.l.l T5_9.l.r ([0, 299, 5097876929101454, 299, 299, 5982287291939794, 5071686143032878, 299, 999, 299, 299, 299, 299, 327, 327, 299, 299, 6448239456533442, 5761947156438414, 999, 999, 6395634671901570, 5718147029597518, 999, 999, 70096656569203186, 6342300049234930, 327, 327, 33988857938573754, 6254545260624818, 327, 327] ++ tail) = some tail from by
      intro tail
      rfl) suffix15901
  | decide +kernel

theorem ok_root_3_10_9_b24_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.l T3_3.l.r T4_10.l.r T5_9.l.l suffix15901 = some suffix15934 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.l T3_3.l.r T4_10.l.r T5_9.l.l ([0, 299, 299, 551, 299, 582534452319655054, 299, 1651712751420818078, 999, 299, 299, 299, 299, 1238488334561267870, 299, 551, 299, 551, 551, 551, 551, 124968036397479666, 999, 179377162246157722, 999, 551, 551, 551, 551, 675115413314466850, 999, 551, 551] ++ tail) = some tail from by
      intro tail
      rfl) suffix15934
  | decide +kernel

theorem ok_root_3_10_9_b24_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.l T3_3.l.r T4_10.l.r T5_9.l.r suffix15934 = some suffix15967 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.l T3_3.l.r T4_10.l.r T5_9.l.r ([0, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 551, 999, 551, 551, 999, 999, 999, 999, 299, 299, 299, 299, 327, 327, 551, 327] ++ tail) = some tail from by
      intro tail
      rfl) suffix15967
  | decide +kernel

theorem ok_root_3_10_9_b24_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.r T3_3.l.l T4_10.l.l T5_9.l.l suffix15967 = some suffix16000 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.r T3_3.l.l T4_10.l.l T5_9.l.l ([0, 327, 299, 299, 299, 327, 299, 299, 299, 327, 327, 327, 327, 327, 327, 327, 299, 551, 551, 551, 551, 801215335788180722, 327, 551, 327, 1152900683700106190, 1035481316226757898, 551, 551, 1143849650034307934, 327, 551, 327] ++ tail) = some tail from by
      intro tail
      rfl) suffix16000
  | decide +kernel

theorem ok_root_3_10_9_b24_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.r T3_3.l.l T4_10.l.l T5_9.l.r suffix16000 = some suffix16033 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.r T3_3.l.l T4_10.l.l T5_9.l.r ([0, 299, 327, 299, 299, 299, 299, 299, 299, 327, 327, 299, 327, 327, 327, 299, 299, 535, 535, 535, 535, 327, 327, 327, 327, 535, 535, 327, 327, 327, 327, 327, 327] ++ tail) = some tail from by
      intro tail
      rfl) suffix16033
  | decide +kernel

theorem ok_root_3_10_9_b24_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.r T3_3.l.l T4_10.l.r T5_9.l.l suffix16033 = some suffix16066 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.r T3_3.l.l T4_10.l.r T5_9.l.l ([0, 299, 299, 551, 299, 299, 299, 299, 299, 327, 299, 551, 327, 327, 299, 327, 299, 551, 551, 551, 551, 551, 327, 551, 551, 551, 551, 551, 551, 551, 327, 551, 327] ++ tail) = some tail from by
      intro tail
      rfl) suffix16066
  | decide +kernel

theorem ok_root_3_10_9_b24_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.r T3_3.l.l T4_10.l.r T5_9.l.r suffix16066 = some suffix16099 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.r T3_3.l.l T4_10.l.r T5_9.l.r ([0, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 535, 535, 551, 535, 299, 299, 299, 299, 327, 327, 535, 535, 327, 327, 327, 327] ++ tail) = some tail from by
      intro tail
      rfl) suffix16099
  | decide +kernel

theorem ok_root_3_10_9_b24_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.r T3_3.l.r T4_10.l.l T5_9.l.l suffix16099 = some suffix16129 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.r T3_3.l.r T4_10.l.l T5_9.l.l ([0, 327, 327, 327, 299, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 783148298193073306, 327, 551, 327, 327, 927483791943922502, 327, 5, 327, 327, 327, 327, 327, 327] ++ tail) = some tail from by
      intro tail
      rfl) suffix16129
  | decide +kernel

theorem ok_root_3_10_9_b24_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.r T3_3.l.r T4_10.l.l T5_9.l.r suffix16129 = some suffix16162 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.r T3_3.l.r T4_10.l.l T5_9.l.r ([0, 299, 327, 299, 299, 327, 327, 299, 299, 327, 327, 299, 299, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327] ++ tail) = some tail from by
      intro tail
      rfl) suffix16162
  | decide +kernel

theorem ok_root_3_10_9_b24_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.r T3_3.l.r T4_10.l.r T5_9.l.l suffix16162 = some suffix16195 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.r T3_3.l.r T4_10.l.r T5_9.l.l ([0, 299, 299, 327, 299, 327, 299, 327, 299, 327, 299, 327, 299, 327, 327, 327, 327, 551, 327, 551, 327, 1274516496109613598, 327, 551, 327, 327, 327, 551, 327, 327, 327, 551, 327] ++ tail) = some tail from by
      intro tail
      rfl) suffix16195
  | decide +kernel

theorem ok_root_3_10_9_b24_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.r T3_3.l.r T4_10.l.r T5_9.l.r suffix16195 = some suffix16228 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.r T3_3.l.r T4_10.l.r T5_9.l.r ([0, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 327, 327, 327, 299, 327, 327, 327, 299, 327, 327, 327, 327] ++ tail) = some tail from by
      intro tail
      rfl) suffix16228
  | decide +kernel

theorem ok_root_3_10_9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_3.l.v).add T4_10.l.v).add T5_9.l.v) T1_8.r T2_1.r T3_3.l T4_10.l T5_9.l suffix15188 = some suffix16228 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_1.r T3_3.l T4_10.l T5_9.l suffix15189 = some suffix16228
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15705)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15450)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15321)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15255)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15222)
            · exact ok_root_3_10_9_b24_b0
            · exact ok_root_3_10_9_b24_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15288)
            · exact ok_root_3_10_9_b24_b2
            · exact ok_root_3_10_9_b24_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15386)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15353)
            · exact ok_root_3_10_9_b24_b4
            · exact ok_root_3_10_9_b24_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15417)
            · exact ok_root_3_10_9_b24_b6
            · exact ok_root_3_10_9_b24_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15582)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15516)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15483)
            · exact ok_root_3_10_9_b24_b8
            · exact ok_root_3_10_9_b24_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15549)
            · exact ok_root_3_10_9_b24_b10
            · exact ok_root_3_10_9_b24_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15642)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15609)
            · exact ok_root_3_10_9_b24_b12
            · exact ok_root_3_10_9_b24_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15672)
            · exact ok_root_3_10_9_b24_b14
            · exact ok_root_3_10_9_b24_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15967)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15837)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15771)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15738)
            · exact ok_root_3_10_9_b24_b16
            · exact ok_root_3_10_9_b24_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15804)
            · exact ok_root_3_10_9_b24_b18
            · exact ok_root_3_10_9_b24_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15901)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15868)
            · exact ok_root_3_10_9_b24_b20
            · exact ok_root_3_10_9_b24_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15934)
            · exact ok_root_3_10_9_b24_b22
            · exact ok_root_3_10_9_b24_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16099)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16033)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16000)
            · exact ok_root_3_10_9_b24_b24
            · exact ok_root_3_10_9_b24_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16066)
            · exact ok_root_3_10_9_b24_b26
            · exact ok_root_3_10_9_b24_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16162)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16129)
            · exact ok_root_3_10_9_b24_b28
            · exact ok_root_3_10_9_b24_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16195)
            · exact ok_root_3_10_9_b24_b30
            · exact ok_root_3_10_9_b24_b31

theorem ok_root_3_10_9_b25_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.r.l.v) T1_8.r.l T2_1.r.l T3_3.l.l T4_10.l.l T5_9.r.l suffix16229 = some suffix16262 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.r.l.v) T1_8.r.l T2_1.r.l T3_3.l.l T4_10.l.l T5_9.r.l ([0, 299, 1837474742129241478, 299, 2260813536380226838, 299, 9, 299, 2206770357998185726, 299, 535, 299, 535, 299, 1747402577917586710, 299, 299, 299, 1360092683647094366, 299, 1864496365621251518, 299, 1360092812420632102, 299, 1837474827944676766, 299, 535, 299, 535, 299, 1170967617153379854, 299, 1801445850663030134] ++ tail) = some tail from by
      intro tail
      rfl) suffix16262
  | decide +kernel

theorem ok_root_3_10_9_b25_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.r.r.v) T1_8.r.l T2_1.r.l T3_3.l.l T4_10.l.l T5_9.r.r suffix16262 = some suffix16263 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.r.r.v) T1_8.r.l T2_1.r.l T3_3.l.l T4_10.l.l T5_9.r.r ([2377906362574105586] ++ tail) = some tail from by
      intro tail
      rfl) suffix16263
  | decide +kernel

theorem ok_root_3_10_9_b25_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.r.l.v) T1_8.r.l T2_1.r.l T3_3.l.l T4_10.l.r T5_9.r.l suffix16263 = some suffix16296 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.r.l.v) T1_8.r.l T2_1.r.l T3_3.l.l T4_10.l.r T5_9.r.l ([0, 299, 2612094667924204734, 299, 2909332543852182638, 299, 299, 299, 17, 299, 299, 299, 595, 299, 299, 299, 299, 299, 2269820752789622078, 299, 2612094667915795670, 299, 2233791972917046574, 299, 17, 299, 535, 299, 595, 299, 299, 299, 299] ++ tail) = some tail from by
      intro tail
      rfl) suffix16296
  | decide +kernel

theorem ok_root_3_10_9_b25_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.r.r.v) T1_8.r.l T2_1.r.l T3_3.l.l T4_10.l.r T5_9.r.r suffix16296 = some suffix16297 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.r.r.v) T1_8.r.l T2_1.r.l T3_3.l.l T4_10.l.r T5_9.r.r ([2810252690868988890] ++ tail) = some tail from by
      intro tail
      rfl) suffix16297
  | decide +kernel

theorem ok_root_3_10_9_b25_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.r.l.v) T1_8.r.l T2_1.r.l T3_3.l.r T4_10.l.l T5_9.r.l suffix16297 = some suffix16326 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.r.l.v) T1_8.r.l T2_1.r.l T3_3.l.r T4_10.l.l T5_9.r.l ([0, 299, 9, 299, 17, 299, 299, 1702366676066118878, 299, 327, 327, 9, 299, 327, 1067358759399493190, 9, 299, 17, 1031330065401073158, 1630309288001973630, 17, 299, 1161934201351163342, 299, 327, 327, 1161934351591140742, 299, 327] ++ tail) = some tail from by
      intro tail
      rfl) suffix16326
  | decide +kernel

theorem ok_root_3_10_9_b25_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.r.r.v) T1_8.r.l T2_1.r.l T3_3.l.r T4_10.l.l T5_9.r.r suffix16326 = some suffix16327 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.r.r.v) T1_8.r.l T2_1.r.l T3_3.l.r T4_10.l.l T5_9.r.r ([2215777179472644890] ++ tail) = some tail from by
      intro tail
      rfl) suffix16327
  | decide +kernel

theorem ok_root_3_10_9_b25_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.r.l.v) T1_8.r.l T2_1.r.l T3_3.l.r T4_10.l.r T5_9.r.l suffix16327 = some suffix16358 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.r.l.v) T1_8.r.l T2_1.r.l T3_3.l.r T4_10.l.r T5_9.r.l ([0, 299, 17, 299, 17, 299, 299, 299, 299, 299, 299, 299, 327, 299, 17, 299, 17, 299, 17, 299, 17, 299, 17, 299, 299, 299, 299, 299, 327, 299, 327] ++ tail) = some tail from by
      intro tail
      rfl) suffix16358
  | decide +kernel

theorem ok_root_3_10_9_b25_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.r.r.v) T1_8.r.l T2_1.r.l T3_3.l.r T4_10.l.r T5_9.r.r suffix16358 = some suffix16359 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.r.r.v) T1_8.r.l T2_1.r.l T3_3.l.r T4_10.l.r T5_9.r.r ([2612094461741239082] ++ tail) = some tail from by
      intro tail
      rfl) suffix16359
  | decide +kernel

theorem ok_root_3_10_9_b25_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.r.l.v) T1_8.r.l T2_1.r.r T3_3.l.l T4_10.l.l T5_9.r.l suffix16359 = some suffix16392 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.r.l.v) T1_8.r.l T2_1.r.r T3_3.l.l T4_10.l.l T5_9.r.l ([0, 299, 535, 299, 535, 299, 327, 299, 327, 327, 535, 299, 327, 327, 327, 299, 327, 327, 535, 299, 535, 299, 327, 299, 327, 327, 535, 327, 327, 327, 327, 299, 327] ++ tail) = some tail from by
      intro tail
      rfl) suffix16392
  | decide +kernel

theorem ok_root_3_10_9_b25_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.r.r.v) T1_8.r.l T2_1.r.r T3_3.l.l T4_10.l.l T5_9.r.r suffix16392 = some suffix16393 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.r.r.v) T1_8.r.l T2_1.r.r T3_3.l.l T4_10.l.l T5_9.r.r ([2855779649812883922] ++ tail) = some tail from by
      intro tail
      rfl) suffix16393
  | decide +kernel

theorem ok_root_3_10_9_b25_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.r.l.v) T1_8.r.l T2_1.r.r T3_3.l.l T4_10.l.r T5_9.r.l suffix16393 = some suffix16426 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.r.l.v) T1_8.r.l T2_1.r.r T3_3.l.l T4_10.l.r T5_9.r.l ([0, 299, 535, 299, 595, 299, 299, 299, 299, 299, 327, 299, 535, 299, 327, 299, 327, 299, 535, 299, 535, 299, 299, 299, 299, 299, 327, 299, 535, 299, 327, 299, 327] ++ tail) = some tail from by
      intro tail
      rfl) suffix16426
  | decide +kernel

theorem ok_root_3_10_9_b25_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.r.r.v) T1_8.r.l T2_1.r.r T3_3.l.l T4_10.l.r T5_9.r.r suffix16426 = some suffix16458 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.r.r.v) T1_8.r.l T2_1.r.r T3_3.l.l T4_10.l.r T5_9.r.r ([0, 2900325069912620078, 2774224220233628734, 595, 2774224254551464974, 2666137820553407518, 3116498246953401306, 17, 535, 3089476142693620698, 595, 3440757523236461482, 3161533848342010698, 2918339356811844522, 595, 3251606244397915026, 535, 2395921387863043270, 535, 2738195440369351782, 2377907040851258534, 2341878252413897878, 595, 2666137837708069966, 535, 535, 535, 595, 327, 2485993251645410382, 595, 595] ++ tail) = some tail from by
      intro tail
      rfl) suffix16458
  | decide +kernel

theorem ok_root_3_10_9_b25_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.r.l.v) T1_8.r.l T2_1.r.r T3_3.l.r T4_10.l.l T5_9.r.l suffix16458 = some suffix16491 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.r.l.v) T1_8.r.l T2_1.r.r T3_3.l.r T4_10.l.l T5_9.r.l ([0, 299, 327, 299, 327, 327, 327, 299, 327, 327, 327, 299, 327, 327, 327, 327, 327, 327, 327, 299, 327, 327, 327, 299, 327, 327, 327, 299, 327, 327, 327, 327, 327] ++ tail) = some tail from by
      intro tail
      rfl) suffix16491
  | decide +kernel

theorem ok_root_3_10_9_b25_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.r.r.v) T1_8.r.l T2_1.r.r T3_3.l.r T4_10.l.l T5_9.r.r suffix16491 = some suffix16492 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.r.r.v) T1_8.r.l T2_1.r.r T3_3.l.r T4_10.l.l T5_9.r.r ([2585142073886197994] ++ tail) = some tail from by
      intro tail
      rfl) suffix16492
  | decide +kernel

theorem ok_root_3_10_9_b25_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.r.l.v) T1_8.r.l T2_1.r.r T3_3.l.r T4_10.l.r T5_9.r.l suffix16492 = some suffix16525 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.r.l.v) T1_8.r.l T2_1.r.r T3_3.l.r T4_10.l.r T5_9.r.l ([0, 299, 299, 299, 299, 299, 327, 299, 327, 299, 327, 299, 327, 299, 327, 299, 327, 299, 299, 299, 299, 299, 327, 299, 299, 299, 327, 299, 299, 299, 327, 299, 327] ++ tail) = some tail from by
      intro tail
      rfl) suffix16525
  | decide +kernel

theorem ok_root_3_10_9_b25_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.r.r.v) T1_8.r.l T2_1.r.r T3_3.l.r T4_10.l.r T5_9.r.r suffix16525 = some suffix16555 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.r.r.v) T1_8.r.l T2_1.r.r T3_3.l.r T4_10.l.r T5_9.r.r ([0, 2675145045552827386, 17, 17, 327, 17, 327, 2774224168702626698, 327, 3089476580495022970, 327, 17, 327, 17, 327, 17, 595, 17, 327, 17, 327, 17, 327, 2395921353520286734, 327, 2783231445199563738, 327, 2323863819561667562, 327, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix16555
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay08_01
