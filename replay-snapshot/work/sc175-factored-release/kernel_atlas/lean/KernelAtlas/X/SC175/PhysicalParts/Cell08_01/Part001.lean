import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell08_01.Part000

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay08_01
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_1_4_10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_1.r.v).add T4_4.r.v).add T5_10.r.v) T1_8.r T2_1.r T3_1.r T4_4.r T5_10.r suffix1061 = some suffix1098 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_1.r.v).add T4_4.r.v).add T5_10.r.v) T1_8.r T2_1.r T3_1.r T4_4.r T5_10.r ([0, 1615009394848759814, 0, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 3546927761865379990, 1244674817935238978, 1041979634606366950, 0, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 1210098072049385654, 3699152947301102550] ++ tail) = some tail from by
      intro tail
      rfl) suffix1098
  | decide +kernel

theorem ok_root_1_4_10 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_1.v).add T3_1.v).add T4_4.v).add T5_10.v) T1_8 T2_1 T3_1 T4_4 T5_10 suffix326 = some suffix1098 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_8 T2_1 T3_1 T4_4 T5_10 suffix327 = some suffix1098
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix524)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix332)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix331)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix331)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix328)
            · exact ok_root_1_4_10_b0
            · exact ok_root_1_4_10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix331)
            · exact ok_root_1_4_10_b2
            · exact ok_root_1_4_10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix332)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix331)
            · exact ok_root_1_4_10_b4
            · exact ok_root_1_4_10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix332)
            · exact ok_root_1_4_10_b6
            · exact ok_root_1_4_10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix468)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix465)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix340)
            · exact ok_root_1_4_10_b8
            · exact ok_root_1_4_10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix465)
            · exact ok_root_1_4_10_b10
            · exact ok_root_1_4_10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix522)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix469)
            · exact ok_root_1_4_10_b12
            · exact ok_root_1_4_10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix522)
            · exact ok_root_1_4_10_b14
            · exact ok_root_1_4_10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix530)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix529)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix528)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix524)
            · exact ok_root_1_4_10_b16
            · exact ok_root_1_4_10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix528)
            · exact ok_root_1_4_10_b18
            · exact ok_root_1_4_10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix530)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix529)
            · exact ok_root_1_4_10_b20
            · exact ok_root_1_4_10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix530)
            · exact ok_root_1_4_10_b22
            · exact ok_root_1_4_10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix893)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix832)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix538)
            · exact ok_root_1_4_10_b24
            · exact ok_root_1_4_10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix833)
            · exact ok_root_1_4_10_b26
            · exact ok_root_1_4_10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1061)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix894)
            · exact ok_root_1_4_10_b28
            · exact ok_root_1_4_10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1061)
            · exact ok_root_1_4_10_b30
            · exact ok_root_1_4_10_b31

theorem ok_root_1_4_11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_1.l.v).add T4_4.l.v).add T5_11.l.v) T1_8.l T2_1.l T3_1.l T4_4.l T5_11.l suffix1099 = some suffix1103 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_1.l.v).add T4_4.l.v).add T5_11.l.v) T1_8.l T2_1.l T3_1.l T4_4.l T5_11.l ([0, 439324575747021902, 700277627818089830, 1024782515874831926] ++ tail) = some tail from by
      intro tail
      rfl) suffix1103
  | decide +kernel

theorem ok_root_1_4_11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_1.l.v).add T4_4.l.v).add T5_11.r.v) T1_8.l T2_1.l T3_1.l T4_4.l T5_11.r suffix1103 = some suffix1104 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_1.l.v).add T4_4.l.v).add T5_11.r.v) T1_8.l T2_1.l T3_1.l T4_4.l T5_11.r ([1524769107696689062] ++ tail) = some tail from by
      intro tail
      rfl) suffix1104
  | decide +kernel

theorem ok_root_1_4_11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_1.l.v).add T4_4.r.v).add T5_11.l.v) T1_8.l T2_1.l T3_1.l T4_4.r T5_11.l suffix1104 = some suffix1104 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_1.l.v).add T4_4.r.v).add T5_11.l.v) T1_8.l T2_1.l T3_1.l T4_4.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1104
  | decide +kernel

theorem ok_root_1_4_11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_1.l.v).add T4_4.r.v).add T5_11.r.v) T1_8.l T2_1.l T3_1.l T4_4.r T5_11.r suffix1104 = some suffix1104 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_1.l.v).add T4_4.r.v).add T5_11.r.v) T1_8.l T2_1.l T3_1.l T4_4.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1104
  | decide +kernel

theorem ok_root_1_4_11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_1.r.v).add T4_4.l.v).add T5_11.l.v) T1_8.l T2_1.l T3_1.r T4_4.l T5_11.l suffix1104 = some suffix1106 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_1.r.v).add T4_4.l.v).add T5_11.l.v) T1_8.l T2_1.l T3_1.r T4_4.l T5_11.l ([0, 2190139296085614470] ++ tail) = some tail from by
      intro tail
      rfl) suffix1106
  | decide +kernel

theorem ok_root_1_4_11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_1.r.v).add T4_4.l.v).add T5_11.r.v) T1_8.l T2_1.l T3_1.r T4_4.l T5_11.r suffix1106 = some suffix1107 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_1.r.v).add T4_4.l.v).add T5_11.r.v) T1_8.l T2_1.l T3_1.r T4_4.l T5_11.r ([2731565122678353206] ++ tail) = some tail from by
      intro tail
      rfl) suffix1107
  | decide +kernel

theorem ok_root_1_4_11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_1.r.v).add T4_4.r.v).add T5_11.l.v) T1_8.l T2_1.l T3_1.r T4_4.r T5_11.l suffix1107 = some suffix1107 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_1.r.v).add T4_4.r.v).add T5_11.l.v) T1_8.l T2_1.l T3_1.r T4_4.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1107
  | decide +kernel

theorem ok_root_1_4_11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_1.r.v).add T4_4.r.v).add T5_11.r.v) T1_8.l T2_1.l T3_1.r T4_4.r T5_11.r suffix1107 = some suffix1107 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_1.r.v).add T4_4.r.v).add T5_11.r.v) T1_8.l T2_1.l T3_1.r T4_4.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1107
  | decide +kernel

theorem ok_root_1_4_11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_1.l.v).add T4_4.l.v).add T5_11.l.v) T1_8.l T2_1.r T3_1.l T4_4.l T5_11.l suffix1107 = some suffix1228 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_1.l.v).add T4_4.l.v).add T5_11.l.v) T1_8.l T2_1.r T3_1.l T4_4.l T5_11.l ([0, 5, 1070021604047591994, 5, 1245697392821410066, 5, 953847206069146898, 601471891873471362, 817732316972456962, 241641284534540754, 520890480175618746, 0, 675, 675, 675, 675, 675, 675, 9, 575276878093359170, 675, 675, 675, 675, 675, 675, 457840240036420178, 675, 675, 675, 675, 675, 675, 675, 675, 1105891701794282718, 403981303629748434, 782388555153414810, 817653564477282994, 5, 493869354950072522, 737080974650644938, 0, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 335, 631, 631, 631, 631, 631, 631, 631, 335, 631, 0, 631, 675, 631, 675, 675, 675, 675, 675, 675, 675, 631, 631, 631, 631, 631, 631, 0, 296296031933437546, 404311951074662146, 631, 422994320673477714, 631, 631, 215758910152250270, 631, 631, 631, 631, 335, 675, 335, 170423812121171410, 335, 675, 335, 423249111253521054, 335, 631, 335, 675, 335, 631, 335, 631, 1958213660539099270] ++ tail) = some tail from by
      intro tail
      rfl) suffix1228
  | decide +kernel

theorem ok_root_1_4_11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_1.l.v).add T4_4.l.v).add T5_11.r.v) T1_8.l T2_1.r T3_1.l T4_4.l T5_11.r suffix1228 = some suffix1232 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_1.l.v).add T4_4.l.v).add T5_11.r.v) T1_8.l T2_1.r T3_1.l T4_4.l T5_11.r ([0, 5, 5, 1237370675434363546] ++ tail) = some tail from by
      intro tail
      rfl) suffix1232
  | decide +kernel

theorem ok_root_1_4_11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_1.l.v).add T4_4.r.v).add T5_11.l.v) T1_8.l T2_1.r T3_1.l T4_4.r T5_11.l suffix1232 = some suffix1236 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_1.l.v).add T4_4.r.v).add T5_11.l.v) T1_8.l T2_1.r T3_1.l T4_4.r T5_11.l ([0, 107100773006972450, 683921267837358822, 792253373972976842] ++ tail) = some tail from by
      intro tail
      rfl) suffix1236
  | decide +kernel

theorem ok_root_1_4_11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_1.l.v).add T4_4.r.v).add T5_11.r.v) T1_8.l T2_1.r T3_1.l T4_4.r T5_11.r suffix1236 = some suffix1236 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_1.l.v).add T4_4.r.v).add T5_11.r.v) T1_8.l T2_1.r T3_1.l T4_4.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1236
  | decide +kernel

theorem ok_root_1_4_11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_1.r.v).add T4_4.l.v).add T5_11.l.v) T1_8.l T2_1.r T3_1.r T4_4.l T5_11.l suffix1236 = some suffix1345 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_1.r.v).add T4_4.l.v).add T5_11.l.v) T1_8.l T2_1.r T3_1.r T4_4.l T5_11.l ([0, 2029303813210749386, 3186003437339354822, 2417184787505617562, 2318778651842535710, 3631375787699975714, 2091210531217653134, 2461252388729265918, 2164815601973372450, 2480093619824494754, 3460444574662207722, 3298737200323643778, 0, 631, 631, 631, 631, 631, 3253877126564186250, 9, 3010098937153386418, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 335, 631, 3342204551717521654, 3608145220128660038, 2838373109434009502, 3018754258327623830, 631, 631, 335, 631, 631, 631, 335, 631, 0, 5, 1211201775563101618, 631, 631, 631, 631, 675, 675, 675, 675, 3563781075042126982, 3221697321398655406, 3456235864706054906, 631, 631, 631, 631, 631, 3600144123386186790, 631, 631, 0, 9, 631, 631, 631, 631, 335, 675, 9, 335, 2604836530456692590, 335, 631, 335, 335, 335, 631, 335, 335, 0, 631, 675, 1850975495434429334, 1941047814324379734, 3110667935860630494, 3128585577179088066, 631, 631, 631, 2040126954469458118, 631, 3425322055909058730, 3066040958134821230, 3083905822882562718, 3851352811326654230, 4414781331478194482, 0, 9, 335, 631, 9, 3199632167434122958] ++ tail) = some tail from by
      intro tail
      rfl) suffix1345
  | decide +kernel

theorem ok_root_1_4_11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_1.r.v).add T4_4.l.v).add T5_11.r.v) T1_8.l T2_1.r T3_1.r T4_4.l T5_11.r suffix1345 = some suffix1351 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_1.r.v).add T4_4.l.v).add T5_11.r.v) T1_8.l T2_1.r T3_1.r T4_4.l T5_11.r ([0, 2650711435643088318, 2795072914373402142, 2714474314079004858, 3317050665769371986, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1351
  | decide +kernel

theorem ok_root_1_4_11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_1.r.v).add T4_4.r.v).add T5_11.l.v) T1_8.l T2_1.r T3_1.r T4_4.r T5_11.l suffix1351 = some suffix1354 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_1.r.v).add T4_4.r.v).add T5_11.l.v) T1_8.l T2_1.r T3_1.r T4_4.r T5_11.l ([0, 2255675420187754502, 2544072002816123486] ++ tail) = some tail from by
      intro tail
      rfl) suffix1354
  | decide +kernel

theorem ok_root_1_4_11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_1.r.v).add T4_4.r.v).add T5_11.r.v) T1_8.l T2_1.r T3_1.r T4_4.r T5_11.r suffix1354 = some suffix1355 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_1.r.v).add T4_4.r.v).add T5_11.r.v) T1_8.l T2_1.r T3_1.r T4_4.r T5_11.r ([2120390826789951154] ++ tail) = some tail from by
      intro tail
      rfl) suffix1355
  | decide +kernel

theorem ok_root_1_4_11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_1.l.v).add T4_4.l.v).add T5_11.l.v) T1_8.r T2_1.l T3_1.l T4_4.l T5_11.l suffix1355 = some suffix1356 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_1.l.v).add T4_4.l.v).add T5_11.l.v) T1_8.r T2_1.l T3_1.l T4_4.l T5_11.l ([609398830723919690] ++ tail) = some tail from by
      intro tail
      rfl) suffix1356
  | decide +kernel

theorem ok_root_1_4_11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_1.l.v).add T4_4.l.v).add T5_11.r.v) T1_8.r T2_1.l T3_1.l T4_4.l T5_11.r suffix1356 = some suffix1357 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_1.l.v).add T4_4.l.v).add T5_11.r.v) T1_8.r T2_1.l T3_1.l T4_4.l T5_11.r ([1200413108670521342] ++ tail) = some tail from by
      intro tail
      rfl) suffix1357
  | decide +kernel

theorem ok_root_1_4_11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_1.l.v).add T4_4.r.v).add T5_11.l.v) T1_8.r T2_1.l T3_1.l T4_4.r T5_11.l suffix1357 = some suffix1358 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_1.l.v).add T4_4.r.v).add T5_11.l.v) T1_8.r T2_1.l T3_1.l T4_4.r T5_11.l ([7021261512412622] ++ tail) = some tail from by
      intro tail
      rfl) suffix1358
  | decide +kernel

theorem ok_root_1_4_11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_1.l.v).add T4_4.r.v).add T5_11.r.v) T1_8.r T2_1.l T3_1.l T4_4.r T5_11.r suffix1358 = some suffix1359 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_1.l.v).add T4_4.r.v).add T5_11.r.v) T1_8.r T2_1.l T3_1.l T4_4.r T5_11.r ([700943953071972350] ++ tail) = some tail from by
      intro tail
      rfl) suffix1359
  | decide +kernel

theorem ok_root_1_4_11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_1.r.v).add T4_4.l.v).add T5_11.l.v) T1_8.r T2_1.l T3_1.r T4_4.l T5_11.l suffix1359 = some suffix1364 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_1.r.v).add T4_4.l.v).add T5_11.l.v) T1_8.r T2_1.l T3_1.r T4_4.l T5_11.l ([0, 2360498313848614910, 2559469700163129342, 2603982886686191614, 2478633467691355670] ++ tail) = some tail from by
      intro tail
      rfl) suffix1364
  | decide +kernel

theorem ok_root_1_4_11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_1.r.v).add T4_4.l.v).add T5_11.r.v) T1_8.r T2_1.l T3_1.r T4_4.l T5_11.r suffix1364 = some suffix1365 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_1.r.v).add T4_4.l.v).add T5_11.r.v) T1_8.r T2_1.l T3_1.r T4_4.l T5_11.r ([2542229220266601902] ++ tail) = some tail from by
      intro tail
      rfl) suffix1365
  | decide +kernel

theorem ok_root_1_4_11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_1.r.v).add T4_4.r.v).add T5_11.l.v) T1_8.r T2_1.l T3_1.r T4_4.r T5_11.l suffix1365 = some suffix1366 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_1.r.v).add T4_4.r.v).add T5_11.l.v) T1_8.r T2_1.l T3_1.r T4_4.r T5_11.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1366
  | decide +kernel

theorem ok_root_1_4_11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_1.r.v).add T4_4.r.v).add T5_11.r.v) T1_8.r T2_1.l T3_1.r T4_4.r T5_11.r suffix1366 = some suffix1367 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_1.r.v).add T4_4.r.v).add T5_11.r.v) T1_8.r T2_1.l T3_1.r T4_4.r T5_11.r ([2362454670903045074] ++ tail) = some tail from by
      intro tail
      rfl) suffix1367
  | decide +kernel

theorem ok_root_1_4_11_b24_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_11.l.l.v) T1_8.r.l T2_1.r.l T3_1.l.l T4_4.l.l T5_11.l.l suffix1368 = some suffix1369 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_11.l.l.v) T1_8.r.l T2_1.r.l T3_1.l.l T4_4.l.l T5_11.l.l ([285938683381554470] ++ tail) = some tail from by
      intro tail
      rfl) suffix1369
  | decide +kernel

theorem ok_root_1_4_11_b24_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_11.l.r.v) T1_8.r.l T2_1.r.l T3_1.l.l T4_4.l.l T5_11.l.r suffix1369 = some suffix1370 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_11.l.r.v) T1_8.r.l T2_1.r.l T3_1.l.l T4_4.l.l T5_11.l.r ([556330196228119910] ++ tail) = some tail from by
      intro tail
      rfl) suffix1370
  | decide +kernel

theorem ok_root_1_4_11_b24_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_11.l.l.v) T1_8.r.l T2_1.r.l T3_1.l.l T4_4.l.r T5_11.l.l suffix1370 = some suffix1371 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_11.l.l.v) T1_8.r.l T2_1.r.l T3_1.l.l T4_4.l.r T5_11.l.l ([7181527922383730] ++ tail) = some tail from by
      intro tail
      rfl) suffix1371
  | decide +kernel

theorem ok_root_1_4_11_b24_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_11.l.r.v) T1_8.r.l T2_1.r.l T3_1.l.l T4_4.l.r T5_11.l.r suffix1371 = some suffix1372 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_11.l.r.v) T1_8.r.l T2_1.r.l T3_1.l.l T4_4.l.r T5_11.l.r ([196446760745311310] ++ tail) = some tail from by
      intro tail
      rfl) suffix1372
  | decide +kernel

theorem ok_root_1_4_11_b24_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_11.l.l.v) T1_8.r.l T2_1.r.l T3_1.l.r T4_4.l.l T5_11.l.l suffix1372 = some suffix1373 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_11.l.l.v) T1_8.r.l T2_1.r.l T3_1.l.r T4_4.l.l T5_11.l.l ([1415020367718547010] ++ tail) = some tail from by
      intro tail
      rfl) suffix1373
  | decide +kernel

theorem ok_root_1_4_11_b24_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_11.l.r.v) T1_8.r.l T2_1.r.l T3_1.l.r T4_4.l.l T5_11.l.r suffix1373 = some suffix1374 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_11.l.r.v) T1_8.r.l T2_1.r.l T3_1.l.r T4_4.l.l T5_11.l.r ([1798722909888790526] ++ tail) = some tail from by
      intro tail
      rfl) suffix1374
  | decide +kernel

theorem ok_root_1_4_11_b24_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_11.l.l.v) T1_8.r.l T2_1.r.l T3_1.l.r T4_4.l.r T5_11.l.l suffix1374 = some suffix1401 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_11.l.l.v) T1_8.r.l T2_1.r.l T3_1.l.r T4_4.l.r T5_11.l.l ([0, 7595193368893826, 88659892130290146, 151982330645322034, 335, 675, 335, 8048020671182730, 335, 675, 335, 62741393356944594, 7208259484293930, 675, 7656577058502914, 731, 7049569355611082, 16170971798969470, 8064835820648522, 335, 675, 335, 675, 335, 675, 335, 675] ++ tail) = some tail from by
      intro tail
      rfl) suffix1401
  | decide +kernel

theorem ok_root_1_4_11_b24_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_11.l.r.v) T1_8.r.l T2_1.r.l T3_1.l.r T4_4.l.r T5_11.l.r suffix1401 = some suffix1423 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_11.l.r.v) T1_8.r.l T2_1.r.l T3_1.l.r T4_4.l.r T5_11.l.r ([0, 205744557453744690, 305126446148360642, 675, 675, 116107903131195378, 675, 675, 152874726618830186, 731, 205445541570550798, 196402625690737894, 349603872886496598, 8222933642156258, 675, 675, 675, 731, 675, 675, 675, 731] ++ tail) = some tail from by
      intro tail
      rfl) suffix1423
  | decide +kernel

theorem ok_root_1_4_11_b24_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_11.l.l.v) T1_8.r.l T2_1.r.r T3_1.l.l T4_4.l.l T5_11.l.l suffix1423 = some suffix1424 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_11.l.l.v) T1_8.r.l T2_1.r.r T3_1.l.l T4_4.l.l T5_11.l.l ([538149170142256206] ++ tail) = some tail from by
      intro tail
      rfl) suffix1424
  | decide +kernel

theorem ok_root_1_4_11_b24_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_11.l.r.v) T1_8.r.l T2_1.r.r T3_1.l.l T4_4.l.l T5_11.l.r suffix1424 = some suffix1425 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_11.l.r.v) T1_8.r.l T2_1.r.r T3_1.l.l T4_4.l.l T5_11.l.r ([772511903149726886] ++ tail) = some tail from by
      intro tail
      rfl) suffix1425
  | decide +kernel

theorem ok_root_1_4_11_b24_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_11.l.l.v) T1_8.r.l T2_1.r.r T3_1.l.l T4_4.l.r T5_11.l.l suffix1425 = some suffix1426 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_11.l.l.v) T1_8.r.l T2_1.r.r T3_1.l.l T4_4.l.r T5_11.l.l ([142333746274638482] ++ tail) = some tail from by
      intro tail
      rfl) suffix1426
  | decide +kernel

theorem ok_root_1_4_11_b24_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_11.l.r.v) T1_8.r.l T2_1.r.r T3_1.l.l T4_4.l.r T5_11.l.r suffix1426 = some suffix1427 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_11.l.r.v) T1_8.r.l T2_1.r.r T3_1.l.l T4_4.l.r T5_11.l.r ([439658878720809810] ++ tail) = some tail from by
      intro tail
      rfl) suffix1427
  | decide +kernel

theorem ok_root_1_4_11_b24_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_11.l.l.v) T1_8.r.l T2_1.r.r T3_1.l.r T4_4.l.l T5_11.l.l suffix1427 = some suffix1460 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_11.l.l.v) T1_8.r.l T2_1.r.r T3_1.l.r T4_4.l.l T5_11.l.l ([0, 675, 675, 335, 675, 631, 675, 335, 675, 631, 631, 335, 631, 631, 631, 335, 631, 675, 675, 335, 675, 675, 675, 335, 675, 675, 675, 335, 675, 631, 631, 335, 631] ++ tail) = some tail from by
      intro tail
      rfl) suffix1460
  | decide +kernel

theorem ok_root_1_4_11_b24_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_11.l.r.v) T1_8.r.l T2_1.r.r T3_1.l.r T4_4.l.l T5_11.l.r suffix1460 = some suffix1493 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_11.l.r.v) T1_8.r.l T2_1.r.r T3_1.l.r T4_4.l.l T5_11.l.r ([0, 675, 675, 675, 675, 675, 675, 675, 675, 631, 675, 631, 675, 631, 675, 631, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675] ++ tail) = some tail from by
      intro tail
      rfl) suffix1493
  | decide +kernel

theorem ok_root_1_4_11_b24_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_11.l.l.v) T1_8.r.l T2_1.r.r T3_1.l.r T4_4.l.r T5_11.l.l suffix1493 = some suffix1526 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_11.l.l.v) T1_8.r.l T2_1.r.r T3_1.l.r T4_4.l.r T5_11.l.l ([0, 335, 675, 335, 675, 335, 335, 335, 335, 335, 631, 335, 675, 335, 335, 335, 335, 335, 675, 335, 675, 335, 335, 335, 335, 335, 675, 335, 335, 335, 335, 335, 335] ++ tail) = some tail from by
      intro tail
      rfl) suffix1526
  | decide +kernel

theorem ok_root_1_4_11_b24_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_11.l.r.v) T1_8.r.l T2_1.r.r T3_1.l.r T4_4.l.r T5_11.l.r suffix1526 = some suffix1559 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_11.l.r.v) T1_8.r.l T2_1.r.r T3_1.l.r T4_4.l.r T5_11.l.r ([0, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 631, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675] ++ tail) = some tail from by
      intro tail
      rfl) suffix1559
  | decide +kernel

theorem ok_root_1_4_11_b24_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_11.l.l.v) T1_8.r.r T2_1.r.l T3_1.l.l T4_4.l.l T5_11.l.l suffix1559 = some suffix1560 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_11.l.l.v) T1_8.r.r T2_1.r.l T3_1.l.l T4_4.l.l T5_11.l.l ([6311135053750054] ++ tail) = some tail from by
      intro tail
      rfl) suffix1560
  | decide +kernel

theorem ok_root_1_4_11_b24_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_11.l.r.v) T1_8.r.r T2_1.r.l T3_1.l.l T4_4.l.l T5_11.l.r suffix1560 = some suffix1561 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_11.l.r.v) T1_8.r.r T2_1.r.l T3_1.l.l T4_4.l.l T5_11.l.r ([213757840634945390] ++ tail) = some tail from by
      intro tail
      rfl) suffix1561
  | decide +kernel

theorem ok_root_1_4_11_b24_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_11.l.l.v) T1_8.r.r T2_1.r.l T3_1.l.l T4_4.l.r T5_11.l.l suffix1561 = some suffix1562 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_11.l.l.v) T1_8.r.r T2_1.r.l T3_1.l.l T4_4.l.r T5_11.l.l ([6829649493982398] ++ tail) = some tail from by
      intro tail
      rfl) suffix1562
  | decide +kernel

theorem ok_root_1_4_11_b24_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_11.l.r.v) T1_8.r.r T2_1.r.l T3_1.l.l T4_4.l.r T5_11.l.r suffix1562 = some suffix1563 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_11.l.r.v) T1_8.r.r T2_1.r.l T3_1.l.l T4_4.l.r T5_11.l.r ([7014204230024654] ++ tail) = some tail from by
      intro tail
      rfl) suffix1563
  | decide +kernel

theorem ok_root_1_4_11_b24_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_11.l.l.v) T1_8.r.r T2_1.r.l T3_1.l.r T4_4.l.l T5_11.l.l suffix1563 = some suffix1564 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_11.l.l.v) T1_8.r.r T2_1.r.l T3_1.l.r T4_4.l.l T5_11.l.l ([1270536051841773566] ++ tail) = some tail from by
      intro tail
      rfl) suffix1564
  | decide +kernel

theorem ok_root_1_4_11_b24_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_11.l.r.v) T1_8.r.r T2_1.r.l T3_1.l.r T4_4.l.l T5_11.l.r suffix1564 = some suffix1587 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_11.l.r.v) T1_8.r.r T2_1.r.l T3_1.l.r T4_4.l.l T5_11.l.r ([0, 675, 675, 1, 675, 675, 1, 675, 675, 675, 675, 675, 675, 675, 675, 731, 1, 1, 675, 675, 675, 675, 675] ++ tail) = some tail from by
      intro tail
      rfl) suffix1587
  | decide +kernel

theorem ok_root_1_4_11_b24_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_11.l.l.v) T1_8.r.r T2_1.r.l T3_1.l.r T4_4.l.r T5_11.l.l suffix1587 = some suffix1617 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_11.l.l.v) T1_8.r.r T2_1.r.l T3_1.l.r T4_4.l.r T5_11.l.l ([0, 731, 731, 731, 731, 6108687441952662, 105354781647962110, 7154847619463954, 731, 675, 675, 335, 675, 335, 675, 335, 675, 731, 731, 731, 731, 731, 675, 675, 731, 731, 675, 675, 335, 731] ++ tail) = some tail from by
      intro tail
      rfl) suffix1617
  | decide +kernel

theorem ok_root_1_4_11_b24_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_11.l.r.v) T1_8.r.r T2_1.r.l T3_1.l.r T4_4.l.r T5_11.l.r suffix1617 = some suffix1618 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_11.l.r.v) T1_8.r.r T2_1.r.l T3_1.l.r T4_4.l.r T5_11.l.r ([749450094408220670] ++ tail) = some tail from by
      intro tail
      rfl) suffix1618
  | decide +kernel

theorem ok_root_1_4_11_b24_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_11.l.l.v) T1_8.r.r T2_1.r.r T3_1.l.l T4_4.l.l T5_11.l.l suffix1618 = some suffix1619 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_11.l.l.v) T1_8.r.r T2_1.r.r T3_1.l.l T4_4.l.l T5_11.l.l ([375632752671931934] ++ tail) = some tail from by
      intro tail
      rfl) suffix1619
  | decide +kernel

theorem ok_root_1_4_11_b24_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_11.l.r.v) T1_8.r.r T2_1.r.r T3_1.l.l T4_4.l.l T5_11.l.r suffix1619 = some suffix1620 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_11.l.r.v) T1_8.r.r T2_1.r.r T3_1.l.l T4_4.l.l T5_11.l.r ([474966782029864630] ++ tail) = some tail from by
      intro tail
      rfl) suffix1620
  | decide +kernel

theorem ok_root_1_4_11_b24_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_11.l.l.v) T1_8.r.r T2_1.r.r T3_1.l.l T4_4.l.r T5_11.l.l suffix1620 = some suffix1621 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_11.l.l.v) T1_8.r.r T2_1.r.r T3_1.l.l T4_4.l.r T5_11.l.l ([6847610979900518] ++ tail) = some tail from by
      intro tail
      rfl) suffix1621
  | decide +kernel

theorem ok_root_1_4_11_b24_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_11.l.r.v) T1_8.r.r T2_1.r.r T3_1.l.l T4_4.l.r T5_11.l.r suffix1621 = some suffix1622 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_11.l.r.v) T1_8.r.r T2_1.r.r T3_1.l.l T4_4.l.r T5_11.l.r ([43078529117592950] ++ tail) = some tail from by
      intro tail
      rfl) suffix1622
  | decide +kernel

theorem ok_root_1_4_11_b24_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_11.l.l.v) T1_8.r.r T2_1.r.r T3_1.l.r T4_4.l.l T5_11.l.l suffix1622 = some suffix1655 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_11.l.l.v) T1_8.r.r T2_1.r.r T3_1.l.r T4_4.l.l T5_11.l.l ([0, 675, 675, 675, 675, 675, 675, 335, 675, 675, 675, 335, 675, 675, 675, 335, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 335, 675] ++ tail) = some tail from by
      intro tail
      rfl) suffix1655
  | decide +kernel

theorem ok_root_1_4_11_b24_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_11.l.r.v) T1_8.r.r T2_1.r.r T3_1.l.r T4_4.l.l T5_11.l.r suffix1655 = some suffix1687 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_11.l.r.v) T1_8.r.r T2_1.r.r T3_1.l.r T4_4.l.l T5_11.l.r ([0, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675] ++ tail) = some tail from by
      intro tail
      rfl) suffix1687
  | decide +kernel

theorem ok_root_1_4_11_b24_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_11.l.l.v) T1_8.r.r T2_1.r.r T3_1.l.r T4_4.l.r T5_11.l.l suffix1687 = some suffix1720 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_11.l.l.v) T1_8.r.r T2_1.r.r T3_1.l.r T4_4.l.r T5_11.l.l ([0, 335, 675, 335, 675, 335, 335, 335, 335, 335, 675, 335, 335, 335, 335, 335, 335, 675, 675, 335, 675, 335, 675, 335, 335, 335, 675, 335, 675, 335, 335, 335, 335] ++ tail) = some tail from by
      intro tail
      rfl) suffix1720
  | decide +kernel

theorem ok_root_1_4_11_b24_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_11.l.r.v) T1_8.r.r T2_1.r.r T3_1.l.r T4_4.l.r T5_11.l.r suffix1720 = some suffix1753 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_11.l.r.v) T1_8.r.r T2_1.r.r T3_1.l.r T4_4.l.r T5_11.l.r ([0, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675] ++ tail) = some tail from by
      intro tail
      rfl) suffix1753
  | decide +kernel

theorem ok_root_1_4_11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_1.l.v).add T4_4.l.v).add T5_11.l.v) T1_8.r T2_1.r T3_1.l T4_4.l T5_11.l suffix1367 = some suffix1753 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_1.r T3_1.l T4_4.l T5_11.l suffix1368 = some suffix1753
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1559)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1423)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1372)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1370)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1369)
            · exact ok_root_1_4_11_b24_b0
            · exact ok_root_1_4_11_b24_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1371)
            · exact ok_root_1_4_11_b24_b2
            · exact ok_root_1_4_11_b24_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1374)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1373)
            · exact ok_root_1_4_11_b24_b4
            · exact ok_root_1_4_11_b24_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1401)
            · exact ok_root_1_4_11_b24_b6
            · exact ok_root_1_4_11_b24_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1427)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1425)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1424)
            · exact ok_root_1_4_11_b24_b8
            · exact ok_root_1_4_11_b24_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1426)
            · exact ok_root_1_4_11_b24_b10
            · exact ok_root_1_4_11_b24_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1493)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1460)
            · exact ok_root_1_4_11_b24_b12
            · exact ok_root_1_4_11_b24_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1526)
            · exact ok_root_1_4_11_b24_b14
            · exact ok_root_1_4_11_b24_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1618)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1563)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1561)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1560)
            · exact ok_root_1_4_11_b24_b16
            · exact ok_root_1_4_11_b24_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1562)
            · exact ok_root_1_4_11_b24_b18
            · exact ok_root_1_4_11_b24_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1587)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1564)
            · exact ok_root_1_4_11_b24_b20
            · exact ok_root_1_4_11_b24_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1617)
            · exact ok_root_1_4_11_b24_b22
            · exact ok_root_1_4_11_b24_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1622)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1620)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1619)
            · exact ok_root_1_4_11_b24_b24
            · exact ok_root_1_4_11_b24_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1621)
            · exact ok_root_1_4_11_b24_b26
            · exact ok_root_1_4_11_b24_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1687)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1655)
            · exact ok_root_1_4_11_b24_b28
            · exact ok_root_1_4_11_b24_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1720)
            · exact ok_root_1_4_11_b24_b30
            · exact ok_root_1_4_11_b24_b31

theorem ok_root_1_4_11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_1.l.v).add T4_4.l.v).add T5_11.r.v) T1_8.r T2_1.r T3_1.l T4_4.l T5_11.r suffix1753 = some suffix1845 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_1.l.v).add T4_4.l.v).add T5_11.r.v) T1_8.r T2_1.r T3_1.l T4_4.l T5_11.r ([0, 736605804815195590, 421705550351310070, 1114757742360272886, 755172884653022902, 5, 646894486609206278, 1299440897766727342, 5, 0, 675, 675, 675, 675, 675, 675, 675, 675, 682984534114835718, 675, 675, 675, 675, 675, 675, 675, 675, 1201275288894316166, 448155732286644110, 52225864632377054, 1289984753911078910, 1, 790638937311272958, 1191669757360439294, 682343084507274974, 313434840412200430, 466688795383701150, 0, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 1596519627499331582, 0, 675, 731, 675, 731, 675, 675, 675, 731, 675, 675, 675, 675, 675, 675, 675, 675, 675, 731, 675, 731, 675, 675, 675, 731, 675, 675, 675, 675, 675, 675, 675, 675, 1164754159195832318] ++ tail) = some tail from by
      intro tail
      rfl) suffix1845
  | decide +kernel

theorem ok_root_1_4_11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_1.l.v).add T4_4.r.v).add T5_11.l.v) T1_8.r T2_1.r T3_1.l T4_4.r T5_11.l suffix1845 = some suffix2002 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_1.l.v).add T4_4.r.v).add T5_11.l.v) T1_8.r T2_1.r T3_1.l T4_4.r T5_11.l ([0, 7515487575947610, 7664832186882698, 7840217898178538, 71237345474722298, 7638942199584834, 52815469769398658, 0, 335, 8443724925310242, 335, 335, 335, 26493393739715770, 335, 8830658898129574, 335, 335, 335, 335, 335, 731, 335, 731, 335, 335, 335, 335, 335, 335, 335, 731, 335, 335, 335, 335, 0, 53488439965783426, 576379916720247438, 143534087158633794, 233561978923128242, 675, 639500663067636374, 882668491458244806, 731, 731, 731, 675, 731, 731, 675, 675, 731, 731, 675, 675, 731, 731, 341603672742793974, 485955762624590954, 21, 7339350619069410, 0, 731, 731, 335, 731, 731, 731, 731, 335, 731, 731, 250320001202539634, 7931812060764650, 7260649646799394, 7410028592323394, 21, 7647282783172970, 0, 335, 731, 335, 731, 335, 335, 335, 335, 335, 335, 335, 731, 335, 335, 335, 335, 335, 731, 731, 731, 335, 335, 335, 335, 335, 675, 335, 731, 335, 335, 335, 335, 0, 675, 731, 731, 731, 675, 675, 731, 731, 675, 675, 731, 731, 335, 675, 731, 731, 731, 731, 731, 731, 675, 675, 731, 731, 675, 675, 731, 731, 675, 675, 731, 731, 0, 21, 731, 335, 335, 731, 723, 731, 335, 335, 21, 8379266351396966] ++ tail) = some tail from by
      intro tail
      rfl) suffix2002
  | decide +kernel

theorem ok_root_1_4_11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_1.l.v).add T4_4.r.v).add T5_11.r.v) T1_8.r T2_1.r T3_1.l T4_4.r T5_11.r suffix2002 = some suffix2036 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_1.l.v).add T4_4.r.v).add T5_11.r.v) T1_8.r T2_1.r T3_1.l T4_4.r T5_11.r ([0, 548944103442749938, 7488647968652550, 7865231275786118, 7568143484566638, 0, 731, 731, 731, 731, 675, 731, 731, 675, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 675, 731, 731, 731, 675, 675, 731, 731, 359616257860902910, 8529688822020586] ++ tail) = some tail from by
      intro tail
      rfl) suffix2036
  | decide +kernel

theorem ok_root_1_4_11_b28_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_1.r.l.v).add T4_4.l.l.v).add T5_11.l.l.v) T1_8.r.l T2_1.r.l T3_1.r.l T4_4.l.l T5_11.l.l suffix2037 = some suffix2062 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_1.r.l.v).add T4_4.l.l.v).add T5_11.l.l.v) T1_8.r.l T2_1.r.l T3_1.r.l T4_4.l.l T5_11.l.l ([0, 1793055716241731582, 1856413690804400126, 987460255825223678, 1379774156128206846, 675, 675, 335, 675, 3458770047578304102, 3724481811354185662, 2423676815661582638, 2586003987922106938, 2171067675937779710, 675, 1964059942295547902, 2063490634195972094, 675, 675, 335, 675, 17, 675, 335, 675] ++ tail) = some tail from by
      intro tail
      rfl) suffix2062
  | decide +kernel

theorem ok_root_1_4_11_b28_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_1.r.l.v).add T4_4.l.l.v).add T5_11.l.r.v) T1_8.r.l T2_1.r.l T3_1.r.l T4_4.l.l T5_11.l.r suffix2062 = some suffix2063 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_1.r.l.v).add T4_4.l.l.v).add T5_11.l.r.v) T1_8.r.l T2_1.r.l T3_1.r.l T4_4.l.l T5_11.l.r ([2667019694032924442] ++ tail) = some tail from by
      intro tail
      rfl) suffix2063
  | decide +kernel

theorem ok_root_1_4_11_b28_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_1.r.l.v).add T4_4.l.r.v).add T5_11.l.l.v) T1_8.r.l T2_1.r.l T3_1.r.l T4_4.l.r T5_11.l.l suffix2063 = some suffix2078 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_1.r.l.v).add T4_4.l.r.v).add T5_11.l.l.v) T1_8.r.l T2_1.r.l T3_1.r.l T4_4.l.r T5_11.l.l ([0, 335, 675, 335, 2253195050988759254, 1370713626827476150, 1677326986908159454, 335, 675, 335, 335, 335, 2126680763446217230, 335, 335] ++ tail) = some tail from by
      intro tail
      rfl) suffix2078
  | decide +kernel

theorem ok_root_1_4_11_b28_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_1.r.l.v).add T4_4.l.r.v).add T5_11.l.r.v) T1_8.r.l T2_1.r.l T3_1.r.l T4_4.l.r T5_11.l.r suffix2078 = some suffix2094 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_1.r.l.v).add T4_4.l.r.v).add T5_11.l.r.v) T1_8.r.l T2_1.r.l T3_1.r.l T4_4.l.r T5_11.l.r ([0, 675, 2039396165691459450, 1949869874836300318, 2375029421906483642, 13, 2137028399738776782, 2434406712210172930, 675, 675, 1886388213796947178, 2210392213850744362, 2271037474712693558, 3379889954345584690, 1974244205083261334, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2094
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay08_01
