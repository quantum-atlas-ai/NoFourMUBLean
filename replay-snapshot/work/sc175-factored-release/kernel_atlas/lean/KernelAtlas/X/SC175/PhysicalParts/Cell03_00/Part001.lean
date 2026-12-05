import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell03_00.Part000

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay03_00
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_1_5_4_b7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.r T3_1.r.r T4_5.r.l T5_4.r.r suffix1118 = some suffix1119 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.r T3_1.r.r T4_5.r.l T5_4.r.r ([5808679508220226] ++ tail) = some tail from by
      intro tail
      rfl) suffix1119
  | decide +kernel

theorem ok_root_1_5_4_b7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.r T3_1.r.r T4_5.r.r T5_4.r.l suffix1119 = some suffix1145 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.r T3_1.r.r T4_5.r.r T5_4.r.l ([0, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119] ++ tail) = some tail from by
      intro tail
      rfl) suffix1145
  | decide +kernel

theorem ok_root_1_5_4_b7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.r T3_1.r.r T4_5.r.r T5_4.r.r suffix1145 = some suffix1178 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.r T3_1.r.r T4_5.r.r T5_4.r.r ([0, 1119, 1351, 1119, 1119, 1119, 5620340662949378, 1119, 1119, 1119, 1351, 623, 623, 1119, 6099521204942626, 1119, 1119, 1119, 1351, 1119, 1119, 1119, 21, 1119, 1119, 1119, 1351, 1119, 623, 1119, 1351, 1119, 1119] ++ tail) = some tail from by
      intro tail
      rfl) suffix1178
  | decide +kernel

theorem ok_root_1_5_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_1.r.v).add T4_5.r.v).add T5_4.r.v) T1_3.l T2_0.l T3_1.r T4_5.r T5_4.r suffix717 = some suffix1178 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_0.l T3_1.r T4_5.r T5_4.r suffix718 = some suffix1178
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix942)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix808)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix784)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix720)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix719)
            · exact ok_root_1_5_4_b7_b0
            · exact ok_root_1_5_4_b7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix753)
            · exact ok_root_1_5_4_b7_b2
            · exact ok_root_1_5_4_b7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix786)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix785)
            · exact ok_root_1_5_4_b7_b4
            · exact ok_root_1_5_4_b7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix807)
            · exact ok_root_1_5_4_b7_b6
            · exact ok_root_1_5_4_b7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix890)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix824)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix823)
            · exact ok_root_1_5_4_b7_b8
            · exact ok_root_1_5_4_b7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix857)
            · exact ok_root_1_5_4_b7_b10
            · exact ok_root_1_5_4_b7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix892)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix891)
            · exact ok_root_1_5_4_b7_b12
            · exact ok_root_1_5_4_b7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix916)
            · exact ok_root_1_5_4_b7_b14
            · exact ok_root_1_5_4_b7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1034)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1010)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix944)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix943)
            · exact ok_root_1_5_4_b7_b16
            · exact ok_root_1_5_4_b7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix977)
            · exact ok_root_1_5_4_b7_b18
            · exact ok_root_1_5_4_b7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1012)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1011)
            · exact ok_root_1_5_4_b7_b20
            · exact ok_root_1_5_4_b7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1033)
            · exact ok_root_1_5_4_b7_b22
            · exact ok_root_1_5_4_b7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1117)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1051)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1050)
            · exact ok_root_1_5_4_b7_b24
            · exact ok_root_1_5_4_b7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1084)
            · exact ok_root_1_5_4_b7_b26
            · exact ok_root_1_5_4_b7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1119)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1118)
            · exact ok_root_1_5_4_b7_b28
            · exact ok_root_1_5_4_b7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1145)
            · exact ok_root_1_5_4_b7_b30
            · exact ok_root_1_5_4_b7_b31

theorem ok_root_1_5_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_1.l.v).add T4_5.l.v).add T5_4.l.v) T1_3.l T2_0.r T3_1.l T4_5.l T5_4.l suffix1178 = some suffix1178 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_1.l.v).add T4_5.l.v).add T5_4.l.v) T1_3.l T2_0.r T3_1.l T4_5.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1178
  | decide +kernel

theorem ok_root_1_5_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_1.l.v).add T4_5.l.v).add T5_4.r.v) T1_3.l T2_0.r T3_1.l T4_5.l T5_4.r suffix1178 = some suffix1179 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_1.l.v).add T4_5.l.v).add T5_4.r.v) T1_3.l T2_0.r T3_1.l T4_5.l T5_4.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1179
  | decide +kernel

theorem ok_root_1_5_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_1.l.v).add T4_5.r.v).add T5_4.l.v) T1_3.l T2_0.r T3_1.l T4_5.r T5_4.l suffix1179 = some suffix1183 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_1.l.v).add T4_5.r.v).add T5_4.l.v) T1_3.l T2_0.r T3_1.l T4_5.r T5_4.l ([0, 4196242152881250006, 3291256645510373374, 2994309513022472190] ++ tail) = some tail from by
      intro tail
      rfl) suffix1183
  | decide +kernel

theorem ok_root_1_5_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_1.l.v).add T4_5.r.v).add T5_4.r.v) T1_3.l T2_0.r T3_1.l T4_5.r T5_4.r suffix1183 = some suffix1334 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_1.l.v).add T4_5.r.v).add T5_4.r.v) T1_3.l T2_0.r T3_1.l T4_5.r T5_4.r ([0, 3844306073805397222, 13, 4096709962850852174, 4024265341198433258, 3317437693634232054, 1506124473733173246, 0, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 0, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 391, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 13, 3228117946300620798, 1664792551961681886, 3835448408198921454, 3772063762267085754, 4141930677170003278, 4060452467992214466, 3029532772974452590, 822276607465639934, 0, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 0, 623, 391, 391, 391, 623, 391, 623, 391, 623, 391, 623, 391, 623, 391, 623, 391, 391, 391, 391, 391, 623, 391, 391, 391, 623, 391, 391, 391, 623, 391, 391, 391, 3781457989086289006, 2849142497426640374, 2895098036278419454, 0, 623, 623, 391, 623, 623, 391, 623, 391, 623, 391, 391, 623, 391, 391] ++ tail) = some tail from by
      intro tail
      rfl) suffix1334
  | decide +kernel

theorem ok_root_1_5_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_1.r.v).add T4_5.l.v).add T5_4.l.v) T1_3.l T2_0.r T3_1.r T4_5.l T5_4.l suffix1334 = some suffix1334 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_1.r.v).add T4_5.l.v).add T5_4.l.v) T1_3.l T2_0.r T3_1.r T4_5.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1334
  | decide +kernel

theorem ok_root_1_5_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_1.r.v).add T4_5.l.v).add T5_4.r.v) T1_3.l T2_0.r T3_1.r T4_5.l T5_4.r suffix1334 = some suffix1335 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_1.r.v).add T4_5.l.v).add T5_4.r.v) T1_3.l T2_0.r T3_1.r T4_5.l T5_4.r ([6281702123703878] ++ tail) = some tail from by
      intro tail
      rfl) suffix1335
  | decide +kernel

theorem ok_root_1_5_4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_1.r.v).add T4_5.r.v).add T5_4.l.v) T1_3.l T2_0.r T3_1.r T4_5.r T5_4.l suffix1335 = some suffix1338 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_1.r.v).add T4_5.r.v).add T5_4.l.v) T1_3.l T2_0.r T3_1.r T4_5.r T5_4.l ([0, 1201675765744086998, 368853294625402774] ++ tail) = some tail from by
      intro tail
      rfl) suffix1338
  | decide +kernel

theorem ok_root_1_5_4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_1.r.v).add T4_5.r.v).add T5_4.r.v) T1_3.l T2_0.r T3_1.r T4_5.r T5_4.r suffix1338 = some suffix1535 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_1.r.v).add T4_5.r.v).add T5_4.r.v) T1_3.l T2_0.r T3_1.r T4_5.r T5_4.r ([0, 1182609617040052222, 1271563995838861310, 0, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 0, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 6107411118283618, 7084008327453578, 0, 6776433031805450, 623, 623, 623, 6776630659086562, 6354573173667850, 623, 623, 623, 623, 623, 623, 1119, 6442491154200554, 623, 623, 623, 6759038565275842, 1318654654793494526, 0, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 7031008506567686, 97655978448998398, 6501543749275622, 0, 623, 623, 623, 623, 1119, 623, 1119, 623, 623, 623, 623, 623, 623, 1119, 623, 1119, 623, 1119, 1119, 623, 623, 623, 623, 0, 623, 623, 623, 391, 623, 623, 623, 623, 623, 623, 623, 391, 623, 623, 623, 623, 623, 391, 623, 391, 623, 623, 623, 623, 623, 391, 623, 391, 623, 623, 623, 391, 6485729034222114, 7180791409810002, 0, 1119, 623, 623, 623, 21, 1119, 6521621640026074, 7198542211988034, 623, 623, 623, 21, 6794197192718498, 1119, 1351, 623, 623, 21, 1119, 1119, 21, 21, 623, 623, 1119, 21, 494830543803011070, 0, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 391, 623, 623, 623, 623, 623, 7136639196388034] ++ tail) = some tail from by
      intro tail
      rfl) suffix1535
  | decide +kernel

theorem ok_root_1_5_4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_1.l.v).add T4_5.l.v).add T5_4.l.v) T1_3.r T2_0.l T3_1.l T4_5.l T5_4.l suffix1535 = some suffix1536 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_1.l.v).add T4_5.l.v).add T5_4.l.v) T1_3.r T2_0.l T3_1.l T4_5.l T5_4.l ([2128119130434313518] ++ tail) = some tail from by
      intro tail
      rfl) suffix1536
  | decide +kernel

theorem ok_root_1_5_4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_1.l.v).add T4_5.l.v).add T5_4.r.v) T1_3.r T2_0.l T3_1.l T4_5.l T5_4.r suffix1536 = some suffix1537 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_1.l.v).add T4_5.l.v).add T5_4.r.v) T1_3.r T2_0.l T3_1.l T4_5.l T5_4.r ([2136809047948066014] ++ tail) = some tail from by
      intro tail
      rfl) suffix1537
  | decide +kernel

theorem ok_root_1_5_4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_1.l.v).add T4_5.r.v).add T5_4.l.v) T1_3.r T2_0.l T3_1.l T4_5.r T5_4.l suffix1537 = some suffix1541 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_1.l.v).add T4_5.r.v).add T5_4.l.v) T1_3.r T2_0.l T3_1.l T4_5.r T5_4.l ([0, 5, 5, 3101859803136269614] ++ tail) = some tail from by
      intro tail
      rfl) suffix1541
  | decide +kernel

theorem ok_root_1_5_4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_1.l.v).add T4_5.r.v).add T5_4.r.v) T1_3.r T2_0.l T3_1.l T4_5.r T5_4.r suffix1541 = some suffix1653 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_1.l.v).add T4_5.r.v).add T5_4.r.v) T1_3.r T2_0.l T3_1.l T4_5.r T5_4.r ([0, 4177168359504222866, 4501101699871545802, 5, 4474212524278945946, 781684408645495622, 0, 1351, 1351, 1351, 1351, 0, 1351, 5, 1119, 1351, 1119, 1119, 5, 1351, 1119, 711, 1119, 1119, 1119, 1119, 1351, 1351, 0, 1351, 9, 1351, 1351, 1351, 1351, 1351, 1351, 1351, 1351, 1351, 1351, 1351, 1351, 1351, 1351, 1351, 1351, 1351, 4123520541187382286, 4114179004880485082, 4096569784353692458, 4429571879434459706, 8040839913852782, 736713618565958502, 0, 5, 1351, 1119, 1351, 1119, 1119, 1119, 1119, 1351, 4421154128995032026, 1351, 1119, 1119, 5, 1351, 1351, 1351, 0, 1351, 1351, 1351, 1351, 1351, 1351, 1119, 623, 1351, 391, 623, 391, 1351, 391, 623, 391, 1351, 1351, 1351, 1351, 1351, 1351, 1351, 1351, 1351, 1351, 1351, 391, 1351, 1351, 1351, 391, 9, 5, 1268333035398116834, 4195525702629464426, 2479320071190248098, 396279228569491886, 706328142285387618] ++ tail) = some tail from by
      intro tail
      rfl) suffix1653
  | decide +kernel

theorem ok_root_1_5_4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_1.r.v).add T4_5.l.v).add T5_4.l.v) T1_3.r T2_0.l T3_1.r T4_5.l T5_4.l suffix1653 = some suffix1654 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_1.r.v).add T4_5.l.v).add T5_4.l.v) T1_3.r T2_0.l T3_1.r T4_5.l T5_4.l ([6740481985391498] ++ tail) = some tail from by
      intro tail
      rfl) suffix1654
  | decide +kernel

theorem ok_root_1_5_4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_1.r.v).add T4_5.l.v).add T5_4.r.v) T1_3.r T2_0.l T3_1.r T4_5.l T5_4.r suffix1654 = some suffix1655 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_1.r.v).add T4_5.l.v).add T5_4.r.v) T1_3.r T2_0.l T3_1.r T4_5.l T5_4.r ([6291538021747578] ++ tail) = some tail from by
      intro tail
      rfl) suffix1655
  | decide +kernel

theorem ok_root_1_5_4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_1.r.v).add T4_5.r.v).add T5_4.l.v) T1_3.r T2_0.l T3_1.r T4_5.r T5_4.l suffix1655 = some suffix1661 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_1.r.v).add T4_5.r.v).add T5_4.l.v) T1_3.r T2_0.l T3_1.r T4_5.r T5_4.l ([0, 6793378810408222, 7374620915227902, 6820474523510882, 8081979912343402, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1661
  | decide +kernel

theorem ok_root_1_5_4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_1.r.v).add T4_5.r.v).add T5_4.r.v) T1_3.r T2_0.l T3_1.r T4_5.r T5_4.r suffix1661 = some suffix1806 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_1.r.v).add T4_5.r.v).add T5_4.r.v) T1_3.r T2_0.l T3_1.r T4_5.r T5_4.r ([0, 248831030530206450, 749051324440910318, 0, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1351, 1119, 1119, 0, 1351, 1351, 1351, 1351, 1351, 1119, 1351, 1351, 1351, 1119, 1351, 1119, 1351, 1119, 1351, 1351, 1351, 1351, 1351, 1351, 1351, 1351, 1351, 21, 5575914216945474, 5954683655691158, 5668573740832210, 7038943619931974, 6405415291522378, 0, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1351, 1119, 1351, 1119, 1351, 1119, 1119, 0, 1119, 1351, 1119, 1351, 1119, 1351, 1119, 1119, 1351, 1351, 623, 391, 1119, 1351, 1119, 623, 1351, 1351, 1351, 1351, 1351, 1351, 1119, 1351, 1351, 1351, 1351, 1351, 1351, 1351, 1119, 1351, 21, 21, 6692674150239678, 0, 1119, 1351, 1119, 1119, 1119, 1351, 1119, 1351, 1119, 1119, 1351, 1351, 1119, 1119, 1351, 1351, 1119, 1351, 1351, 1351, 1351, 1119, 1351, 1351, 86657910157297258, 6662335332345538, 519184219493319614, 6205006364693938, 21, 8095114774162166, 7567216846145762, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1806
  | decide +kernel

theorem ok_root_1_5_4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_1.l.v).add T4_5.l.v).add T5_4.l.v) T1_3.r T2_0.r T3_1.l T4_5.l T5_4.l suffix1806 = some suffix1806 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_1.l.v).add T4_5.l.v).add T5_4.l.v) T1_3.r T2_0.r T3_1.l T4_5.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1806
  | decide +kernel

theorem ok_root_1_5_4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_1.l.v).add T4_5.l.v).add T5_4.r.v) T1_3.r T2_0.r T3_1.l T4_5.l T5_4.r suffix1806 = some suffix1807 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_1.l.v).add T4_5.l.v).add T5_4.r.v) T1_3.r T2_0.r T3_1.l T4_5.l T5_4.r ([1470865091147082982] ++ tail) = some tail from by
      intro tail
      rfl) suffix1807
  | decide +kernel

theorem ok_root_1_5_4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_1.l.v).add T4_5.r.v).add T5_4.l.v) T1_3.r T2_0.r T3_1.l T4_5.r T5_4.l suffix1807 = some suffix1807 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_1.l.v).add T4_5.r.v).add T5_4.l.v) T1_3.r T2_0.r T3_1.l T4_5.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1807
  | decide +kernel

theorem ok_root_1_5_4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_1.l.v).add T4_5.r.v).add T5_4.r.v) T1_3.r T2_0.r T3_1.l T4_5.r T5_4.r suffix1807 = some suffix1847 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_1.l.v).add T4_5.r.v).add T5_4.r.v) T1_3.r T2_0.r T3_1.l T4_5.r T5_4.r ([0, 3727168503582243738, 4087641191641054090, 8079511770931014, 0, 4268475789172809078, 3192678590584365054, 623, 2832566962591858686, 0, 4349131444451466310, 391, 391, 391, 623, 391, 391, 391, 391, 391, 391, 3111534572341911550, 391, 391, 391, 391, 4412296291447479342, 391, 1351, 391, 1351, 391, 391, 391, 3003677085635444734, 391, 2750788982920871646, 0, 391, 391] ++ tail) = some tail from by
      intro tail
      rfl) suffix1847
  | decide +kernel

theorem ok_root_1_5_4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_1.r.v).add T4_5.l.v).add T5_4.l.v) T1_3.r T2_0.r T3_1.r T4_5.l T5_4.l suffix1847 = some suffix1847 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_1.r.v).add T4_5.l.v).add T5_4.l.v) T1_3.r T2_0.r T3_1.r T4_5.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1847
  | decide +kernel

theorem ok_root_1_5_4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_1.r.v).add T4_5.l.v).add T5_4.r.v) T1_3.r T2_0.r T3_1.r T4_5.l T5_4.r suffix1847 = some suffix1848 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_1.r.v).add T4_5.l.v).add T5_4.r.v) T1_3.r T2_0.r T3_1.r T4_5.l T5_4.r ([6933394447977114] ++ tail) = some tail from by
      intro tail
      rfl) suffix1848
  | decide +kernel

theorem ok_root_1_5_4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_1.r.v).add T4_5.r.v).add T5_4.l.v) T1_3.r T2_0.r T3_1.r T4_5.r T5_4.l suffix1848 = some suffix1849 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_1.r.v).add T4_5.r.v).add T5_4.l.v) T1_3.r T2_0.r T3_1.r T4_5.r T5_4.l ([255902356679417854] ++ tail) = some tail from by
      intro tail
      rfl) suffix1849
  | decide +kernel

theorem ok_root_1_5_4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_1.r.v).add T4_5.r.v).add T5_4.r.v) T1_3.r T2_0.r T3_1.r T4_5.r T5_4.r suffix1849 = some suffix1912 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_1.r.v).add T4_5.r.v).add T5_4.r.v) T1_3.r T2_0.r T3_1.r T4_5.r T5_4.r ([0, 7073384900529958, 8204266075209618, 0, 1351, 391, 623, 391, 1351, 1351, 623, 391, 467949700690128894, 391, 623, 391, 1351, 1351, 623, 391, 1351, 1351, 1351, 391, 1351, 1351, 1351, 1351, 391, 1351, 391, 1351, 1351, 391, 21, 21, 0, 1351, 1351, 1119, 1119, 1119, 1351, 1351, 1119, 623, 1351, 1119, 1351, 1351, 8242993775181674, 21, 21, 0, 1351, 1351, 1351, 1351, 1351, 391, 1351, 21, 7734224050850634] ++ tail) = some tail from by
      intro tail
      rfl) suffix1912
  | decide +kernel

theorem ok_root_1_5_4 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_0.v).add T3_1.v).add T4_5.v).add T5_4.v) T1_3 T2_0 T3_1 T4_5 T5_4 suffix54 = some suffix1912 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_3 T2_0 T3_1 T4_5 T5_4 suffix55 = some suffix1912
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1535)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1178)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix610)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix60)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix59)
            · exact ok_root_1_5_4_b0
            · exact ok_root_1_5_4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix193)
            · exact ok_root_1_5_4_b2
            · exact ok_root_1_5_4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix612)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix611)
            · exact ok_root_1_5_4_b4
            · exact ok_root_1_5_4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix717)
            · exact ok_root_1_5_4_b6
            · exact ok_root_1_5_4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1334)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1179)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1178)
            · exact ok_root_1_5_4_b8
            · exact ok_root_1_5_4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1183)
            · exact ok_root_1_5_4_b10
            · exact ok_root_1_5_4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1335)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1334)
            · exact ok_root_1_5_4_b12
            · exact ok_root_1_5_4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1338)
            · exact ok_root_1_5_4_b14
            · exact ok_root_1_5_4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1806)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1653)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1537)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1536)
            · exact ok_root_1_5_4_b16
            · exact ok_root_1_5_4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1541)
            · exact ok_root_1_5_4_b18
            · exact ok_root_1_5_4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1655)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1654)
            · exact ok_root_1_5_4_b20
            · exact ok_root_1_5_4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1661)
            · exact ok_root_1_5_4_b22
            · exact ok_root_1_5_4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1847)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1807)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1806)
            · exact ok_root_1_5_4_b24
            · exact ok_root_1_5_4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1807)
            · exact ok_root_1_5_4_b26
            · exact ok_root_1_5_4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1848)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1847)
            · exact ok_root_1_5_4_b28
            · exact ok_root_1_5_4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1849)
            · exact ok_root_1_5_4_b30
            · exact ok_root_1_5_4_b31

theorem ok_root_1_5_5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_1.l.v).add T4_5.l.v).add T5_5.l.v) T1_3.l T2_0.l T3_1.l T4_5.l T5_5.l suffix1913 = some suffix1914 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_1.l.v).add T4_5.l.v).add T5_5.l.v) T1_3.l T2_0.l T3_1.l T4_5.l T5_5.l ([1757460326433118710] ++ tail) = some tail from by
      intro tail
      rfl) suffix1914
  | decide +kernel

theorem ok_root_1_5_5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_1.l.v).add T4_5.l.v).add T5_5.r.v) T1_3.l T2_0.l T3_1.l T4_5.l T5_5.r suffix1914 = some suffix1914 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_1.l.v).add T4_5.l.v).add T5_5.r.v) T1_3.l T2_0.l T3_1.l T4_5.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1914
  | decide +kernel

theorem ok_root_1_5_5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_1.l.v).add T4_5.r.v).add T5_5.l.v) T1_3.l T2_0.l T3_1.l T4_5.r T5_5.l suffix1914 = some suffix1999 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_1.l.v).add T4_5.r.v).add T5_5.l.v) T1_3.l T2_0.l T3_1.l T4_5.r T5_5.l ([0, 4464281099963308418, 4608458169894295610, 3841962638428285154, 4058179701654792002, 4023482489762826826, 4365773653712673194, 4392408223778539554, 3833412114288364218, 0, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 391, 623, 623, 623, 623, 623, 3896164077732112178, 9, 4608722155822659482, 3653181061784209434, 3896454902852028010, 4059669616573430258, 4456030364364273962, 4473657735175444338, 1586701785477704158, 3473107093246699530, 0, 623, 623, 391, 623, 623, 623, 623, 623, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 623, 1351, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 3716372125336626770] ++ tail) = some tail from by
      intro tail
      rfl) suffix1999
  | decide +kernel

theorem ok_root_1_5_5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_1.l.v).add T4_5.r.v).add T5_5.r.v) T1_3.l T2_0.l T3_1.l T4_5.r T5_5.r suffix1999 = some suffix2000 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_1.l.v).add T4_5.r.v).add T5_5.r.v) T1_3.l T2_0.l T3_1.l T4_5.r T5_5.r ([3670957424617072538] ++ tail) = some tail from by
      intro tail
      rfl) suffix2000
  | decide +kernel

theorem ok_root_1_5_5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_1.r.v).add T4_5.l.v).add T5_5.l.v) T1_3.l T2_0.l T3_1.r T4_5.l T5_5.l suffix2000 = some suffix2001 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_1.r.v).add T4_5.l.v).add T5_5.l.v) T1_3.l T2_0.l T3_1.r T4_5.l T5_5.l ([1531229881602894934] ++ tail) = some tail from by
      intro tail
      rfl) suffix2001
  | decide +kernel

theorem ok_root_1_5_5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_1.r.v).add T4_5.l.v).add T5_5.r.v) T1_3.l T2_0.l T3_1.r T4_5.l T5_5.r suffix2001 = some suffix2001 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_1.r.v).add T4_5.l.v).add T5_5.r.v) T1_3.l T2_0.l T3_1.r T4_5.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2001
  | decide +kernel

theorem ok_root_1_5_5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_1.r.v).add T4_5.r.v).add T5_5.l.v) T1_3.l T2_0.l T3_1.r T4_5.r T5_5.l suffix2001 = some suffix2080 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_1.r.v).add T4_5.r.v).add T5_5.l.v) T1_3.l T2_0.l T3_1.r T4_5.r T5_5.l ([0, 2549043792450005010, 2675144865492625034, 17, 2215776921917614586, 0, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 17, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 2558051000378893938, 526929040766515074, 2224784799995152178, 2422943527247168794, 833174030540780818, 1585387546960628026, 2053647696395003698, 0, 623, 623, 623, 623, 623, 1351, 623, 623, 623, 623, 391, 391, 623, 623, 623, 623, 623, 1351, 623, 623, 1351, 1351, 623, 1351, 391, 391, 391, 391, 623, 1351, 623, 391, 2251815202551801098, 4863224750635042, 5013110334887578, 716080259874297130] ++ tail) = some tail from by
      intro tail
      rfl) suffix2080
  | decide +kernel

theorem ok_root_1_5_5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_1.r.v).add T4_5.r.v).add T5_5.r.v) T1_3.l T2_0.l T3_1.r T4_5.r T5_5.r suffix2080 = some suffix2080 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_1.r.v).add T4_5.r.v).add T5_5.r.v) T1_3.l T2_0.l T3_1.r T4_5.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2080
  | decide +kernel

theorem ok_root_1_5_5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_1.l.v).add T4_5.l.v).add T5_5.l.v) T1_3.l T2_0.r T3_1.l T4_5.l T5_5.l suffix2080 = some suffix2081 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_1.l.v).add T4_5.l.v).add T5_5.l.v) T1_3.l T2_0.r T3_1.l T4_5.l T5_5.l ([2605033324936096698] ++ tail) = some tail from by
      intro tail
      rfl) suffix2081
  | decide +kernel

theorem ok_root_1_5_5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_1.l.v).add T4_5.l.v).add T5_5.r.v) T1_3.l T2_0.r T3_1.l T4_5.l T5_5.r suffix2081 = some suffix2081 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_1.l.v).add T4_5.l.v).add T5_5.r.v) T1_3.l T2_0.r T3_1.l T4_5.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2081
  | decide +kernel

theorem ok_root_1_5_5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_1.l.v).add T4_5.r.v).add T5_5.l.v) T1_3.l T2_0.r T3_1.l T4_5.r T5_5.l suffix2081 = some suffix2215 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_1.l.v).add T4_5.r.v).add T5_5.l.v) T1_3.l T2_0.r T3_1.l T4_5.r T5_5.l ([0, 13, 3978895093784447642, 13, 3406401379698781090, 0, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 391, 623, 391, 391, 623, 623, 391, 391, 623, 623, 391, 391, 623, 623, 391, 391, 3815718772964804914, 13, 0, 623, 623, 623, 623, 623, 623, 623, 623, 13, 13, 4015064628400626250, 4005749566238550250, 1087271872760147194, 3334018330873571754, 0, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 0, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 13, 13, 13, 0, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 1781230835029846346] ++ tail) = some tail from by
      intro tail
      rfl) suffix2215
  | decide +kernel

theorem ok_root_1_5_5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_1.l.v).add T4_5.r.v).add T5_5.r.v) T1_3.l T2_0.r T3_1.l T4_5.r T5_5.r suffix2215 = some suffix2216 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_1.l.v).add T4_5.r.v).add T5_5.r.v) T1_3.l T2_0.r T3_1.l T4_5.r T5_5.r ([2352172091290334826] ++ tail) = some tail from by
      intro tail
      rfl) suffix2216
  | decide +kernel

theorem ok_root_1_5_5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_1.r.v).add T4_5.l.v).add T5_5.l.v) T1_3.l T2_0.r T3_1.r T4_5.l T5_5.l suffix2216 = some suffix2217 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_1.r.v).add T4_5.l.v).add T5_5.l.v) T1_3.l T2_0.r T3_1.r T4_5.l T5_5.l ([194372086464151222] ++ tail) = some tail from by
      intro tail
      rfl) suffix2217
  | decide +kernel

theorem ok_root_1_5_5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_1.r.v).add T4_5.l.v).add T5_5.r.v) T1_3.l T2_0.r T3_1.r T4_5.l T5_5.r suffix2217 = some suffix2217 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_1.r.v).add T4_5.l.v).add T5_5.r.v) T1_3.l T2_0.r T3_1.r T4_5.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2217
  | decide +kernel

theorem ok_root_1_5_5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_1.r.v).add T4_5.r.v).add T5_5.l.v) T1_3.l T2_0.r T3_1.r T4_5.r T5_5.l suffix2217 = some suffix2382 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_1.r.v).add T4_5.r.v).add T5_5.l.v) T1_3.l T2_0.r T3_1.r T4_5.r T5_5.l ([0, 1576264585276444278, 0, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 2341877462527256698, 5373289966483842, 517921519527778218, 0, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 2099253578600291398, 6265689043516202, 410298938750557582, 1576555745580656954, 0, 391, 391, 391, 391, 623, 623, 623, 391, 391, 391, 391, 391, 623, 623, 391, 391, 391, 391, 391, 391, 623, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 0, 623, 391, 2909639695051260750, 1206972323223507994, 623, 391, 391, 391, 544943255209162010, 391, 1369101815453791070, 391, 391, 391, 905231332932178830, 391, 391, 391, 391, 391, 391, 391, 391, 5808430458968426, 0, 623, 5250844995671498, 623, 623, 6134748484769530, 5686319900202490, 623, 5809147349645122, 623, 623, 623, 6064379807684354, 1351, 1351, 623, 623, 21, 1351, 1351, 21, 5985034783184690, 623, 391, 21, 6178677443786498, 4959998920464074, 168489469873283070, 0, 623, 391, 391, 391, 623, 623, 623, 391, 623, 391, 623, 623, 391, 391, 391, 391, 623, 391, 391, 391, 391, 391, 391, 391, 1068149286953687946, 6591239058340346, 5843537538627786] ++ tail) = some tail from by
      intro tail
      rfl) suffix2382
  | decide +kernel

theorem ok_root_1_5_5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_1.r.v).add T4_5.r.v).add T5_5.r.v) T1_3.l T2_0.r T3_1.r T4_5.r T5_5.r suffix2382 = some suffix2383 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_1.r.v).add T4_5.r.v).add T5_5.r.v) T1_3.l T2_0.r T3_1.r T4_5.r T5_5.r ([1576344145427438010] ++ tail) = some tail from by
      intro tail
      rfl) suffix2383
  | decide +kernel

theorem ok_root_1_5_5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_1.l.v).add T4_5.l.v).add T5_5.l.v) T1_3.r T2_0.l T3_1.l T4_5.l T5_5.l suffix2383 = some suffix2384 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_1.l.v).add T4_5.l.v).add T5_5.l.v) T1_3.r T2_0.l T3_1.l T4_5.l T5_5.l ([2190535317840620394] ++ tail) = some tail from by
      intro tail
      rfl) suffix2384
  | decide +kernel

theorem ok_root_1_5_5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_1.l.v).add T4_5.l.v).add T5_5.r.v) T1_3.r T2_0.l T3_1.l T4_5.l T5_5.r suffix2384 = some suffix2384 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_1.l.v).add T4_5.l.v).add T5_5.r.v) T1_3.r T2_0.l T3_1.l T4_5.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2384
  | decide +kernel

theorem ok_root_1_5_5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_1.l.v).add T4_5.r.v).add T5_5.l.v) T1_3.r T2_0.l T3_1.l T4_5.r T5_5.l suffix2384 = some suffix2430 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_1.l.v).add T4_5.r.v).add T5_5.l.v) T1_3.r T2_0.l T3_1.l T4_5.r T5_5.l ([0, 9, 3671631395179029882, 4068826349568743810, 4546295871150823562, 9, 0, 1351, 1351, 1351, 1351, 1351, 0, 1351, 391, 1351, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 1351, 1351, 1351, 391, 391, 391, 391, 391, 391, 391, 3473516618378200418, 9, 4609530984180815754, 9, 0, 1351, 1351, 391, 391, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2430
  | decide +kernel

theorem ok_root_1_5_5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_1.l.v).add T4_5.r.v).add T5_5.r.v) T1_3.r T2_0.l T3_1.l T4_5.r T5_5.r suffix2430 = some suffix2431 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_1.l.v).add T4_5.r.v).add T5_5.r.v) T1_3.r T2_0.l T3_1.l T4_5.r T5_5.r ([2910918285339985154] ++ tail) = some tail from by
      intro tail
      rfl) suffix2431
  | decide +kernel

theorem ok_root_1_5_5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_1.r.v).add T4_5.l.v).add T5_5.l.v) T1_3.r T2_0.l T3_1.r T4_5.l T5_5.l suffix2431 = some suffix2432 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_1.r.v).add T4_5.l.v).add T5_5.l.v) T1_3.r T2_0.l T3_1.r T4_5.l T5_5.l ([5591905549798146] ++ tail) = some tail from by
      intro tail
      rfl) suffix2432
  | decide +kernel

theorem ok_root_1_5_5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_1.r.v).add T4_5.l.v).add T5_5.r.v) T1_3.r T2_0.l T3_1.r T4_5.l T5_5.r suffix2432 = some suffix2432 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_1.r.v).add T4_5.l.v).add T5_5.r.v) T1_3.r T2_0.l T3_1.r T4_5.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2432
  | decide +kernel

theorem ok_root_1_5_5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_1.r.v).add T4_5.r.v).add T5_5.l.v) T1_3.r T2_0.l T3_1.r T4_5.r T5_5.l suffix2432 = some suffix2487 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_1.r.v).add T4_5.r.v).add T5_5.l.v) T1_3.r T2_0.l T3_1.r T4_5.r T5_5.l ([0, 1693677012661011986, 1963998895606752198, 4714541937857414, 788761032988084218, 1522592651192174114, 0, 1351, 1351, 1351, 1351, 1351, 1351, 1351, 1351, 391, 391, 391, 391, 1351, 1351, 391, 391, 1351, 1351, 1351, 1351, 1351, 1351, 1351, 391, 391, 391, 1351, 1351, 1351, 391, 1792896924772025310, 5650440414148474, 5747489377818154, 4775788154893278, 9, 5737745359046330, 0, 1351, 1351, 1351, 1351, 391, 1351, 1351, 1351, 9, 6213604847433202, 5584882327237630] ++ tail) = some tail from by
      intro tail
      rfl) suffix2487
  | decide +kernel

theorem ok_root_1_5_5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_1.r.v).add T4_5.r.v).add T5_5.r.v) T1_3.r T2_0.l T3_1.r T4_5.r T5_5.r suffix2487 = some suffix2488 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_1.r.v).add T4_5.r.v).add T5_5.r.v) T1_3.r T2_0.l T3_1.r T4_5.r T5_5.r ([977763070303949834] ++ tail) = some tail from by
      intro tail
      rfl) suffix2488
  | decide +kernel

theorem ok_root_1_5_5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_1.l.v).add T4_5.l.v).add T5_5.l.v) T1_3.r T2_0.r T3_1.l T4_5.l T5_5.l suffix2488 = some suffix2489 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_1.l.v).add T4_5.l.v).add T5_5.l.v) T1_3.r T2_0.r T3_1.l T4_5.l T5_5.l ([1767794803222809394] ++ tail) = some tail from by
      intro tail
      rfl) suffix2489
  | decide +kernel

theorem ok_root_1_5_5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_1.l.v).add T4_5.l.v).add T5_5.r.v) T1_3.r T2_0.r T3_1.l T4_5.l T5_5.r suffix2489 = some suffix2489 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_1.l.v).add T4_5.l.v).add T5_5.r.v) T1_3.r T2_0.r T3_1.l T4_5.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2489
  | decide +kernel

theorem ok_root_1_5_5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_1.l.v).add T4_5.r.v).add T5_5.l.v) T1_3.r T2_0.r T3_1.l T4_5.r T5_5.l suffix2489 = some suffix2576 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_1.l.v).add T4_5.r.v).add T5_5.l.v) T1_3.r T2_0.r T3_1.l T4_5.r T5_5.l ([0, 3699847838978538074, 4042244555969075690, 4032920697726601306, 2911401245284903682, 3082001469962709242, 0, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 0, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 3718205284683840218, 13, 2587625856547007502, 13, 0, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 1232526154840512594, 4015381288063646042, 2254148378983623282, 9, 742395731449669454, 1335929824863868358, 526917294548674938, 2767690677547083962] ++ tail) = some tail from by
      intro tail
      rfl) suffix2576
  | decide +kernel

theorem ok_root_1_5_5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_1.l.v).add T4_5.r.v).add T5_5.r.v) T1_3.r T2_0.r T3_1.l T4_5.r T5_5.r suffix2576 = some suffix2580 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_1.l.v).add T4_5.r.v).add T5_5.r.v) T1_3.r T2_0.r T3_1.l T4_5.r T5_5.r ([0, 3406041350718555530, 3307418945616521090, 3019382135302628970] ++ tail) = some tail from by
      intro tail
      rfl) suffix2580
  | decide +kernel

theorem ok_root_1_5_5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_1.r.v).add T4_5.l.v).add T5_5.l.v) T1_3.r T2_0.r T3_1.r T4_5.l T5_5.l suffix2580 = some suffix2581 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_1.r.v).add T4_5.l.v).add T5_5.l.v) T1_3.r T2_0.r T3_1.r T4_5.l T5_5.l ([6607467025640058] ++ tail) = some tail from by
      intro tail
      rfl) suffix2581
  | decide +kernel

theorem ok_root_1_5_5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_1.r.v).add T4_5.l.v).add T5_5.r.v) T1_3.r T2_0.r T3_1.r T4_5.l T5_5.r suffix2581 = some suffix2581 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_1.r.v).add T4_5.l.v).add T5_5.r.v) T1_3.r T2_0.r T3_1.r T4_5.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2581
  | decide +kernel

theorem ok_root_1_5_5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_1.r.v).add T4_5.r.v).add T5_5.l.v) T1_3.r T2_0.r T3_1.r T4_5.r T5_5.l suffix2581 = some suffix2742 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_1.r.v).add T4_5.r.v).add T5_5.l.v) T1_3.r T2_0.r T3_1.r T4_5.r T5_5.l ([0, 5974268813802178, 851933988958378018, 0, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 1351, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 0, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 21, 0, 1351, 1351, 623, 391, 1351, 1351, 1351, 1351, 1351, 391, 391, 1351, 1351, 1351, 1351, 1351, 391, 1351, 1351, 1351, 391, 391, 1351, 5685641983120986, 6818392227916910, 5823795163511562, 0, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 5964601438558634, 6802405495806250, 6274606125406226, 21, 5728322360579818, 0, 1351, 391, 391, 391, 1351, 1351, 391, 391, 391, 391, 391, 391, 391, 391, 391, 1351, 391, 1351, 1351, 391, 391, 0, 391, 391, 391, 391, 391, 391, 391, 21, 6160596478629394, 0, 391, 391, 391, 391, 391, 391, 6634061547411410, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix2742
  | decide +kernel

theorem ok_root_1_5_5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_1.r.v).add T4_5.r.v).add T5_5.r.v) T1_3.r T2_0.r T3_1.r T4_5.r T5_5.r suffix2742 = some suffix2749 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_1.r.v).add T4_5.r.v).add T5_5.r.v) T1_3.r T2_0.r T3_1.r T4_5.r T5_5.r ([0, 1883109113642095690, 1505210617897825882, 5513727667082858, 9, 825576470447723818, 6045925415368226] ++ tail) = some tail from by
      intro tail
      rfl) suffix2749
  | decide +kernel

theorem ok_root_1_5_5 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_0.v).add T3_1.v).add T4_5.v).add T5_5.v) T1_3 T2_0 T3_1 T4_5 T5_5 suffix1912 = some suffix2749 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_3 T2_0 T3_1 T4_5 T5_5 suffix1913 = some suffix2749
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2383)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2080)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2000)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1914)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1914)
            · exact ok_root_1_5_5_b0
            · exact ok_root_1_5_5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1999)
            · exact ok_root_1_5_5_b2
            · exact ok_root_1_5_5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2001)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2001)
            · exact ok_root_1_5_5_b4
            · exact ok_root_1_5_5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2080)
            · exact ok_root_1_5_5_b6
            · exact ok_root_1_5_5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2216)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2081)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2081)
            · exact ok_root_1_5_5_b8
            · exact ok_root_1_5_5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2215)
            · exact ok_root_1_5_5_b10
            · exact ok_root_1_5_5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2217)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2217)
            · exact ok_root_1_5_5_b12
            · exact ok_root_1_5_5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2382)
            · exact ok_root_1_5_5_b14
            · exact ok_root_1_5_5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2488)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2431)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2384)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2384)
            · exact ok_root_1_5_5_b16
            · exact ok_root_1_5_5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2430)
            · exact ok_root_1_5_5_b18
            · exact ok_root_1_5_5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2432)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2432)
            · exact ok_root_1_5_5_b20
            · exact ok_root_1_5_5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2487)
            · exact ok_root_1_5_5_b22
            · exact ok_root_1_5_5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2580)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2489)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2489)
            · exact ok_root_1_5_5_b24
            · exact ok_root_1_5_5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2576)
            · exact ok_root_1_5_5_b26
            · exact ok_root_1_5_5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2581)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2581)
            · exact ok_root_1_5_5_b28
            · exact ok_root_1_5_5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2742)
            · exact ok_root_1_5_5_b30
            · exact ok_root_1_5_5_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay03_00
