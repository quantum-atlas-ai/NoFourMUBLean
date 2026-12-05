import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell04_06.Part006

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay04_06
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_3_6_1_b16_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.r.r T2_6.l.r T3_3.l.r T4_6.l.l T5_1.l.r suffix8371 = some suffix8372 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.r.r T2_6.l.r T3_3.l.r T4_6.l.l T5_1.l.r ([4075764633121768770] ++ tail) = some tail from by
      intro tail
      rfl) suffix8372
  | decide +kernel

theorem ok_root_3_6_1_b16_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.r.r T2_6.l.r T3_3.l.r T4_6.l.r T5_1.l.l suffix8372 = some suffix8373 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.r.r T2_6.l.r T3_3.l.r T4_6.l.r T5_1.l.l ([3499304190166196558] ++ tail) = some tail from by
      intro tail
      rfl) suffix8373
  | decide +kernel

theorem ok_root_3_6_1_b16_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.r.r T2_6.l.r T3_3.l.r T4_6.l.r T5_1.l.r suffix8373 = some suffix8374 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.r.r T2_6.l.r T3_3.l.r T4_6.l.r T5_1.l.r ([3625405194312680078] ++ tail) = some tail from by
      intro tail
      rfl) suffix8374
  | decide +kernel

theorem ok_root_3_6_1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_3.l.v).add T4_6.l.v).add T5_1.l.v) T1_4.r T2_6.l T3_3.l T4_6.l T5_1.l suffix8103 = some suffix8374 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_6.l T3_3.l T4_6.l T5_1.l suffix8104 = some suffix8374
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8234)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8230)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8172)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8138)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8105)
            · exact ok_root_3_6_1_b16_b0
            · exact ok_root_3_6_1_b16_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8139)
            · exact ok_root_3_6_1_b16_b2
            · exact ok_root_3_6_1_b16_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8198)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8173)
            · exact ok_root_3_6_1_b16_b4
            · exact ok_root_3_6_1_b16_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8199)
            · exact ok_root_3_6_1_b16_b6
            · exact ok_root_3_6_1_b16_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8232)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8231)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8230)
            · exact ok_root_3_6_1_b16_b8
            · exact ok_root_3_6_1_b16_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8231)
            · exact ok_root_3_6_1_b16_b10
            · exact ok_root_3_6_1_b16_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8233)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8232)
            · exact ok_root_3_6_1_b16_b12
            · exact ok_root_3_6_1_b16_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8233)
            · exact ok_root_3_6_1_b16_b14
            · exact ok_root_3_6_1_b16_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8368)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8302)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8268)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8235)
            · exact ok_root_3_6_1_b16_b16
            · exact ok_root_3_6_1_b16_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8269)
            · exact ok_root_3_6_1_b16_b18
            · exact ok_root_3_6_1_b16_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8334)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8303)
            · exact ok_root_3_6_1_b16_b20
            · exact ok_root_3_6_1_b16_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8335)
            · exact ok_root_3_6_1_b16_b22
            · exact ok_root_3_6_1_b16_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8371)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8369)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8368)
            · exact ok_root_3_6_1_b16_b24
            · exact ok_root_3_6_1_b16_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8370)
            · exact ok_root_3_6_1_b16_b26
            · exact ok_root_3_6_1_b16_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8372)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8371)
            · exact ok_root_3_6_1_b16_b28
            · exact ok_root_3_6_1_b16_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8373)
            · exact ok_root_3_6_1_b16_b30
            · exact ok_root_3_6_1_b16_b31

theorem ok_root_3_6_1_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.r.l.v) T1_4.r.l T2_6.l.l T3_3.l.l T4_6.l.l T5_1.r.l suffix8375 = some suffix8408 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.r.l.v) T1_4.r.l T2_6.l.l T3_3.l.l T4_6.l.l T5_1.r.l ([0, 351, 351, 351, 351, 351, 4094869316564949922, 351, 351, 4111793456270751122, 4409277244694861762, 3134513024016606282, 3269621274603574850, 4003706996343608802, 4499102903713232898, 3134512912230130874, 3260613920562439866, 351, 351, 351, 351, 351, 351, 351, 351, 4607707800569919026, 4455174647788345418, 351, 4382484456934479602, 4607549445134243410, 4599078678159169658, 4084771901439669410, 1387] ++ tail) = some tail from by
      intro tail
      rfl) suffix8408
  | decide +kernel

theorem ok_root_3_6_1_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.r.r.v) T1_4.r.l T2_6.l.l T3_3.l.l T4_6.l.l T5_1.r.r suffix8408 = some suffix8409 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.r.r.v) T1_4.r.l T2_6.l.l T3_3.l.l T4_6.l.l T5_1.r.r ([3064087068645793086] ++ tail) = some tail from by
      intro tail
      rfl) suffix8409
  | decide +kernel

theorem ok_root_3_6_1_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.r.l.v) T1_4.r.l T2_6.l.l T3_3.l.l T4_6.l.r T5_1.r.l suffix8409 = some suffix8442 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.r.l.v) T1_4.r.l T2_6.l.l T3_3.l.l T4_6.l.r T5_1.r.l ([0, 63, 351, 63, 63, 351, 1387, 1387, 1387, 1972585114397795054, 1594617314444305682, 63, 13, 2080671342145274742, 1387, 1387, 1387, 63, 63, 63, 63, 351, 351, 63, 63, 63, 1387, 63, 63, 1387, 1387, 63, 1387] ++ tail) = some tail from by
      intro tail
      rfl) suffix8442
  | decide +kernel

theorem ok_root_3_6_1_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.r.r.v) T1_4.r.l T2_6.l.l T3_3.l.l T4_6.l.r T5_1.r.r suffix8442 = some suffix8471 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.r.r.v) T1_4.r.l T2_6.l.l T3_3.l.l T4_6.l.r T5_1.r.r ([0, 106050091443547430, 502920273568222782, 6988080014666274, 13, 1387, 773109622413258254, 1387, 16514016116304982, 1253100205807437914, 1316036251196852466, 952084707126480070, 13, 351, 1633657331492249598, 63, 458068832039464286, 351, 1714651601422167942, 1387, 1387, 2820009828972329418, 2461053795560332774, 1862106502098937786, 13, 1387, 2479050661522579334, 1387, 1387] ++ tail) = some tail from by
      intro tail
      rfl) suffix8471
  | decide +kernel

theorem ok_root_3_6_1_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.r.l.v) T1_4.r.l T2_6.l.l T3_3.l.r T4_6.l.l T5_1.r.l suffix8471 = some suffix8504 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.r.l.v) T1_4.r.l T2_6.l.l T3_3.l.r T4_6.l.l T5_1.r.l ([0, 4327965885702133906, 4274819693040114782, 1387, 2972384246909861534, 4273922604115163362, 4481800437544000838, 695, 3134513558273597302, 17, 4373002045251508298, 3134512809050350874, 3269620986522363682, 17, 17, 17, 3278628056793999234, 351, 4419686337167235970, 351, 351, 4607997538342451498, 4563704639286942742, 695, 1387, 4607391081100244594, 4607953893043869866, 1387, 1387, 4607250300653958818, 4607839492244781290, 3904627787219354986, 4445059690678163450] ++ tail) = some tail from by
      intro tail
      rfl) suffix8504
  | decide +kernel

theorem ok_root_3_6_1_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.r.r.v) T1_4.r.l T2_6.l.l T3_3.l.r T4_6.l.l T5_1.r.r suffix8504 = some suffix8505 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.r.r.v) T1_4.r.l T2_6.l.l T3_3.l.r T4_6.l.l T5_1.r.r ([3432880950462127966] ++ tail) = some tail from by
      intro tail
      rfl) suffix8505
  | decide +kernel

theorem ok_root_3_6_1_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.r.l.v) T1_4.r.l T2_6.l.l T3_3.l.r T4_6.l.r T5_1.r.l suffix8505 = some suffix8538 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.r.l.v) T1_4.r.l T2_6.l.l T3_3.l.r T4_6.l.r T5_1.r.l ([0, 695, 1387, 695, 1387, 695, 1387, 695, 1387, 1387, 1387, 1387, 1387, 2251807861546402906, 1909534821825537602, 695, 1387, 351, 351, 695, 1387, 695, 695, 695, 695, 1387, 1387, 695, 1387, 695, 1387, 695, 1387] ++ tail) = some tail from by
      intro tail
      rfl) suffix8538
  | decide +kernel

theorem ok_root_3_6_1_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.r.r.v) T1_4.r.l T2_6.l.l T3_3.l.r T4_6.l.r T5_1.r.r suffix8538 = some suffix8571 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.r.r.v) T1_4.r.l T2_6.l.l T3_3.l.r T4_6.l.r T5_1.r.r ([0, 1387, 1007287813669998046, 1387, 304752990792453206, 934790797233261950, 1200951221941276094, 1387, 565979180977278038, 1387988291917261202, 979097508403498446, 1387, 13, 1468947531850459730, 1096243746080403110, 1387, 42858958971415514, 1387, 1387, 1387, 1387, 1387, 1387, 1387, 1387, 1387, 1387, 1387, 1387, 1387, 2479129387778899966, 1387, 1387] ++ tail) = some tail from by
      intro tail
      rfl) suffix8571
  | decide +kernel

theorem ok_root_3_6_1_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.r.l.v) T1_4.r.l T2_6.l.r T3_3.l.l T4_6.l.l T5_1.r.l suffix8571 = some suffix8572 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.r.l.v) T1_4.r.l T2_6.l.r T3_3.l.l T4_6.l.l T5_1.r.l ([3580369562782750602] ++ tail) = some tail from by
      intro tail
      rfl) suffix8572
  | decide +kernel

theorem ok_root_3_6_1_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.r.r.v) T1_4.r.l T2_6.l.r T3_3.l.l T4_6.l.l T5_1.r.r suffix8572 = some suffix8573 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.r.r.v) T1_4.r.l T2_6.l.r T3_3.l.l T4_6.l.l T5_1.r.r ([3459537640792005178] ++ tail) = some tail from by
      intro tail
      rfl) suffix8573
  | decide +kernel

theorem ok_root_3_6_1_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.r.l.v) T1_4.r.l T2_6.l.r T3_3.l.l T4_6.l.r T5_1.r.l suffix8573 = some suffix8574 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.r.l.v) T1_4.r.l T2_6.l.r T3_3.l.l T4_6.l.r T5_1.r.l ([2639118039300687130] ++ tail) = some tail from by
      intro tail
      rfl) suffix8574
  | decide +kernel

theorem ok_root_3_6_1_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.r.r.v) T1_4.r.l T2_6.l.r T3_3.l.l T4_6.l.r T5_1.r.r suffix8574 = some suffix8575 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.r.r.v) T1_4.r.l T2_6.l.r T3_3.l.l T4_6.l.r T5_1.r.r ([2459704266479933634] ++ tail) = some tail from by
      intro tail
      rfl) suffix8575
  | decide +kernel

theorem ok_root_3_6_1_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.r.l.v) T1_4.r.l T2_6.l.r T3_3.l.r T4_6.l.l T5_1.r.l suffix8575 = some suffix8576 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.r.l.v) T1_4.r.l T2_6.l.r T3_3.l.r T4_6.l.l T5_1.r.l ([3440757669090166810] ++ tail) = some tail from by
      intro tail
      rfl) suffix8576
  | decide +kernel

theorem ok_root_3_6_1_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.r.r.v) T1_4.r.l T2_6.l.r T3_3.l.r T4_6.l.l T5_1.r.r suffix8576 = some suffix8577 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.r.r.v) T1_4.r.l T2_6.l.r T3_3.l.r T4_6.l.l T5_1.r.r ([3787535290860649306] ++ tail) = some tail from by
      intro tail
      rfl) suffix8577
  | decide +kernel

theorem ok_root_3_6_1_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.r.l.v) T1_4.r.l T2_6.l.r T3_3.l.r T4_6.l.r T5_1.r.l suffix8577 = some suffix8578 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.r.l.v) T1_4.r.l T2_6.l.r T3_3.l.r T4_6.l.r T5_1.r.l ([2729189576284112450] ++ tail) = some tail from by
      intro tail
      rfl) suffix8578
  | decide +kernel

theorem ok_root_3_6_1_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.r.r.v) T1_4.r.l T2_6.l.r T3_3.l.r T4_6.l.r T5_1.r.r suffix8578 = some suffix8579 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.r.r.v) T1_4.r.l T2_6.l.r T3_3.l.r T4_6.l.r T5_1.r.r ([2675366874921912738] ++ tail) = some tail from by
      intro tail
      rfl) suffix8579
  | decide +kernel

theorem ok_root_3_6_1_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.r.l.v) T1_4.r.r T2_6.l.l T3_3.l.l T4_6.l.l T5_1.r.l suffix8579 = some suffix8610 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.r.l.v) T1_4.r.r T2_6.l.l T3_3.l.l T4_6.l.l T5_1.r.l ([0, 351, 351, 351, 351, 351, 351, 351, 351, 351, 5, 351, 351, 4608243932386866954, 4572650455628257474, 351, 351, 351, 351, 351, 351, 351, 351, 351, 5, 351, 351, 4608705460755986314, 5, 351, 351] ++ tail) = some tail from by
      intro tail
      rfl) suffix8610
  | decide +kernel

theorem ok_root_3_6_1_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.r.r.v) T1_4.r.r T2_6.l.l T3_3.l.l T4_6.l.l T5_1.r.r suffix8610 = some suffix8611 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.r.r.v) T1_4.r.r T2_6.l.l T3_3.l.l T4_6.l.l T5_1.r.r ([3519556737071848322] ++ tail) = some tail from by
      intro tail
      rfl) suffix8611
  | decide +kernel

theorem ok_root_3_6_1_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.r.l.v) T1_4.r.r T2_6.l.l T3_3.l.l T4_6.l.r T5_1.r.l suffix8611 = some suffix8644 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.r.l.v) T1_4.r.r T2_6.l.l T3_3.l.l T4_6.l.r T5_1.r.l ([0, 63, 63, 63, 63, 63, 351, 63, 63, 63, 63, 63, 63, 351, 351, 63, 63, 63, 63, 63, 63, 63, 351, 63, 63, 63, 63, 63, 63, 351, 351, 63, 63] ++ tail) = some tail from by
      intro tail
      rfl) suffix8644
  | decide +kernel

theorem ok_root_3_6_1_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.r.r.v) T1_4.r.r T2_6.l.l T3_3.l.l T4_6.l.r T5_1.r.r suffix8644 = some suffix8675 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.r.r.v) T1_4.r.r T2_6.l.l T3_3.l.l T4_6.l.r T5_1.r.r ([0, 351, 5, 63, 1534767126841405134, 351, 1387, 63, 1387, 2479253308041074806, 5, 63, 1921405112517926654, 1387, 1387, 1387, 1387, 351, 63, 2904247557058273278, 351, 351, 63, 1387, 5, 63, 5, 351, 5, 63, 1387] ++ tail) = some tail from by
      intro tail
      rfl) suffix8675
  | decide +kernel

theorem ok_root_3_6_1_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.r.l.v) T1_4.r.r T2_6.l.l T3_3.l.r T4_6.l.l T5_1.r.l suffix8675 = some suffix8708 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.r.l.v) T1_4.r.r T2_6.l.l T3_3.l.r T4_6.l.l T5_1.r.l ([0, 351, 351, 351, 351, 4608652486285556026, 4591192116465507186, 695, 1387, 4608111965230241562, 4608564851898407146, 1387, 1387, 4607997573071394618, 4608468051892058386, 695, 1387, 351, 351, 351, 351, 4609065674902632778, 4582483795403348754, 695, 1387, 4608599873288476562, 4608969231508216090, 4608380185854039682, 1387, 21, 4608898811211954490, 4608270200331638426, 1387] ++ tail) = some tail from by
      intro tail
      rfl) suffix8708
  | decide +kernel

theorem ok_root_3_6_1_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.r.r.v) T1_4.r.r T2_6.l.l T3_3.l.r T4_6.l.l T5_1.r.r suffix8708 = some suffix8709 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.r.r.v) T1_4.r.r T2_6.l.l T3_3.l.r T4_6.l.l T5_1.r.r ([3789570318381620406] ++ tail) = some tail from by
      intro tail
      rfl) suffix8709
  | decide +kernel

theorem ok_root_3_6_1_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.r.l.v) T1_4.r.r T2_6.l.l T3_3.l.r T4_6.l.r T5_1.r.l suffix8709 = some suffix8742 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.r.l.v) T1_4.r.r T2_6.l.l T3_3.l.r T4_6.l.r T5_1.r.l ([0, 351, 351, 351, 351, 695, 695, 695, 695, 695, 1387, 695, 1387, 695, 1387, 695, 695, 351, 351, 63, 351, 695, 351, 695, 695, 1387, 351, 695, 1387, 695, 1387, 695, 695] ++ tail) = some tail from by
      intro tail
      rfl) suffix8742
  | decide +kernel

theorem ok_root_3_6_1_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.r.r.v) T1_4.r.r T2_6.l.l T3_3.l.r T4_6.l.r T5_1.r.r suffix8742 = some suffix8775 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.r.r.v) T1_4.r.r T2_6.l.l T3_3.l.r T4_6.l.r T5_1.r.r ([0, 351, 1387, 351, 1387, 1387, 1387, 1387, 1387, 1387, 1387, 1387, 1387, 1387, 1387, 1387, 1387, 351, 1387, 351, 1387, 1387, 1387, 1387, 1387, 1387, 1387, 1387, 1387, 1387, 1387, 1387, 1387] ++ tail) = some tail from by
      intro tail
      rfl) suffix8775
  | decide +kernel

theorem ok_root_3_6_1_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.r.l.v) T1_4.r.r T2_6.l.r T3_3.l.l T4_6.l.l T5_1.r.l suffix8775 = some suffix8776 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.r.l.v) T1_4.r.r T2_6.l.r T3_3.l.l T4_6.l.l T5_1.r.l ([4211664493257692994] ++ tail) = some tail from by
      intro tail
      rfl) suffix8776
  | decide +kernel

theorem ok_root_3_6_1_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.r.r.v) T1_4.r.r T2_6.l.r T3_3.l.l T4_6.l.l T5_1.r.r suffix8776 = some suffix8777 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.r.r.v) T1_4.r.r T2_6.l.r T3_3.l.l T4_6.l.l T5_1.r.r ([3690060505549904258] ++ tail) = some tail from by
      intro tail
      rfl) suffix8777
  | decide +kernel

theorem ok_root_3_6_1_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.r.l.v) T1_4.r.r T2_6.l.r T3_3.l.l T4_6.l.r T5_1.r.l suffix8777 = some suffix8778 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.r.l.v) T1_4.r.r T2_6.l.r T3_3.l.l T4_6.l.r T5_1.r.l ([4291938922877022934] ++ tail) = some tail from by
      intro tail
      rfl) suffix8778
  | decide +kernel

theorem ok_root_3_6_1_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.r.r.v) T1_4.r.r T2_6.l.r T3_3.l.l T4_6.l.r T5_1.r.r suffix8778 = some suffix8779 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.r.r.v) T1_4.r.r T2_6.l.r T3_3.l.l T4_6.l.r T5_1.r.r ([3509715047691589706] ++ tail) = some tail from by
      intro tail
      rfl) suffix8779
  | decide +kernel

theorem ok_root_3_6_1_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.r.l.v) T1_4.r.r T2_6.l.r T3_3.l.r T4_6.l.l T5_1.r.l suffix8779 = some suffix8780 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.r.l.v) T1_4.r.r T2_6.l.r T3_3.l.r T4_6.l.l T5_1.r.l ([4607207195875055530] ++ tail) = some tail from by
      intro tail
      rfl) suffix8780
  | decide +kernel

theorem ok_root_3_6_1_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.r.r.v) T1_4.r.r T2_6.l.r T3_3.l.r T4_6.l.l T5_1.r.r suffix8780 = some suffix8781 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.r.r.v) T1_4.r.r T2_6.l.r T3_3.l.r T4_6.l.l T5_1.r.r ([3968852673846843962] ++ tail) = some tail from by
      intro tail
      rfl) suffix8781
  | decide +kernel

theorem ok_root_3_6_1_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.r.l.v) T1_4.r.r T2_6.l.r T3_3.l.r T4_6.l.r T5_1.r.l suffix8781 = some suffix8782 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.r.l.v) T1_4.r.r T2_6.l.r T3_3.l.r T4_6.l.r T5_1.r.l ([3940657618805011650] ++ tail) = some tail from by
      intro tail
      rfl) suffix8782
  | decide +kernel

theorem ok_root_3_6_1_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.r.r.v) T1_4.r.r T2_6.l.r T3_3.l.r T4_6.l.r T5_1.r.r suffix8782 = some suffix8783 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.r.r.v) T1_4.r.r T2_6.l.r T3_3.l.r T4_6.l.r T5_1.r.r ([3887388710286661946] ++ tail) = some tail from by
      intro tail
      rfl) suffix8783
  | decide +kernel

theorem ok_root_3_6_1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_3.l.v).add T4_6.l.v).add T5_1.r.v) T1_4.r T2_6.l T3_3.l T4_6.l T5_1.r suffix8374 = some suffix8783 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_6.l T3_3.l T4_6.l T5_1.r suffix8375 = some suffix8783
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8579)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8571)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8471)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8409)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8408)
            · exact ok_root_3_6_1_b17_b0
            · exact ok_root_3_6_1_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8442)
            · exact ok_root_3_6_1_b17_b2
            · exact ok_root_3_6_1_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8505)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8504)
            · exact ok_root_3_6_1_b17_b4
            · exact ok_root_3_6_1_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8538)
            · exact ok_root_3_6_1_b17_b6
            · exact ok_root_3_6_1_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8575)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8573)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8572)
            · exact ok_root_3_6_1_b17_b8
            · exact ok_root_3_6_1_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8574)
            · exact ok_root_3_6_1_b17_b10
            · exact ok_root_3_6_1_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8577)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8576)
            · exact ok_root_3_6_1_b17_b12
            · exact ok_root_3_6_1_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8578)
            · exact ok_root_3_6_1_b17_b14
            · exact ok_root_3_6_1_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8775)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8675)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8611)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8610)
            · exact ok_root_3_6_1_b17_b16
            · exact ok_root_3_6_1_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8644)
            · exact ok_root_3_6_1_b17_b18
            · exact ok_root_3_6_1_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8709)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8708)
            · exact ok_root_3_6_1_b17_b20
            · exact ok_root_3_6_1_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8742)
            · exact ok_root_3_6_1_b17_b22
            · exact ok_root_3_6_1_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8779)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8777)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8776)
            · exact ok_root_3_6_1_b17_b24
            · exact ok_root_3_6_1_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8778)
            · exact ok_root_3_6_1_b17_b26
            · exact ok_root_3_6_1_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8781)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8780)
            · exact ok_root_3_6_1_b17_b28
            · exact ok_root_3_6_1_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8782)
            · exact ok_root_3_6_1_b17_b30
            · exact ok_root_3_6_1_b17_b31

theorem ok_root_3_6_1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_3.l.v).add T4_6.r.v).add T5_1.l.v) T1_4.r T2_6.l T3_3.l T4_6.r T5_1.l suffix8783 = some suffix8909 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_3.l.v).add T4_6.r.v).add T5_1.l.v) T1_4.r T2_6.l T3_3.l T4_6.r T5_1.l ([0, 1720840665706106886, 0, 63, 63, 63, 695, 63, 63, 63, 779483374253904294, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 339137762751746382, 1891520071914197086, 0, 695, 695, 14649890910876678, 695, 695, 851426619099320774, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 698480153587405086, 695, 695, 695, 564067055301390846, 1855527026269609990, 2089678627115295222, 2631275038345256966, 0, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 1, 1560025931000811526, 2775016392526561286, 0, 695, 63, 695, 63, 695, 695, 695, 695, 695, 63, 695, 63, 695, 695, 695, 695, 695, 63, 63, 63, 695, 695, 695, 695, 695, 63, 695, 63, 695, 695, 695, 695, 2190080775979954182, 1658823759361388550, 2775043326291066886, 2918639605083865094, 2198793757106626566] ++ tail) = some tail from by
      intro tail
      rfl) suffix8909
  | decide +kernel

theorem ok_root_3_6_1_b19_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_1.r.l.v) T1_4.r.l T2_6.l.l T3_3.l.l T4_6.r.l T5_1.r.l suffix8910 = some suffix8930 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_1.r.l.v) T1_4.r.l T2_6.l.l T3_3.l.l T4_6.r.l T5_1.r.l ([0, 63, 63, 63, 1387, 63, 13, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63] ++ tail) = some tail from by
      intro tail
      rfl) suffix8930
  | decide +kernel

theorem ok_root_3_6_1_b19_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_1.r.r.v) T1_4.r.l T2_6.l.l T3_3.l.l T4_6.r.l T5_1.r.r suffix8930 = some suffix8931 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_1.r.r.v) T1_4.r.l T2_6.l.l T3_3.l.l T4_6.r.l T5_1.r.r ([547200545340082690] ++ tail) = some tail from by
      intro tail
      rfl) suffix8931
  | decide +kernel

theorem ok_root_3_6_1_b19_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_1.r.l.v) T1_4.r.l T2_6.l.l T3_3.l.l T4_6.r.r T5_1.r.l suffix8931 = some suffix8932 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_1.r.l.v) T1_4.r.l T2_6.l.l T3_3.l.l T4_6.r.r T5_1.r.l ([15494315186287890] ++ tail) = some tail from by
      intro tail
      rfl) suffix8932
  | decide +kernel

theorem ok_root_3_6_1_b19_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_1.r.r.v) T1_4.r.l T2_6.l.l T3_3.l.l T4_6.r.r T5_1.r.r suffix8932 = some suffix8933 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_1.r.r.v) T1_4.r.l T2_6.l.l T3_3.l.l T4_6.r.r T5_1.r.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix8933
  | decide +kernel

theorem ok_root_3_6_1_b19_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_1.r.l.v) T1_4.r.l T2_6.l.l T3_3.l.r T4_6.r.l T5_1.r.l suffix8933 = some suffix8960 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_1.r.l.v) T1_4.r.l T2_6.l.l T3_3.l.r T4_6.r.l T5_1.r.l ([0, 1387, 1387, 6214188015408650, 13, 695, 1387, 545709609381843870, 1387, 608680839302665158, 1387, 695, 1387, 63, 1387, 695, 695, 695, 1387, 1387, 1387, 1387, 1387, 695, 1387, 695, 1387] ++ tail) = some tail from by
      intro tail
      rfl) suffix8960
  | decide +kernel

theorem ok_root_3_6_1_b19_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_1.r.r.v) T1_4.r.l T2_6.l.l T3_3.l.r T4_6.r.l T5_1.r.r suffix8960 = some suffix8961 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_1.r.r.v) T1_4.r.l T2_6.l.l T3_3.l.r T4_6.r.l T5_1.r.r ([799252590388300498] ++ tail) = some tail from by
      intro tail
      rfl) suffix8961
  | decide +kernel

theorem ok_root_3_6_1_b19_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_1.r.l.v) T1_4.r.l T2_6.l.l T3_3.l.r T4_6.r.r T5_1.r.l suffix8961 = some suffix8962 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_1.r.l.v) T1_4.r.l T2_6.l.l T3_3.l.r T4_6.r.r T5_1.r.l ([267537564342678970] ++ tail) = some tail from by
      intro tail
      rfl) suffix8962
  | decide +kernel

theorem ok_root_3_6_1_b19_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_1.r.r.v) T1_4.r.l T2_6.l.l T3_3.l.r T4_6.r.r T5_1.r.r suffix8962 = some suffix8963 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_1.r.r.v) T1_4.r.l T2_6.l.l T3_3.l.r T4_6.r.r T5_1.r.r ([88009304790194458] ++ tail) = some tail from by
      intro tail
      rfl) suffix8963
  | decide +kernel

theorem ok_root_3_6_1_b19_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_1.r.l.v) T1_4.r.l T2_6.l.r T3_3.l.l T4_6.r.l T5_1.r.l suffix8963 = some suffix8964 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_1.r.l.v) T1_4.r.l T2_6.l.r T3_3.l.l T4_6.r.l T5_1.r.l ([1540961146782639006] ++ tail) = some tail from by
      intro tail
      rfl) suffix8964
  | decide +kernel

theorem ok_root_3_6_1_b19_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_1.r.r.v) T1_4.r.l T2_6.l.r T3_3.l.l T4_6.r.l T5_1.r.r suffix8964 = some suffix8965 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_1.r.r.v) T1_4.r.l T2_6.l.r T3_3.l.l T4_6.r.l T5_1.r.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix8965
  | decide +kernel

theorem ok_root_3_6_1_b19_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_1.r.l.v) T1_4.r.l T2_6.l.r T3_3.l.l T4_6.r.r T5_1.r.l suffix8965 = some suffix8965 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_1.r.l.v) T1_4.r.l T2_6.l.r T3_3.l.l T4_6.r.r T5_1.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8965
  | decide +kernel

theorem ok_root_3_6_1_b19_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_1.r.r.v) T1_4.r.l T2_6.l.r T3_3.l.l T4_6.r.r T5_1.r.r suffix8965 = some suffix8965 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_1.r.r.v) T1_4.r.l T2_6.l.r T3_3.l.l T4_6.r.r T5_1.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8965
  | decide +kernel

theorem ok_root_3_6_1_b19_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_1.r.l.v) T1_4.r.l T2_6.l.r T3_3.l.r T4_6.r.l T5_1.r.l suffix8965 = some suffix8966 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_1.r.l.v) T1_4.r.l T2_6.l.r T3_3.l.r T4_6.r.l T5_1.r.l ([1738714909973857346] ++ tail) = some tail from by
      intro tail
      rfl) suffix8966
  | decide +kernel

theorem ok_root_3_6_1_b19_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_1.r.r.v) T1_4.r.l T2_6.l.r T3_3.l.r T4_6.r.l T5_1.r.r suffix8966 = some suffix8967 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_1.r.r.v) T1_4.r.l T2_6.l.r T3_3.l.r T4_6.r.l T5_1.r.r ([1523289794818574258] ++ tail) = some tail from by
      intro tail
      rfl) suffix8967
  | decide +kernel

theorem ok_root_3_6_1_b19_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_1.r.l.v) T1_4.r.l T2_6.l.r T3_3.l.r T4_6.r.r T5_1.r.l suffix8967 = some suffix8967 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_1.r.l.v) T1_4.r.l T2_6.l.r T3_3.l.r T4_6.r.r T5_1.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8967
  | decide +kernel

theorem ok_root_3_6_1_b19_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_1.r.r.v) T1_4.r.l T2_6.l.r T3_3.l.r T4_6.r.r T5_1.r.r suffix8967 = some suffix8967 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_1.r.r.v) T1_4.r.l T2_6.l.r T3_3.l.r T4_6.r.r T5_1.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8967
  | decide +kernel

theorem ok_root_3_6_1_b19_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_1.r.l.v) T1_4.r.r T2_6.l.l T3_3.l.l T4_6.r.l T5_1.r.l suffix8967 = some suffix9000 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_1.r.l.v) T1_4.r.r T2_6.l.l T3_3.l.l T4_6.r.l T5_1.r.l ([0, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63] ++ tail) = some tail from by
      intro tail
      rfl) suffix9000
  | decide +kernel

theorem ok_root_3_6_1_b19_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_1.r.r.v) T1_4.r.r T2_6.l.l T3_3.l.l T4_6.r.l T5_1.r.r suffix9000 = some suffix9027 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_1.r.r.v) T1_4.r.r T2_6.l.l T3_3.l.l T4_6.r.l T5_1.r.r ([0, 63, 63, 63, 63, 1387, 63, 63, 63, 63, 63, 1387, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63] ++ tail) = some tail from by
      intro tail
      rfl) suffix9027
  | decide +kernel

theorem ok_root_3_6_1_b19_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_1.r.l.v) T1_4.r.r T2_6.l.l T3_3.l.l T4_6.r.r T5_1.r.l suffix9027 = some suffix9043 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_1.r.l.v) T1_4.r.r T2_6.l.l T3_3.l.l T4_6.r.r T5_1.r.l ([0, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63] ++ tail) = some tail from by
      intro tail
      rfl) suffix9043
  | decide +kernel

theorem ok_root_3_6_1_b19_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_1.r.r.v) T1_4.r.r T2_6.l.l T3_3.l.l T4_6.r.r T5_1.r.r suffix9043 = some suffix9044 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_1.r.r.v) T1_4.r.r T2_6.l.l T3_3.l.l T4_6.r.r T5_1.r.r ([493861036909815706] ++ tail) = some tail from by
      intro tail
      rfl) suffix9044
  | decide +kernel

theorem ok_root_3_6_1_b19_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_1.r.l.v) T1_4.r.r T2_6.l.l T3_3.l.r T4_6.r.l T5_1.r.l suffix9044 = some suffix9077 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_1.r.l.v) T1_4.r.r T2_6.l.l T3_3.l.r T4_6.r.l T5_1.r.l ([0, 63, 63, 63, 63, 695, 695, 695, 695, 63, 63, 63, 63, 695, 695, 695, 1387, 63, 63, 63, 63, 695, 695, 695, 695, 63, 63, 63, 63, 695, 695, 695, 695] ++ tail) = some tail from by
      intro tail
      rfl) suffix9077
  | decide +kernel

theorem ok_root_3_6_1_b19_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_1.r.r.v) T1_4.r.r T2_6.l.l T3_3.l.r T4_6.r.l T5_1.r.r suffix9077 = some suffix9110 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_1.r.r.v) T1_4.r.r T2_6.l.l T3_3.l.r T4_6.r.l T5_1.r.r ([0, 1387, 1387, 63, 1387, 1387, 1387, 1387, 1387, 1387, 1387, 63, 1387, 1387, 1387, 1387, 1387, 63, 1387, 63, 1387, 1375, 1387, 1375, 1387, 63, 1387, 63, 63, 1387, 1387, 1387, 1387] ++ tail) = some tail from by
      intro tail
      rfl) suffix9110
  | decide +kernel

theorem ok_root_3_6_1_b19_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_1.r.l.v) T1_4.r.r T2_6.l.l T3_3.l.r T4_6.r.r T5_1.r.l suffix9110 = some suffix9135 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_1.r.l.v) T1_4.r.r T2_6.l.l T3_3.l.r T4_6.r.r T5_1.r.l ([0, 63, 63, 695, 1375, 63, 63, 1375, 1387, 63, 63, 63, 63, 695, 1375, 1375, 1375, 63, 63, 63, 63, 695, 63, 1375, 1375] ++ tail) = some tail from by
      intro tail
      rfl) suffix9135
  | decide +kernel

theorem ok_root_3_6_1_b19_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_1.r.r.v) T1_4.r.r T2_6.l.l T3_3.l.r T4_6.r.r T5_1.r.r suffix9135 = some suffix9136 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_1.r.r.v) T1_4.r.r T2_6.l.l T3_3.l.r T4_6.r.r T5_1.r.r ([827030505863776386] ++ tail) = some tail from by
      intro tail
      rfl) suffix9136
  | decide +kernel

theorem ok_root_3_6_1_b19_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_1.r.l.v) T1_4.r.r T2_6.l.r T3_3.l.l T4_6.r.l T5_1.r.l suffix9136 = some suffix9150 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_1.r.l.v) T1_4.r.r T2_6.l.r T3_3.l.l T4_6.r.l T5_1.r.l ([0, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63] ++ tail) = some tail from by
      intro tail
      rfl) suffix9150
  | decide +kernel

theorem ok_root_3_6_1_b19_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_1.r.r.v) T1_4.r.r T2_6.l.r T3_3.l.l T4_6.r.l T5_1.r.r suffix9150 = some suffix9156 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_1.r.r.v) T1_4.r.r T2_6.l.r T3_3.l.l T4_6.r.l T5_1.r.r ([0, 63, 63, 63, 1387, 63] ++ tail) = some tail from by
      intro tail
      rfl) suffix9156
  | decide +kernel

theorem ok_root_3_6_1_b19_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_1.r.l.v) T1_4.r.r T2_6.l.r T3_3.l.l T4_6.r.r T5_1.r.l suffix9156 = some suffix9157 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_1.r.l.v) T1_4.r.r T2_6.l.r T3_3.l.l T4_6.r.r T5_1.r.l ([1613735527870996486] ++ tail) = some tail from by
      intro tail
      rfl) suffix9157
  | decide +kernel

theorem ok_root_3_6_1_b19_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_1.r.r.v) T1_4.r.r T2_6.l.r T3_3.l.l T4_6.r.r T5_1.r.r suffix9157 = some suffix9158 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_1.r.r.v) T1_4.r.r T2_6.l.r T3_3.l.l T4_6.r.r T5_1.r.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix9158
  | decide +kernel

theorem ok_root_3_6_1_b19_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_1.r.l.v) T1_4.r.r T2_6.l.r T3_3.l.r T4_6.r.l T5_1.r.l suffix9158 = some suffix9183 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_1.r.l.v) T1_4.r.r T2_6.l.r T3_3.l.r T4_6.r.l T5_1.r.l ([0, 1387, 1387, 63, 63, 695, 1387, 1387, 1387, 1387, 1387, 63, 63, 63, 63, 695, 1387, 695, 1387, 3143581787643715590, 1387, 63, 3125505764893196406, 1387, 1387] ++ tail) = some tail from by
      intro tail
      rfl) suffix9183
  | decide +kernel

theorem ok_root_3_6_1_b19_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_1.r.r.v) T1_4.r.r T2_6.l.r T3_3.l.r T4_6.r.l T5_1.r.r suffix9183 = some suffix9200 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_1.r.r.v) T1_4.r.r T2_6.l.r T3_3.l.r T4_6.r.l T5_1.r.r ([0, 1387, 1387, 1387, 1387, 1387, 1387, 1387, 63, 1387, 1387, 1387, 1387, 1387, 1387, 1387, 1387] ++ tail) = some tail from by
      intro tail
      rfl) suffix9200
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay04_06
