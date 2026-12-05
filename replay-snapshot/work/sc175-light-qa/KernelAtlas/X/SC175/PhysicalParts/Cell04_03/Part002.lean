import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell04_03.Part001

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay04_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_10_1_10_b7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.r.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_4.l.r T2_3.l.r T3_10.r.r T4_1.r.r T5_10.r.r suffix3048 = some suffix3049 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.r.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_4.l.r T2_3.l.r T3_10.r.r T4_1.r.r T5_10.r.r ([4537482185531259506] ++ tail) = some tail from by
      intro tail
      rfl) suffix3049
  | decide +kernel

theorem ok_root_10_1_10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_10.r.v).add T4_1.r.v).add T5_10.r.v) T1_4.l T2_3.l T3_10.r T4_1.r T5_10.r suffix2748 = some suffix3049 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.l T2_3.l T3_10.r T4_1.r T5_10.r suffix2749 = some suffix3049
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2785)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2770)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2770)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2759)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2750)
            · exact ok_root_10_1_10_b7_b0
            · exact ok_root_10_1_10_b7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2760)
            · exact ok_root_10_1_10_b7_b2
            · exact ok_root_10_1_10_b7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2770)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2770)
            · exact ok_root_10_1_10_b7_b4
            · exact ok_root_10_1_10_b7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2770)
            · exact ok_root_10_1_10_b7_b6
            · exact ok_root_10_1_10_b7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2784)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2772)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2771)
            · exact ok_root_10_1_10_b7_b8
            · exact ok_root_10_1_10_b7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2783)
            · exact ok_root_10_1_10_b7_b10
            · exact ok_root_10_1_10_b7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2784)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2784)
            · exact ok_root_10_1_10_b7_b12
            · exact ok_root_10_1_10_b7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2784)
            · exact ok_root_10_1_10_b7_b14
            · exact ok_root_10_1_10_b7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2917)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2913)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2849)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2818)
            · exact ok_root_10_1_10_b7_b16
            · exact ok_root_10_1_10_b7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2881)
            · exact ok_root_10_1_10_b7_b18
            · exact ok_root_10_1_10_b7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2915)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2914)
            · exact ok_root_10_1_10_b7_b20
            · exact ok_root_10_1_10_b7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2916)
            · exact ok_root_10_1_10_b7_b22
            · exact ok_root_10_1_10_b7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3045)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2981)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2948)
            · exact ok_root_10_1_10_b7_b24
            · exact ok_root_10_1_10_b7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3012)
            · exact ok_root_10_1_10_b7_b26
            · exact ok_root_10_1_10_b7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3047)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3046)
            · exact ok_root_10_1_10_b7_b28
            · exact ok_root_10_1_10_b7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3048)
            · exact ok_root_10_1_10_b7_b30
            · exact ok_root_10_1_10_b7_b31

theorem ok_root_10_1_10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_10.l.v).add T4_1.l.v).add T5_10.l.v) T1_4.l T2_3.r T3_10.l T4_1.l T5_10.l suffix3049 = some suffix3050 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_10.l.v).add T4_1.l.v).add T5_10.l.v) T1_4.l T2_3.r T3_10.l T4_1.l T5_10.l ([2098684850854447170] ++ tail) = some tail from by
      intro tail
      rfl) suffix3050
  | decide +kernel

theorem ok_root_10_1_10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_10.l.v).add T4_1.l.v).add T5_10.r.v) T1_4.l T2_3.r T3_10.l T4_1.l T5_10.r suffix3050 = some suffix3082 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_10.l.v).add T4_1.l.v).add T5_10.r.v) T1_4.l T2_3.r T3_10.l T4_1.l T5_10.r ([0, 788137853438170890, 4713931192752282, 17, 1468180216369297738, 382814118492346346, 914238832016725386, 4687843511236394, 17, 1954569053212309666, 2152727763556886090, 0, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 2206770615655863858] ++ tail) = some tail from by
      intro tail
      rfl) suffix3082
  | decide +kernel

theorem ok_root_10_1_10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_10.l.v).add T4_1.r.v).add T5_10.l.v) T1_4.l T2_3.r T3_10.l T4_1.r T5_10.l suffix3082 = some suffix3085 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_10.l.v).add T4_1.r.v).add T5_10.l.v) T1_4.l T2_3.r T3_10.l T4_1.r T5_10.l ([0, 2386915167795110978, 2341879343722709630] ++ tail) = some tail from by
      intro tail
      rfl) suffix3085
  | decide +kernel

theorem ok_root_10_1_10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_10.l.v).add T4_1.r.v).add T5_10.r.v) T1_4.l T2_3.r T3_10.l T4_1.r T5_10.r suffix3085 = some suffix3258 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_10.l.v).add T4_1.r.v).add T5_10.r.v) T1_4.l T2_3.r T3_10.l T4_1.r T5_10.r ([0, 274727779537049138, 5250389737371650, 4916473730209154, 5685710408898442, 1729389338647545578, 1031331138715850954, 1387115913382221274, 0, 455, 455, 455, 455, 2044641072674309354, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 1139418599379186462, 455, 9, 455, 9, 455, 9, 455, 4977797281732050, 1360093869084284410, 463879187296277546, 0, 1131, 1131, 1131, 455, 839, 839, 455, 455, 1131, 1131, 1131, 839, 839, 1131, 1131, 839, 839, 1131, 1131, 839, 839, 1131, 455, 1131, 1131, 1131, 1131, 839, 839, 1131, 1131, 40778557521130182, 0, 455, 455, 455, 455, 455, 455, 455, 455, 1131, 1131, 1131, 1131, 455, 167072817978798758, 455, 1131, 455, 455, 455, 455, 455, 455, 455, 1131, 1131, 1131, 1131, 1131, 455, 1131, 455, 2044641475889603858, 0, 839, 839, 455, 455, 839, 839, 455, 455, 839, 839, 1450166887776654046, 1131, 839, 839, 2729223357490357086, 839, 839, 839, 455, 455, 839, 839, 839, 455, 839, 839, 839, 839, 839, 839, 839, 839, 1855490481013523262, 0, 455, 455, 455, 455, 455, 455, 455, 455, 1288037421526004302, 455, 455, 455, 2693326519046562582, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 1432152669815263582, 455, 455, 455, 2846536901667029622, 455, 455, 455, 391821395782267978, 149022891671810918, 2071662670086485258, 2260814275602735750, 1891641890809426814] ++ tail) = some tail from by
      intro tail
      rfl) suffix3258
  | decide +kernel

theorem ok_root_10_1_10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_10.r.v).add T4_1.l.v).add T5_10.l.v) T1_4.l T2_3.r T3_10.r T4_1.l T5_10.l suffix3258 = some suffix3258 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_10.r.v).add T4_1.l.v).add T5_10.l.v) T1_4.l T2_3.r T3_10.r T4_1.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3258
  | decide +kernel

theorem ok_root_10_1_10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_10.r.v).add T4_1.l.v).add T5_10.r.v) T1_4.l T2_3.r T3_10.r T4_1.l T5_10.r suffix3258 = some suffix3261 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_10.r.v).add T4_1.l.v).add T5_10.r.v) T1_4.l T2_3.r T3_10.r T4_1.l T5_10.r ([0, 17, 3652424434383374650] ++ tail) = some tail from by
      intro tail
      rfl) suffix3261
  | decide +kernel

theorem ok_root_10_1_10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_10.r.v).add T4_1.r.v).add T5_10.l.v) T1_4.l T2_3.r T3_10.r T4_1.r T5_10.l suffix3261 = some suffix3262 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_10.r.v).add T4_1.r.v).add T5_10.l.v) T1_4.l T2_3.r T3_10.r T4_1.r T5_10.l ([2864296161250871306] ++ tail) = some tail from by
      intro tail
      rfl) suffix3262
  | decide +kernel

theorem ok_root_10_1_10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_10.r.v).add T4_1.r.v).add T5_10.r.v) T1_4.l T2_3.r T3_10.r T4_1.r T5_10.r suffix3262 = some suffix3334 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_10.r.v).add T4_1.r.v).add T5_10.r.v) T1_4.l T2_3.r T3_10.r T4_1.r T5_10.r ([0, 3089475266999838698, 3143781404855273970, 3089888623376262986, 3036284412160100658, 3535384484111033938, 0, 839, 839, 3887280586420151722, 455, 839, 839, 4608313232087447274, 4608801071283574842, 839, 3706996121535276242, 839, 4608396588796065522, 839, 839, 839, 455, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 3544980995828098474, 0, 455, 455, 455, 455, 4608467189434701530, 455, 9, 455, 3725142461440001194, 455, 9, 455, 4608537360602117850, 455, 455, 455, 455, 455, 4608572871290893970, 455, 1551, 455, 3851313662700143658, 455, 9, 455, 4527204776216098170, 4608651847141267090, 9, 455, 4455414638054365538, 4464211410008291186, 4536901643862038762, 3580675004441896570, 3563170770737481170, 4464377977430333314] ++ tail) = some tail from by
      intro tail
      rfl) suffix3334
  | decide +kernel

theorem ok_root_10_1_10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_10.l.v).add T4_1.l.v).add T5_10.l.v) T1_4.r T2_3.l T3_10.l T4_1.l T5_10.l suffix3334 = some suffix3436 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_10.l.v).add T4_1.l.v).add T5_10.l.v) T1_4.r T2_3.l T3_10.l T4_1.l T5_10.l ([0, 17, 1094383143017256458, 1702368947375051622, 0, 1343, 467, 1343, 1343, 1343, 467, 1343, 1343, 1343, 1343, 1343, 467, 1343, 1343, 1343, 1343, 1343, 467, 1343, 1343, 1343, 1343, 467, 1343, 17, 0, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 2810253730159789202, 0, 1343, 467, 1343, 467, 17, 467, 1343, 467, 1343, 467, 1343, 1343, 17, 467, 1343, 1343, 1343, 467, 1343, 467, 1343, 467, 1343, 467, 1343, 467, 1343, 1343, 467, 1343, 467, 1549246370793460954, 1324066655889224550, 17, 2567059290102260858, 1324075880740926470, 1270481286124188350, 4129871224104490410, 0, 467, 1343, 467, 467, 467, 1343, 467, 1343, 1343, 1343, 1343, 1756412194195927766, 1603290142099427510, 2846282526927463422, 2981390683562574374] ++ tail) = some tail from by
      intro tail
      rfl) suffix3436
  | decide +kernel

theorem ok_root_10_1_10_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.l T3_10.l.l T4_1.l.l T5_10.r.l suffix3437 = some suffix3470 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.l T3_10.l.l T4_1.l.l T5_10.r.l ([0, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467] ++ tail) = some tail from by
      intro tail
      rfl) suffix3470
  | decide +kernel

theorem ok_root_10_1_10_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.l T3_10.l.l T4_1.l.l T5_10.r.r suffix3470 = some suffix3502 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.l T3_10.l.l T4_1.l.l T5_10.r.r ([0, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467] ++ tail) = some tail from by
      intro tail
      rfl) suffix3502
  | decide +kernel

theorem ok_root_10_1_10_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.l T3_10.l.l T4_1.l.r T5_10.r.l suffix3502 = some suffix3535 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.l T3_10.l.l T4_1.l.r T5_10.r.l ([0, 467, 467, 1343, 467, 467, 467, 467, 467, 467, 467, 1343, 1343, 467, 467, 467, 467, 467, 467, 1343, 467, 467, 467, 467, 467, 467, 467, 1343, 627, 467, 467, 467, 467] ++ tail) = some tail from by
      intro tail
      rfl) suffix3535
  | decide +kernel

theorem ok_root_10_1_10_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.l T3_10.l.l T4_1.l.r T5_10.r.r suffix3535 = some suffix3568 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.l T3_10.l.l T4_1.l.r T5_10.r.r ([0, 467, 467, 467, 7093186580437458, 467, 467, 467, 467, 467, 467, 839, 6803044649212162, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 627, 467, 467, 467, 467] ++ tail) = some tail from by
      intro tail
      rfl) suffix3568
  | decide +kernel

theorem ok_root_10_1_10_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.l T3_10.l.r T4_1.l.l T5_10.r.l suffix3568 = some suffix3601 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.l T3_10.l.r T4_1.l.l T5_10.r.l ([0, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467] ++ tail) = some tail from by
      intro tail
      rfl) suffix3601
  | decide +kernel

theorem ok_root_10_1_10_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.l T3_10.l.r T4_1.l.l T5_10.r.r suffix3601 = some suffix3634 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.l T3_10.l.r T4_1.l.l T5_10.r.r ([0, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467] ++ tail) = some tail from by
      intro tail
      rfl) suffix3634
  | decide +kernel

theorem ok_root_10_1_10_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.l T3_10.l.r T4_1.l.r T5_10.r.l suffix3634 = some suffix3667 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.l T3_10.l.r T4_1.l.r T5_10.r.l ([0, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467] ++ tail) = some tail from by
      intro tail
      rfl) suffix3667
  | decide +kernel

theorem ok_root_10_1_10_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.l T3_10.l.r T4_1.l.r T5_10.r.r suffix3667 = some suffix3700 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.l T3_10.l.r T4_1.l.r T5_10.r.r ([0, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467] ++ tail) = some tail from by
      intro tail
      rfl) suffix3700
  | decide +kernel

theorem ok_root_10_1_10_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.r T3_10.l.l T4_1.l.l T5_10.r.l suffix3700 = some suffix3721 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.r T3_10.l.l T4_1.l.l T5_10.r.l ([0, 467, 839, 467, 467, 467, 467, 467, 839, 839, 839, 467, 839, 467, 467, 467, 467, 467, 627, 839, 467] ++ tail) = some tail from by
      intro tail
      rfl) suffix3721
  | decide +kernel

theorem ok_root_10_1_10_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.r T3_10.l.l T4_1.l.l T5_10.r.r suffix3721 = some suffix3748 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.r T3_10.l.l T4_1.l.l T5_10.r.r ([0, 467, 839, 467, 839, 467, 467, 467, 467, 839, 839, 839, 467, 839, 467, 467, 467, 467, 467, 467, 467, 627, 627, 467, 839, 467, 467] ++ tail) = some tail from by
      intro tail
      rfl) suffix3748
  | decide +kernel

theorem ok_root_10_1_10_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.r T3_10.l.l T4_1.l.r T5_10.r.l suffix3748 = some suffix3781 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.r T3_10.l.l T4_1.l.r T5_10.r.l ([0, 839, 627, 1343, 839, 467, 467, 839, 467, 839, 839, 839, 839, 839, 839, 839, 839, 627, 627, 1343, 627, 467, 467, 1343, 467, 839, 627, 1343, 627, 839, 627, 839, 627] ++ tail) = some tail from by
      intro tail
      rfl) suffix3781
  | decide +kernel

theorem ok_root_10_1_10_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.r T3_10.l.l T4_1.l.r T5_10.r.r suffix3781 = some suffix3814 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.r T3_10.l.l T4_1.l.r T5_10.r.r ([0, 627, 627, 627, 627, 467, 467, 467, 467, 627, 627, 627, 627, 627, 627, 627, 627, 467, 627, 627, 627, 467, 467, 467, 467, 627, 627, 627, 627, 467, 467, 627, 627] ++ tail) = some tail from by
      intro tail
      rfl) suffix3814
  | decide +kernel

theorem ok_root_10_1_10_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.r T3_10.l.r T4_1.l.l T5_10.r.l suffix3814 = some suffix3840 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.r T3_10.l.r T4_1.l.l T5_10.r.l ([0, 467, 467, 467, 467, 467, 467, 467, 467, 839, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467] ++ tail) = some tail from by
      intro tail
      rfl) suffix3840
  | decide +kernel

theorem ok_root_10_1_10_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.r T3_10.l.r T4_1.l.l T5_10.r.r suffix3840 = some suffix3872 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.r T3_10.l.r T4_1.l.l T5_10.r.r ([0, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467] ++ tail) = some tail from by
      intro tail
      rfl) suffix3872
  | decide +kernel

theorem ok_root_10_1_10_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.r T3_10.l.r T4_1.l.r T5_10.r.l suffix3872 = some suffix3905 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.r T3_10.l.r T4_1.l.r T5_10.r.l ([0, 467, 467, 467, 467, 467, 467, 467, 467, 839, 467, 839, 839, 839, 467, 839, 467, 467, 467, 467, 467, 467, 467, 467, 467, 839, 467, 839, 467, 467, 467, 839, 467] ++ tail) = some tail from by
      intro tail
      rfl) suffix3905
  | decide +kernel

theorem ok_root_10_1_10_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.r T3_10.l.r T4_1.l.r T5_10.r.r suffix3905 = some suffix3938 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.r T3_10.l.r T4_1.l.r T5_10.r.r ([0, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467] ++ tail) = some tail from by
      intro tail
      rfl) suffix3938
  | decide +kernel

theorem ok_root_10_1_10_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.r.r T2_3.l.l T3_10.l.l T4_1.l.l T5_10.r.l suffix3938 = some suffix3955 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.r.r T2_3.l.l T3_10.l.l T4_1.l.l T5_10.r.l ([0, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467] ++ tail) = some tail from by
      intro tail
      rfl) suffix3955
  | decide +kernel

theorem ok_root_10_1_10_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.r.r T2_3.l.l T3_10.l.l T4_1.l.l T5_10.r.r suffix3955 = some suffix3972 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.r.r T2_3.l.l T3_10.l.l T4_1.l.l T5_10.r.r ([0, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467] ++ tail) = some tail from by
      intro tail
      rfl) suffix3972
  | decide +kernel

theorem ok_root_10_1_10_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.r.r T2_3.l.l T3_10.l.l T4_1.l.r T5_10.r.l suffix3972 = some suffix4000 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.r.r T2_3.l.l T3_10.l.l T4_1.l.r T5_10.r.l ([0, 467, 467, 1343, 1343, 467, 467, 467, 467, 627, 467, 1343, 627, 467, 467, 467, 467, 6636125124417378, 1343, 467, 467, 467, 627, 627, 467, 467, 1343, 467] ++ tail) = some tail from by
      intro tail
      rfl) suffix4000
  | decide +kernel

theorem ok_root_10_1_10_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.r.r T2_3.l.l T3_10.l.l T4_1.l.r T5_10.r.r suffix4000 = some suffix4032 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.r.r T2_3.l.l T3_10.l.l T4_1.l.r T5_10.r.r ([0, 467, 467, 467, 627, 467, 467, 467, 467, 467, 467, 627, 627, 467, 467, 467, 467, 467, 627, 627, 467, 467, 467, 467, 627, 627, 627, 627, 467, 467, 467, 467] ++ tail) = some tail from by
      intro tail
      rfl) suffix4032
  | decide +kernel

theorem ok_root_10_1_10_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.r.r T2_3.l.l T3_10.l.r T4_1.l.l T5_10.r.l suffix4032 = some suffix4061 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.r.r T2_3.l.l T3_10.l.r T4_1.l.l T5_10.r.l ([0, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467] ++ tail) = some tail from by
      intro tail
      rfl) suffix4061
  | decide +kernel

theorem ok_root_10_1_10_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.r.r T2_3.l.l T3_10.l.r T4_1.l.l T5_10.r.r suffix4061 = some suffix4091 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.r.r T2_3.l.l T3_10.l.r T4_1.l.l T5_10.r.r ([0, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467] ++ tail) = some tail from by
      intro tail
      rfl) suffix4091
  | decide +kernel

theorem ok_root_10_1_10_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.r.r T2_3.l.l T3_10.l.r T4_1.l.r T5_10.r.l suffix4091 = some suffix4124 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.r.r T2_3.l.l T3_10.l.r T4_1.l.r T5_10.r.l ([0, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467] ++ tail) = some tail from by
      intro tail
      rfl) suffix4124
  | decide +kernel

theorem ok_root_10_1_10_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.r.r T2_3.l.l T3_10.l.r T4_1.l.r T5_10.r.r suffix4124 = some suffix4157 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.r.r T2_3.l.l T3_10.l.r T4_1.l.r T5_10.r.r ([0, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467] ++ tail) = some tail from by
      intro tail
      rfl) suffix4157
  | decide +kernel

theorem ok_root_10_1_10_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.r.r T2_3.l.r T3_10.l.l T4_1.l.l T5_10.r.l suffix4157 = some suffix4158 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.r.r T2_3.l.r T3_10.l.l T4_1.l.l T5_10.r.l ([968529004531151862] ++ tail) = some tail from by
      intro tail
      rfl) suffix4158
  | decide +kernel

theorem ok_root_10_1_10_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.r.r T2_3.l.r T3_10.l.l T4_1.l.l T5_10.r.r suffix4158 = some suffix4175 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.r.r T2_3.l.r T3_10.l.l T4_1.l.l T5_10.r.r ([0, 467, 627, 467, 467, 467, 467, 627, 627, 467, 467, 627, 627, 467, 467, 627, 627] ++ tail) = some tail from by
      intro tail
      rfl) suffix4175
  | decide +kernel

theorem ok_root_10_1_10_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.r.r T2_3.l.r T3_10.l.l T4_1.l.r T5_10.r.l suffix4175 = some suffix4199 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.r.r T2_3.l.r T3_10.l.l T4_1.l.r T5_10.r.l ([0, 627, 627, 627, 627, 467, 467, 627, 467, 627, 627, 627, 627, 627, 627, 627, 627, 627, 467, 627, 627, 627, 627, 627] ++ tail) = some tail from by
      intro tail
      rfl) suffix4199
  | decide +kernel

theorem ok_root_10_1_10_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.r.r T2_3.l.r T3_10.l.l T4_1.l.r T5_10.r.r suffix4199 = some suffix4232 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.r.r T2_3.l.r T3_10.l.l T4_1.l.r T5_10.r.r ([0, 627, 627, 627, 627, 467, 467, 467, 467, 627, 627, 627, 627, 467, 467, 627, 627, 627, 627, 627, 627, 467, 467, 467, 467, 627, 627, 627, 627, 627, 627, 627, 627] ++ tail) = some tail from by
      intro tail
      rfl) suffix4232
  | decide +kernel

theorem ok_root_10_1_10_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.r.r T2_3.l.r T3_10.l.r T4_1.l.l T5_10.r.l suffix4232 = some suffix4255 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.r.r T2_3.l.r T3_10.l.r T4_1.l.l T5_10.r.l ([0, 467, 467, 467, 467, 467, 467, 467, 467, 467, 839, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467] ++ tail) = some tail from by
      intro tail
      rfl) suffix4255
  | decide +kernel

theorem ok_root_10_1_10_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.r.r T2_3.l.r T3_10.l.r T4_1.l.l T5_10.r.r suffix4255 = some suffix4288 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.r.r T2_3.l.r T3_10.l.r T4_1.l.l T5_10.r.r ([0, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467] ++ tail) = some tail from by
      intro tail
      rfl) suffix4288
  | decide +kernel

theorem ok_root_10_1_10_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.r.r T2_3.l.r T3_10.l.r T4_1.l.r T5_10.r.l suffix4288 = some suffix4321 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.r.r T2_3.l.r T3_10.l.r T4_1.l.r T5_10.r.l ([0, 467, 467, 467, 467, 467, 467, 467, 467, 839, 467, 1343, 467, 467, 467, 1343, 467, 467, 467, 1343, 467, 467, 467, 467, 467, 2134714237320327302, 467, 627, 627, 3197563032488542494, 467, 1343, 467] ++ tail) = some tail from by
      intro tail
      rfl) suffix4321
  | decide +kernel

theorem ok_root_10_1_10_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.r.r T2_3.l.r T3_10.l.r T4_1.l.r T5_10.r.r suffix4321 = some suffix4354 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.r.r T2_3.l.r T3_10.l.r T4_1.l.r T5_10.r.r ([0, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467] ++ tail) = some tail from by
      intro tail
      rfl) suffix4354
  | decide +kernel

theorem ok_root_10_1_10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_10.l.v).add T4_1.l.v).add T5_10.r.v) T1_4.r T2_3.l T3_10.l T4_1.l T5_10.r suffix3436 = some suffix4354 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_3.l T3_10.l T4_1.l T5_10.r suffix3437 = some suffix4354
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3938)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3700)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3568)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3502)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3470)
            · exact ok_root_10_1_10_b17_b0
            · exact ok_root_10_1_10_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3535)
            · exact ok_root_10_1_10_b17_b2
            · exact ok_root_10_1_10_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3634)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3601)
            · exact ok_root_10_1_10_b17_b4
            · exact ok_root_10_1_10_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3667)
            · exact ok_root_10_1_10_b17_b6
            · exact ok_root_10_1_10_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3814)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3748)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3721)
            · exact ok_root_10_1_10_b17_b8
            · exact ok_root_10_1_10_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3781)
            · exact ok_root_10_1_10_b17_b10
            · exact ok_root_10_1_10_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3872)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3840)
            · exact ok_root_10_1_10_b17_b12
            · exact ok_root_10_1_10_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3905)
            · exact ok_root_10_1_10_b17_b14
            · exact ok_root_10_1_10_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4157)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4032)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3972)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3955)
            · exact ok_root_10_1_10_b17_b16
            · exact ok_root_10_1_10_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4000)
            · exact ok_root_10_1_10_b17_b18
            · exact ok_root_10_1_10_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4091)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4061)
            · exact ok_root_10_1_10_b17_b20
            · exact ok_root_10_1_10_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4124)
            · exact ok_root_10_1_10_b17_b22
            · exact ok_root_10_1_10_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4232)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4175)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4158)
            · exact ok_root_10_1_10_b17_b24
            · exact ok_root_10_1_10_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4199)
            · exact ok_root_10_1_10_b17_b26
            · exact ok_root_10_1_10_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4288)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4255)
            · exact ok_root_10_1_10_b17_b28
            · exact ok_root_10_1_10_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4321)
            · exact ok_root_10_1_10_b17_b30
            · exact ok_root_10_1_10_b17_b31

theorem ok_root_10_1_10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_10.l.v).add T4_1.r.v).add T5_10.l.v) T1_4.r T2_3.l T3_10.l T4_1.r T5_10.l suffix4354 = some suffix4425 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_10.l.v).add T4_1.r.v).add T5_10.l.v) T1_4.r T2_3.l T3_10.l T4_1.r T5_10.l ([0, 0, 1343, 647, 1343, 647, 1343, 647, 1343, 1343, 1343, 1343, 1343, 1343, 647, 1343, 1343, 1343, 555068652742955622, 3008412359038255758, 0, 1343, 647, 1343, 647, 1343, 647, 1343, 647, 1343, 1343, 1343, 647, 1343, 1343, 1343, 647, 1343, 647, 647, 1343, 647, 647, 1343, 1343, 1343, 1343, 1343, 0, 647, 647, 647, 647, 647, 1343, 647, 647, 647, 647, 1343, 647, 1004311512123871526, 923792076657086486, 2657131484924019334, 2720463552646340694, 1252968265076085102, 3535712271249915910, 3460166734194888710, 1639916936013049862, 3170805888451829766, 3144566975328247814] ++ tail) = some tail from by
      intro tail
      rfl) suffix4425
  | decide +kernel

theorem ok_root_10_1_10_b19_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.l T3_10.l.l T4_1.r.l T5_10.r.l suffix4426 = some suffix4459 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.l T3_10.l.l T4_1.r.l T5_10.r.l ([0, 647, 647, 647, 647, 647, 647, 647, 647, 1343, 1343, 1343, 647, 647, 647, 647, 647, 1343, 647, 647, 647, 647, 467, 647, 647, 1343, 1343, 1343, 1343, 1343, 647, 647, 647] ++ tail) = some tail from by
      intro tail
      rfl) suffix4459
  | decide +kernel

theorem ok_root_10_1_10_b19_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.l T3_10.l.l T4_1.r.l T5_10.r.r suffix4459 = some suffix4492 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.l T3_10.l.l T4_1.r.l T5_10.r.r ([0, 647, 647, 647, 647, 467, 647, 647, 455, 1343, 6811815022770394, 647, 455, 647, 647, 455, 455, 647, 7128362362624410, 647, 647, 467, 467, 647, 647, 627, 627, 1343, 6864582990993562, 467, 467, 647, 647] ++ tail) = some tail from by
      intro tail
      rfl) suffix4492
  | decide +kernel

theorem ok_root_10_1_10_b19_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.l T3_10.l.l T4_1.r.r T5_10.r.l suffix4492 = some suffix4521 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.l T3_10.l.l T4_1.r.r T5_10.r.l ([0, 647, 647, 647, 647, 647, 647, 647, 1343, 647, 1343, 6363412552029730, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 1343, 1343, 1343, 647, 647, 647, 647] ++ tail) = some tail from by
      intro tail
      rfl) suffix4521
  | decide +kernel

theorem ok_root_10_1_10_b19_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.l T3_10.l.l T4_1.r.r T5_10.r.r suffix4521 = some suffix4554 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.l T3_10.l.l T4_1.r.r T5_10.r.r ([0, 647, 455, 647, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 647, 647, 647, 647, 647, 647, 647, 647, 647, 6873353372932210, 1343, 6882132353185858, 647, 455, 647, 455] ++ tail) = some tail from by
      intro tail
      rfl) suffix4554
  | decide +kernel

theorem ok_root_10_1_10_b19_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.l T3_10.l.r T4_1.r.l T5_10.r.l suffix4554 = some suffix4587 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.l T3_10.l.r T4_1.r.l T5_10.r.l ([0, 647, 467, 647, 647, 467, 467, 647, 647, 647, 467, 647, 647, 647, 467, 647, 647, 467, 467, 647, 647, 467, 467, 647, 647, 647, 467, 647, 647, 467, 467, 647, 647] ++ tail) = some tail from by
      intro tail
      rfl) suffix4587
  | decide +kernel

theorem ok_root_10_1_10_b19_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.l T3_10.l.r T4_1.r.l T5_10.r.r suffix4587 = some suffix4620 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.l T3_10.l.r T4_1.r.l T5_10.r.r ([0, 467, 467, 647, 455, 467, 467, 647, 647, 467, 467, 455, 455, 467, 467, 647, 455, 467, 467, 647, 647, 467, 467, 467, 467, 467, 467, 647, 647, 467, 467, 467, 467] ++ tail) = some tail from by
      intro tail
      rfl) suffix4620
  | decide +kernel

theorem ok_root_10_1_10_b19_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.l T3_10.l.r T4_1.r.r T5_10.r.l suffix4620 = some suffix4653 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.l T3_10.l.r T4_1.r.r T5_10.r.l ([0, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647] ++ tail) = some tail from by
      intro tail
      rfl) suffix4653
  | decide +kernel

theorem ok_root_10_1_10_b19_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.l T3_10.l.r T4_1.r.r T5_10.r.r suffix4653 = some suffix4686 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.l T3_10.l.r T4_1.r.r T5_10.r.r ([0, 455, 455, 455, 455, 647, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 647, 647, 647, 647, 647, 647, 647, 647, 647, 455, 647, 455, 647, 455, 647, 455] ++ tail) = some tail from by
      intro tail
      rfl) suffix4686
  | decide +kernel

theorem ok_root_10_1_10_b19_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.r T3_10.l.l T4_1.r.l T5_10.r.l suffix4686 = some suffix4719 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.r T3_10.l.l T4_1.r.l T5_10.r.l ([0, 1343, 1343, 1343, 1343, 1343, 839, 1343, 1343, 1343, 5409526681400318, 1343, 5523832924206054, 1343, 839, 1343, 1343, 1343, 627, 1343, 1343, 1343, 627, 1343, 1343, 1343, 627, 1343, 1343, 1343, 627, 1343, 1343] ++ tail) = some tail from by
      intro tail
      rfl) suffix4719
  | decide +kernel

theorem ok_root_10_1_10_b19_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.r T3_10.l.l T4_1.r.l T5_10.r.r suffix4719 = some suffix4752 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.r T3_10.l.l T4_1.r.l T5_10.r.r ([0, 6222743657330386, 1131, 1131, 455, 839, 839, 455, 455, 839, 839, 1131, 1131, 839, 627, 1131, 455, 627, 627, 1343, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627] ++ tail) = some tail from by
      intro tail
      rfl) suffix4752
  | decide +kernel

theorem ok_root_10_1_10_b19_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.r T3_10.l.l T4_1.r.r T5_10.r.l suffix4752 = some suffix4781 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.r T3_10.l.l T4_1.r.r T5_10.r.l ([0, 1343, 1343, 5686526360851262, 6073304968017154, 1343, 647, 1343, 1343, 203427190346347062, 5629334500832206, 5730446629270454, 1343, 1343, 1343, 1343, 1343, 1343, 1343, 1343, 1343, 1343, 1343, 1343, 1343, 1343, 1343, 1343, 1343] ++ tail) = some tail from by
      intro tail
      rfl) suffix4781
  | decide +kernel

theorem ok_root_10_1_10_b19_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.r T3_10.l.l T4_1.r.r T5_10.r.r suffix4781 = some suffix4814 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.r T3_10.l.l T4_1.r.r T5_10.r.r ([0, 455, 455, 455, 455, 455, 455, 455, 455, 1131, 455, 455, 455, 455, 455, 455, 455, 1343, 1131, 1343, 6653554437060442, 647, 455, 647, 455, 1131, 1131, 6073347909334210, 1131, 1343, 455, 1343, 455] ++ tail) = some tail from by
      intro tail
      rfl) suffix4814
  | decide +kernel

theorem ok_root_10_1_10_b19_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.r T3_10.l.r T4_1.r.l T5_10.r.l suffix4814 = some suffix4847 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.r T3_10.l.r T4_1.r.l T5_10.r.l ([0, 1343, 839, 1343, 647, 1343, 467, 647, 647, 839, 839, 1343, 1343, 839, 839, 1343, 839, 1343, 467, 1343, 647, 1343, 467, 1343, 647, 1343, 627, 1343, 1343, 1343, 839, 1343, 1343] ++ tail) = some tail from by
      intro tail
      rfl) suffix4847
  | decide +kernel

theorem ok_root_10_1_10_b19_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.r T3_10.l.r T4_1.r.l T5_10.r.r suffix4847 = some suffix4880 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.r T3_10.l.r T4_1.r.l T5_10.r.r ([0, 467, 467, 455, 455, 467, 467, 455, 455, 839, 839, 455, 455, 839, 467, 839, 455, 467, 467, 647, 627, 467, 467, 467, 467, 627, 467, 627, 627, 467, 467, 839, 627] ++ tail) = some tail from by
      intro tail
      rfl) suffix4880
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay04_03
