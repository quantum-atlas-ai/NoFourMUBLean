import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell06_07.Part007

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay06_07
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_4_9_9_b26_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.r T2_7.r.r T3_4.l.r T4_9.r.l T5_9.l.r suffix10333 = some suffix10366 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.r T2_7.r.r T3_4.l.r T4_9.r.l T5_9.l.r ([0, 775, 775, 775, 775, 231, 1167, 231, 231, 620057942338574402, 9, 775, 775, 1603983076018686546, 1964090464308636062, 231, 775, 775, 775, 775, 775, 1167, 1167, 775, 775, 809217673564002530, 2230418242417076590, 775, 775, 1167, 1167, 775, 775] ++ tail) = some tail from by
      intro tail
      rfl) suffix10366
  | decide +kernel

theorem ok_root_4_9_9_b26_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.r T2_7.r.r T3_4.l.r T4_9.r.r T5_9.l.l suffix10366 = some suffix10399 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.r T2_7.r.r T3_4.l.r T4_9.r.r T5_9.l.l ([0, 775, 775, 775, 775, 231, 231, 251, 231, 775, 775, 775, 775, 775, 231, 775, 775, 775, 775, 775, 775, 251, 251, 251, 251, 775, 775, 775, 775, 775, 775, 775, 775] ++ tail) = some tail from by
      intro tail
      rfl) suffix10399
  | decide +kernel

theorem ok_root_4_9_9_b26_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.r T2_7.r.r T3_4.l.r T4_9.r.r T5_9.l.r suffix10399 = some suffix10432 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.r T2_7.r.r T3_4.l.r T4_9.r.r T5_9.l.r ([0, 775, 775, 775, 775, 231, 231, 231, 231, 775, 775, 775, 775, 231, 231, 231, 231, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775] ++ tail) = some tail from by
      intro tail
      rfl) suffix10432
  | decide +kernel

theorem ok_root_4_9_9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_4.l.v).add T4_9.r.v).add T5_9.l.v) T1_6.r T2_7.r T3_4.l T4_9.r T5_9.l suffix9506 = some suffix10432 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_7.r T3_4.l T4_9.r T5_9.l suffix9507 = some suffix10432
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9967)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9768)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9636)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9570)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9540)
            · exact ok_root_4_9_9_b26_b0
            · exact ok_root_4_9_9_b26_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9603)
            · exact ok_root_4_9_9_b26_b2
            · exact ok_root_4_9_9_b26_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9702)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9669)
            · exact ok_root_4_9_9_b26_b4
            · exact ok_root_4_9_9_b26_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9735)
            · exact ok_root_4_9_9_b26_b6
            · exact ok_root_4_9_9_b26_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9846)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9793)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9785)
            · exact ok_root_4_9_9_b26_b8
            · exact ok_root_4_9_9_b26_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9819)
            · exact ok_root_4_9_9_b26_b10
            · exact ok_root_4_9_9_b26_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9901)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9875)
            · exact ok_root_4_9_9_b26_b12
            · exact ok_root_4_9_9_b26_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9934)
            · exact ok_root_4_9_9_b26_b14
            · exact ok_root_4_9_9_b26_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10231)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10099)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10033)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10000)
            · exact ok_root_4_9_9_b26_b16
            · exact ok_root_4_9_9_b26_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10066)
            · exact ok_root_4_9_9_b26_b18
            · exact ok_root_4_9_9_b26_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10165)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10132)
            · exact ok_root_4_9_9_b26_b20
            · exact ok_root_4_9_9_b26_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10198)
            · exact ok_root_4_9_9_b26_b22
            · exact ok_root_4_9_9_b26_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10300)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10271)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10252)
            · exact ok_root_4_9_9_b26_b24
            · exact ok_root_4_9_9_b26_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10272)
            · exact ok_root_4_9_9_b26_b26
            · exact ok_root_4_9_9_b26_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10366)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10333)
            · exact ok_root_4_9_9_b26_b28
            · exact ok_root_4_9_9_b26_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10399)
            · exact ok_root_4_9_9_b26_b30
            · exact ok_root_4_9_9_b26_b31

theorem ok_root_4_9_9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_4.l.v).add T4_9.r.v).add T5_9.r.v) T1_6.r T2_7.r T3_4.l T4_9.r T5_9.r suffix10432 = some suffix10665 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_4.l.v).add T4_9.r.v).add T5_9.r.v) T1_6.r T2_7.r T3_4.l T4_9.r T5_9.r ([0, 3392047372310934498, 4607878654278582554, 0, 231, 231, 231, 231, 3344740767090610678, 775, 231, 231, 2900763668392580642, 775, 231, 231, 0, 231, 775, 231, 231, 231, 775, 231, 231, 775, 775, 231, 231, 775, 775, 775, 775, 231, 775, 231, 775, 4464202328727089534, 0, 775, 0, 775, 775, 775, 775, 775, 775, 0, 231, 775, 17, 231, 17, 0, 775, 775, 231, 231, 775, 231, 775, 775, 775, 775, 231, 775, 231, 775, 775, 775, 231, 231, 775, 17, 3842837720835229006, 0, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 3317956964925702150, 0, 1167, 775, 3416710400022172318, 1167, 775, 3852424867105806034, 1167, 775, 775, 1167, 231, 4085978728796756106, 1167, 775, 3398625632701313934, 1167, 775, 1167, 1167, 775, 775, 1167, 1167, 775, 1167, 3681120956034725818, 0, 775, 775, 775, 775, 231, 775, 775, 775, 775, 775, 775, 775, 231, 775, 231, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 4158396963310917098, 0, 775, 9, 775, 775, 0, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 4337631847553291382, 0, 2689380509252630438, 775, 775, 1167, 775, 17, 775, 775, 1167, 775, 775, 1167, 775, 775, 775, 2427956342549928446, 775, 3125644771576080614, 4003705031871933442, 0, 775, 775, 775, 775, 231, 775, 231, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 4327964853347740058] ++ tail) = some tail from by
      intro tail
      rfl) suffix10665
  | decide +kernel

theorem ok_root_4_9_9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_4.r.v).add T4_9.l.v).add T5_9.l.v) T1_6.r T2_7.r T3_4.r T4_9.l T5_9.l suffix10665 = some suffix10798 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_4.r.v).add T4_9.l.v).add T5_9.l.v) T1_6.r T2_7.r T3_4.r T4_9.l T5_9.l ([0, 369300993385426354, 0, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 1167, 231, 231, 231, 1167, 231, 231, 231, 1919086509627838462, 231, 231, 0, 231, 231, 231, 231, 231, 231, 231, 231, 231, 2341940612693315582, 17, 256712368453709002, 0, 231, 694144530976735230, 2891896577224929278, 0, 251, 1167, 231, 231, 1167, 1167, 251, 231, 1167, 1167, 251, 231, 1167, 1167, 251, 231, 1167, 1167, 251, 251, 1167, 1167, 251, 251, 1167, 1167, 251, 1167, 1167, 1167, 251, 1167, 0, 1167, 231, 1167, 1167, 231, 1167, 1167, 231, 1167, 231, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 2288442079524876286, 2414455242841280510, 3044518810488418302, 0, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 744514487927054334, 1167, 0, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1982136642703142910, 2603149176608952318] ++ tail) = some tail from by
      intro tail
      rfl) suffix10798
  | decide +kernel

theorem ok_root_4_9_9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_4.r.v).add T4_9.l.v).add T5_9.r.v) T1_6.r T2_7.r T3_4.r T4_9.l T5_9.r suffix10798 = some suffix10801 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_4.r.v).add T4_9.l.v).add T5_9.r.v) T1_6.r T2_7.r T3_4.r T4_9.l T5_9.r ([0, 3769517566942338958, 2999403572696936342] ++ tail) = some tail from by
      intro tail
      rfl) suffix10801
  | decide +kernel

theorem ok_root_4_9_9_b30_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.l T2_7.r.l T3_4.r.l T4_9.r.l T5_9.l.l suffix10802 = some suffix10835 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.l T2_7.r.l T3_4.r.l T4_9.r.l T5_9.l.l ([0, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231] ++ tail) = some tail from by
      intro tail
      rfl) suffix10835
  | decide +kernel

theorem ok_root_4_9_9_b30_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.l T2_7.r.l T3_4.r.l T4_9.r.l T5_9.l.r suffix10835 = some suffix10865 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.l T2_7.r.l T3_4.r.l T4_9.r.l T5_9.l.r ([0, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231] ++ tail) = some tail from by
      intro tail
      rfl) suffix10865
  | decide +kernel

theorem ok_root_4_9_9_b30_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.l T2_7.r.l T3_4.r.l T4_9.r.r T5_9.l.l suffix10865 = some suffix10898 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.l T2_7.r.l T3_4.r.l T4_9.r.r T5_9.l.l ([0, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231] ++ tail) = some tail from by
      intro tail
      rfl) suffix10898
  | decide +kernel

theorem ok_root_4_9_9_b30_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.l T2_7.r.l T3_4.r.l T4_9.r.r T5_9.l.r suffix10898 = some suffix10931 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.l T2_7.r.l T3_4.r.l T4_9.r.r T5_9.l.r ([0, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231] ++ tail) = some tail from by
      intro tail
      rfl) suffix10931
  | decide +kernel

theorem ok_root_4_9_9_b30_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.l T2_7.r.l T3_4.r.r T4_9.r.l T5_9.l.l suffix10931 = some suffix10932 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.l T2_7.r.l T3_4.r.r T4_9.r.l T5_9.l.l ([2576066546709614526] ++ tail) = some tail from by
      intro tail
      rfl) suffix10932
  | decide +kernel

theorem ok_root_4_9_9_b30_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.l T2_7.r.l T3_4.r.r T4_9.r.l T5_9.l.r suffix10932 = some suffix10933 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.l T2_7.r.l T3_4.r.r T4_9.r.l T5_9.l.r ([3035433116256218718] ++ tail) = some tail from by
      intro tail
      rfl) suffix10933
  | decide +kernel

theorem ok_root_4_9_9_b30_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.l T2_7.r.l T3_4.r.r T4_9.r.r T5_9.l.l suffix10933 = some suffix10934 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.l T2_7.r.l T3_4.r.r T4_9.r.r T5_9.l.l ([2828268396081336134] ++ tail) = some tail from by
      intro tail
      rfl) suffix10934
  | decide +kernel

theorem ok_root_4_9_9_b30_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.l T2_7.r.l T3_4.r.r T4_9.r.r T5_9.l.r suffix10934 = some suffix10935 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.l T2_7.r.l T3_4.r.r T4_9.r.r T5_9.l.r ([3179548578924736014] ++ tail) = some tail from by
      intro tail
      rfl) suffix10935
  | decide +kernel

theorem ok_root_4_9_9_b30_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.l T2_7.r.r T3_4.r.l T4_9.r.l T5_9.l.l suffix10935 = some suffix10961 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.l T2_7.r.r T3_4.r.l T4_9.r.l T5_9.l.l ([0, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231] ++ tail) = some tail from by
      intro tail
      rfl) suffix10961
  | decide +kernel

theorem ok_root_4_9_9_b30_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.l T2_7.r.r T3_4.r.l T4_9.r.l T5_9.l.r suffix10961 = some suffix10978 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.l T2_7.r.r T3_4.r.l T4_9.r.l T5_9.l.r ([0, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231] ++ tail) = some tail from by
      intro tail
      rfl) suffix10978
  | decide +kernel

theorem ok_root_4_9_9_b30_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.l T2_7.r.r T3_4.r.l T4_9.r.r T5_9.l.l suffix10978 = some suffix11011 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.l T2_7.r.r T3_4.r.l T4_9.r.r T5_9.l.l ([0, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231] ++ tail) = some tail from by
      intro tail
      rfl) suffix11011
  | decide +kernel

theorem ok_root_4_9_9_b30_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.l T2_7.r.r T3_4.r.l T4_9.r.r T5_9.l.r suffix11011 = some suffix11041 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.l T2_7.r.r T3_4.r.l T4_9.r.r T5_9.l.r ([0, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231] ++ tail) = some tail from by
      intro tail
      rfl) suffix11041
  | decide +kernel

theorem ok_root_4_9_9_b30_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.l T2_7.r.r T3_4.r.r T4_9.r.l T5_9.l.l suffix11041 = some suffix11042 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.l T2_7.r.r T3_4.r.r T4_9.r.l T5_9.l.l ([2116708666477236222] ++ tail) = some tail from by
      intro tail
      rfl) suffix11042
  | decide +kernel

theorem ok_root_4_9_9_b30_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.l T2_7.r.r T3_4.r.r T4_9.r.l T5_9.l.r suffix11042 = some suffix11043 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.l T2_7.r.r T3_4.r.r T4_9.r.l T5_9.l.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix11043
  | decide +kernel

theorem ok_root_4_9_9_b30_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.l T2_7.r.r T3_4.r.r T4_9.r.r T5_9.l.l suffix11043 = some suffix11044 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.l T2_7.r.r T3_4.r.r T4_9.r.r T5_9.l.l ([2386916053866098574] ++ tail) = some tail from by
      intro tail
      rfl) suffix11044
  | decide +kernel

theorem ok_root_4_9_9_b30_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.l T2_7.r.r T3_4.r.r T4_9.r.r T5_9.l.r suffix11044 = some suffix11045 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.l T2_7.r.r T3_4.r.r T4_9.r.r T5_9.l.r ([2801246639998774846] ++ tail) = some tail from by
      intro tail
      rfl) suffix11045
  | decide +kernel

theorem ok_root_4_9_9_b30_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.r T2_7.r.l T3_4.r.l T4_9.r.l T5_9.l.l suffix11045 = some suffix11078 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.r T2_7.r.l T3_4.r.l T4_9.r.l T5_9.l.l ([0, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 251, 251, 251, 231, 251, 251, 251, 231, 251, 251, 251, 231, 251, 251, 251, 231] ++ tail) = some tail from by
      intro tail
      rfl) suffix11078
  | decide +kernel

theorem ok_root_4_9_9_b30_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.r T2_7.r.l T3_4.r.l T4_9.r.l T5_9.l.r suffix11078 = some suffix11111 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.r T2_7.r.l T3_4.r.l T4_9.r.l T5_9.l.r ([0, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 1167, 1167, 231, 231, 251, 1167, 231, 231, 1167, 1167, 231, 231, 231, 1167, 231, 231] ++ tail) = some tail from by
      intro tail
      rfl) suffix11111
  | decide +kernel

theorem ok_root_4_9_9_b30_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.r T2_7.r.l T3_4.r.l T4_9.r.r T5_9.l.l suffix11111 = some suffix11144 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.r T2_7.r.l T3_4.r.l T4_9.r.r T5_9.l.l ([0, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 251, 231, 251, 231, 251, 231, 251, 231, 251, 231, 251, 231, 231, 231, 251, 231] ++ tail) = some tail from by
      intro tail
      rfl) suffix11144
  | decide +kernel

theorem ok_root_4_9_9_b30_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.r T2_7.r.l T3_4.r.l T4_9.r.r T5_9.l.r suffix11144 = some suffix11177 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.r T2_7.r.l T3_4.r.l T4_9.r.r T5_9.l.r ([0, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231] ++ tail) = some tail from by
      intro tail
      rfl) suffix11177
  | decide +kernel

theorem ok_root_4_9_9_b30_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.r T2_7.r.l T3_4.r.r T4_9.r.l T5_9.l.l suffix11177 = some suffix11178 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.r T2_7.r.l T3_4.r.r T4_9.r.l T5_9.l.l ([2630514010371510270] ++ tail) = some tail from by
      intro tail
      rfl) suffix11178
  | decide +kernel

theorem ok_root_4_9_9_b30_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.r T2_7.r.l T3_4.r.r T4_9.r.l T5_9.l.r suffix11178 = some suffix11179 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.r T2_7.r.l T3_4.r.r T4_9.r.l T5_9.l.r ([3206569584067325926] ++ tail) = some tail from by
      intro tail
      rfl) suffix11179
  | decide +kernel

theorem ok_root_4_9_9_b30_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.r T2_7.r.l T3_4.r.r T4_9.r.r T5_9.l.l suffix11179 = some suffix11180 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.r T2_7.r.l T3_4.r.r T4_9.r.r T5_9.l.l ([2891608774120935422] ++ tail) = some tail from by
      intro tail
      rfl) suffix11180
  | decide +kernel

theorem ok_root_4_9_9_b30_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.r T2_7.r.l T3_4.r.r T4_9.r.r T5_9.l.r suffix11180 = some suffix11181 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.r T2_7.r.l T3_4.r.r T4_9.r.r T5_9.l.r ([3359692306078175110] ++ tail) = some tail from by
      intro tail
      rfl) suffix11181
  | decide +kernel

theorem ok_root_4_9_9_b30_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.r T2_7.r.r T3_4.r.l T4_9.r.l T5_9.l.l suffix11181 = some suffix11214 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.r T2_7.r.r T3_4.r.l T4_9.r.l T5_9.l.l ([0, 231, 231, 231, 231, 231, 231, 231, 231, 879543329007140710, 1315948023650312190, 251, 231, 1387996761239408638, 231, 231, 231, 251, 251, 251, 231, 251, 251, 251, 231, 843611289028042662, 1167, 251, 1167, 1379103868269371390, 1167, 251, 251] ++ tail) = some tail from by
      intro tail
      rfl) suffix11214
  | decide +kernel

theorem ok_root_4_9_9_b30_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.r T2_7.r.r T3_4.r.l T4_9.r.l T5_9.l.r suffix11214 = some suffix11246 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.r T2_7.r.r T3_4.r.l T4_9.r.l T5_9.l.r ([0, 231, 231, 231, 231, 231, 231, 231, 231, 231, 1167, 231, 231, 231, 231, 231, 1167, 1167, 231, 231, 1167, 1167, 231, 231, 1167, 1167, 1167, 775, 1167, 1167, 231, 231] ++ tail) = some tail from by
      intro tail
      rfl) suffix11246
  | decide +kernel

theorem ok_root_4_9_9_b30_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.r T2_7.r.r T3_4.r.l T4_9.r.r T5_9.l.l suffix11246 = some suffix11279 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.r T2_7.r.r T3_4.r.l T4_9.r.r T5_9.l.l ([0, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 251, 231, 231, 231, 231, 231, 251, 231, 251, 231, 251, 231, 251, 231, 251, 251, 251, 251, 251, 231, 251, 231] ++ tail) = some tail from by
      intro tail
      rfl) suffix11279
  | decide +kernel

theorem ok_root_4_9_9_b30_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.r T2_7.r.r T3_4.r.l T4_9.r.r T5_9.l.r suffix11279 = some suffix11312 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.r T2_7.r.r T3_4.r.l T4_9.r.r T5_9.l.r ([0, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231] ++ tail) = some tail from by
      intro tail
      rfl) suffix11312
  | decide +kernel

theorem ok_root_4_9_9_b30_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.r T2_7.r.r T3_4.r.r T4_9.r.l T5_9.l.l suffix11312 = some suffix11313 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.r T2_7.r.r T3_4.r.r T4_9.r.l T5_9.l.l ([2171200136386621438] ++ tail) = some tail from by
      intro tail
      rfl) suffix11313
  | decide +kernel

theorem ok_root_4_9_9_b30_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.r T2_7.r.r T3_4.r.r T4_9.r.l T5_9.l.r suffix11313 = some suffix11314 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.r T2_7.r.r T3_4.r.r T4_9.r.l T5_9.l.r ([2738195875948933110] ++ tail) = some tail from by
      intro tail
      rfl) suffix11314
  | decide +kernel

theorem ok_root_4_9_9_b30_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.r T2_7.r.r T3_4.r.r T4_9.r.r T5_9.l.l suffix11314 = some suffix11315 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.r T2_7.r.r T3_4.r.r T4_9.r.r T5_9.l.l ([2423287632233123838] ++ tail) = some tail from by
      intro tail
      rfl) suffix11315
  | decide +kernel

theorem ok_root_4_9_9_b30_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.r T2_7.r.r T3_4.r.r T4_9.r.r T5_9.l.r suffix11315 = some suffix11316 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.r T2_7.r.r T3_4.r.r T4_9.r.r T5_9.l.r ([2900325711357136806] ++ tail) = some tail from by
      intro tail
      rfl) suffix11316
  | decide +kernel

theorem ok_root_4_9_9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_4.r.v).add T4_9.r.v).add T5_9.l.v) T1_6.r T2_7.r T3_4.r T4_9.r T5_9.l suffix10801 = some suffix11316 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_7.r T3_4.r T4_9.r T5_9.l suffix10802 = some suffix11316
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11045)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10935)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10931)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10865)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10835)
            · exact ok_root_4_9_9_b30_b0
            · exact ok_root_4_9_9_b30_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10898)
            · exact ok_root_4_9_9_b30_b2
            · exact ok_root_4_9_9_b30_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10933)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10932)
            · exact ok_root_4_9_9_b30_b4
            · exact ok_root_4_9_9_b30_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10934)
            · exact ok_root_4_9_9_b30_b6
            · exact ok_root_4_9_9_b30_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11041)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10978)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10961)
            · exact ok_root_4_9_9_b30_b8
            · exact ok_root_4_9_9_b30_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11011)
            · exact ok_root_4_9_9_b30_b10
            · exact ok_root_4_9_9_b30_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11043)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11042)
            · exact ok_root_4_9_9_b30_b12
            · exact ok_root_4_9_9_b30_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11044)
            · exact ok_root_4_9_9_b30_b14
            · exact ok_root_4_9_9_b30_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11181)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11177)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11111)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11078)
            · exact ok_root_4_9_9_b30_b16
            · exact ok_root_4_9_9_b30_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11144)
            · exact ok_root_4_9_9_b30_b18
            · exact ok_root_4_9_9_b30_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11179)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11178)
            · exact ok_root_4_9_9_b30_b20
            · exact ok_root_4_9_9_b30_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11180)
            · exact ok_root_4_9_9_b30_b22
            · exact ok_root_4_9_9_b30_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11312)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11246)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11214)
            · exact ok_root_4_9_9_b30_b24
            · exact ok_root_4_9_9_b30_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11279)
            · exact ok_root_4_9_9_b30_b26
            · exact ok_root_4_9_9_b30_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11314)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11313)
            · exact ok_root_4_9_9_b30_b28
            · exact ok_root_4_9_9_b30_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11315)
            · exact ok_root_4_9_9_b30_b30
            · exact ok_root_4_9_9_b30_b31

theorem ok_root_4_9_9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_4.r.v).add T4_9.r.v).add T5_9.r.v) T1_6.r T2_7.r T3_4.r T4_9.r T5_9.r suffix11316 = some suffix11453 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_4.r.v).add T4_9.r.v).add T5_9.r.v) T1_6.r T2_7.r T3_4.r T4_9.r T5_9.r ([0, 0, 231, 231, 231, 231, 231, 0, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 17, 17, 0, 231, 231, 231, 231, 231, 231, 231, 17, 0, 1167, 231, 231, 231, 231, 231, 17, 231, 231, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 231, 1167, 4075762564757478806, 0, 231, 4499461216682376146, 231, 775, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 775, 1167, 775, 775, 231, 1167, 231, 4228885371866947190, 231, 775, 231, 775, 231, 1167, 231, 231, 4201863792133651654, 3481288706313907918, 3571361007813709446, 0, 1167, 231, 231, 231, 1167, 775, 1167, 1167, 231, 1167, 1167, 1167, 17, 1167, 17, 0, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 775, 231, 775, 231, 231, 231, 231, 775, 775, 231, 775, 231, 231, 231, 3431749497316109654, 17, 3143519653366853262] ++ tail) = some tail from by
      intro tail
      rfl) suffix11453
  | decide +kernel

theorem ok_root_4_9_9 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_7.v).add T3_4.v).add T4_9.v).add T5_9.v) T1_6 T2_7 T3_4 T4_9 T5_9 suffix6690 = some suffix11453 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_6 T2_7 T3_4 T4_9 T5_9 suffix6691 = some suffix11453
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7758)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7270)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7118)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6808)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6807)
            · exact ok_root_4_9_9_b0
            · exact ok_root_4_9_9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7117)
            · exact ok_root_4_9_9_b2
            · exact ok_root_4_9_9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7139)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7139)
            · exact ok_root_4_9_9_b4
            · exact ok_root_4_9_9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7269)
            · exact ok_root_4_9_9_b6
            · exact ok_root_4_9_9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7617)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7308)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7307)
            · exact ok_root_4_9_9_b8
            · exact ok_root_4_9_9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7610)
            · exact ok_root_4_9_9_b10
            · exact ok_root_4_9_9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7626)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7626)
            · exact ok_root_4_9_9_b12
            · exact ok_root_4_9_9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7755)
            · exact ok_root_4_9_9_b14
            · exact ok_root_4_9_9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9261)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8694)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8085)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8080)
            · exact ok_root_4_9_9_b16
            · exact ok_root_4_9_9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8685)
            · exact ok_root_4_9_9_b18
            · exact ok_root_4_9_9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8853)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8852)
            · exact ok_root_4_9_9_b20
            · exact ok_root_4_9_9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9254)
            · exact ok_root_4_9_9_b22
            · exact ok_root_4_9_9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10665)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9506)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9500)
            · exact ok_root_4_9_9_b24
            · exact ok_root_4_9_9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10432)
            · exact ok_root_4_9_9_b26
            · exact ok_root_4_9_9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10801)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10798)
            · exact ok_root_4_9_9_b28
            · exact ok_root_4_9_9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11316)
            · exact ok_root_4_9_9_b30
            · exact ok_root_4_9_9_b31

theorem ok_root_4_9_10 : run_root_4_9 T5_10 suffix11453 = some suffix11456 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_9 T5_10 ([0, 4291935821208708698, 3463274566621973282] ++ tail) = some tail from by
      intro tail
      rfl) suffix11456
  | decide +kernel

theorem ok_root_4_9_11 : run_root_4_9 T5_11 suffix11456 = some suffix11456 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_9 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11456
  | decide +kernel

theorem ok_root_4_9 : run_root_4 T4_9 suffix802 = some suffix11456 := by
  have h12 : allH [] run_root_4_9 suffix11456 = some suffix11456 := rfl
  have h11 := prepend (f := run_root_4_9) ok_root_4_9_11 h12
  have h10 := prepend (f := run_root_4_9) ok_root_4_9_10 h11
  have h9 := prepend (f := run_root_4_9) ok_root_4_9_9 h10
  have h8 := prepend (f := run_root_4_9) ok_root_4_9_8 h9
  have h7 := prepend (f := run_root_4_9) ok_root_4_9_7 h8
  have h6 := prepend (f := run_root_4_9) ok_root_4_9_6 h7
  have h5 := prepend (f := run_root_4_9) ok_root_4_9_5 h6
  have h4 := prepend (f := run_root_4_9) ok_root_4_9_4 h5
  have h3 := prepend (f := run_root_4_9) ok_root_4_9_3 h4
  have h2 := prepend (f := run_root_4_9) ok_root_4_9_2 h3
  have h1 := prepend (f := run_root_4_9) ok_root_4_9_1 h2
  have h0 := prepend (f := run_root_4_9) ok_root_4_9_0 h1
  exact h0

noncomputable def run_root_4_10 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_7.v).add T3_4.v).add T4_10.v).add v.v) T1_6 T2_7 T3_4 T4_10 v

theorem ok_root_4_10_0 : run_root_4_10 T5_0 suffix11456 = some suffix11456 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_10 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11456
  | decide +kernel

theorem ok_root_4_10_1 : run_root_4_10 T5_1 suffix11456 = some suffix11456 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_10 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11456
  | decide +kernel

theorem ok_root_4_10_2 : run_root_4_10 T5_2 suffix11456 = some suffix11456 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_10 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11456
  | decide +kernel

theorem ok_root_4_10_3 : run_root_4_10 T5_3 suffix11456 = some suffix11456 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_10 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11456
  | decide +kernel

theorem ok_root_4_10_4 : run_root_4_10 T5_4 suffix11456 = some suffix11456 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_10 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11456
  | decide +kernel

theorem ok_root_4_10_5 : run_root_4_10 T5_5 suffix11456 = some suffix11456 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_10 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11456
  | decide +kernel

theorem ok_root_4_10_6 : run_root_4_10 T5_6 suffix11456 = some suffix11456 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_10 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11456
  | decide +kernel

theorem ok_root_4_10_7 : run_root_4_10 T5_7 suffix11456 = some suffix11457 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_10 T5_7 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix11457
  | decide +kernel

theorem ok_root_4_10_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_4.l.v).add T4_10.l.v).add T5_8.l.v) T1_6.l T2_7.l T3_4.l T4_10.l T5_8.l suffix11458 = some suffix11465 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_4.l.v).add T4_10.l.v).add T5_8.l.v) T1_6.l T2_7.l T3_4.l T4_10.l T5_8.l ([0, 1858921119136612358, 1606320515052306782, 13, 1805097920523321350, 1633412481375773486, 1165029324522276066] ++ tail) = some tail from by
      intro tail
      rfl) suffix11465
  | decide +kernel

theorem ok_root_4_10_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_4.l.v).add T4_10.l.v).add T5_8.r.v) T1_6.l T2_7.l T3_4.l T4_10.l T5_8.r suffix11465 = some suffix11592 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_4.l.v).add T4_10.l.v).add T5_8.r.v) T1_6.l T2_7.l T3_4.l T4_10.l T5_8.r ([0, 1, 1, 2254618297794592774, 2731796770935373830, 1903890955918671878, 1, 1615222161668907022, 2299451752378032134, 2092533052686024710, 1, 2246164243988471814, 2543234246934454278, 3043566915833380870, 0, 1, 1, 3987851469158502406, 4483202335576444934, 1055, 1055, 1055, 1055, 1055, 1055, 1055, 1055, 1055, 3254661099519975430, 4609110490763464766, 4609127057001845150, 1055, 1055, 1055, 1055, 1055, 1055, 1055, 1055, 2614985561460408326, 3002056857698574342, 1868051335146340358, 0, 1055, 1055, 1055, 1055, 1055, 1055, 1055, 1055, 1055, 1055, 1055, 1055, 1055, 1055, 1055, 1055, 1055, 1055, 1055, 1055, 1055, 1055, 1055, 1, 0, 1055, 1055, 1055, 1055, 1055, 1055, 1055, 1055, 1055, 1055, 1055, 1055, 1055, 1055, 1055, 1055, 1055, 1055, 1055, 1055, 1055, 1055, 1055, 1055, 0, 1055, 1055, 1055, 1055, 1055, 1055, 1055, 1055, 1055, 1055, 1055, 1055, 1055, 1055, 1055, 1055, 1055, 1055, 1055, 1055, 1055, 1055, 1055, 1055, 1055, 1055, 1055, 1055, 1055, 1055, 1055, 1055, 2119678096257220774, 2668799844199399430] ++ tail) = some tail from by
      intro tail
      rfl) suffix11592
  | decide +kernel

theorem ok_root_4_10_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_4.l.v).add T4_10.r.v).add T5_8.l.v) T1_6.l T2_7.l T3_4.l T4_10.r T5_8.l suffix11592 = some suffix11592 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_4.l.v).add T4_10.r.v).add T5_8.l.v) T1_6.l T2_7.l T3_4.l T4_10.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11592
  | decide +kernel

theorem ok_root_4_10_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_4.l.v).add T4_10.r.v).add T5_8.r.v) T1_6.l T2_7.l T3_4.l T4_10.r T5_8.r suffix11592 = some suffix11593 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_4.l.v).add T4_10.r.v).add T5_8.r.v) T1_6.l T2_7.l T3_4.l T4_10.r T5_8.r ([2785963656991645702] ++ tail) = some tail from by
      intro tail
      rfl) suffix11593
  | decide +kernel

theorem ok_root_4_10_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_4.r.v).add T4_10.l.v).add T5_8.l.v) T1_6.l T2_7.l T3_4.r T4_10.l T5_8.l suffix11593 = some suffix11597 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_4.r.v).add T4_10.l.v).add T5_8.l.v) T1_6.l T2_7.l T3_4.r T4_10.l T5_8.l ([0, 1893407397840553994, 1965464991576271306, 1515210582600993314] ++ tail) = some tail from by
      intro tail
      rfl) suffix11597
  | decide +kernel

theorem ok_root_4_10_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_4.r.v).add T4_10.l.v).add T5_8.r.v) T1_6.l T2_7.l T3_4.r T4_10.l T5_8.r suffix11597 = some suffix11668 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_4.r.v).add T4_10.l.v).add T5_8.r.v) T1_6.l T2_7.l T3_4.r T4_10.l T5_8.r ([0, 2478461932758689482, 3369589546675320034, 1965139536780576706, 2604100927827289730, 13, 2820541990870418642, 2765588106859596762, 2631548955009599746, 3249051620225868482, 9, 3527536316150228458, 9, 3099293472187345898, 0, 13, 1055, 1055, 13, 1055, 1055, 1055, 1055, 1055, 1055, 13, 1055, 13, 1055, 1055, 1055, 1055, 1055, 0, 1055, 1055, 1055, 1055, 1055, 1055, 2567570134325833318, 1055, 1055, 1055, 1055, 1055, 1055, 1055, 1055, 1055, 1055, 1055, 1055, 1055, 1055, 1055, 1055, 1055, 1055, 231, 1055, 1055, 1055, 1055, 1055, 1055, 2370560259998459906, 3009530447071069962, 2351784706722401550, 2837794908061232342, 2955073293635701674] ++ tail) = some tail from by
      intro tail
      rfl) suffix11668
  | decide +kernel

theorem ok_root_4_10_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_4.r.v).add T4_10.r.v).add T5_8.l.v) T1_6.l T2_7.l T3_4.r T4_10.r T5_8.l suffix11668 = some suffix11668 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_4.r.v).add T4_10.r.v).add T5_8.l.v) T1_6.l T2_7.l T3_4.r T4_10.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11668
  | decide +kernel

theorem ok_root_4_10_8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_4.r.v).add T4_10.r.v).add T5_8.r.v) T1_6.l T2_7.l T3_4.r T4_10.r T5_8.r suffix11668 = some suffix11669 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_4.r.v).add T4_10.r.v).add T5_8.r.v) T1_6.l T2_7.l T3_4.r T4_10.r T5_8.r ([3172271362113209286] ++ tail) = some tail from by
      intro tail
      rfl) suffix11669
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay06_07
