import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell04_00.Part001

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay04_00
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_8_8_9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_8.r.v).add T4_8.l.v).add T5_9.l.v) T1_4.r T2_0.r T3_8.r T4_8.l T5_9.l suffix1653 = some suffix1656 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_8.r.v).add T4_8.l.v).add T5_9.l.v) T1_4.r T2_0.r T3_8.r T4_8.l T5_9.l ([0, 2228079456642052870, 1327961702762706274] ++ tail) = some tail from by
      intro tail
      rfl) suffix1656
  | decide +kernel

theorem ok_root_8_8_9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_8.r.v).add T4_8.l.v).add T5_9.r.v) T1_4.r T2_0.r T3_8.r T4_8.l T5_9.r suffix1656 = some suffix1656 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_8.r.v).add T4_8.l.v).add T5_9.r.v) T1_4.r T2_0.r T3_8.r T4_8.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1656
  | decide +kernel

theorem ok_root_8_8_9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_8.r.v).add T4_8.r.v).add T5_9.l.v) T1_4.r T2_0.r T3_8.r T4_8.r T5_9.l suffix1656 = some suffix1656 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_8.r.v).add T4_8.r.v).add T5_9.l.v) T1_4.r T2_0.r T3_8.r T4_8.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1656
  | decide +kernel

theorem ok_root_8_8_9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_8.r.v).add T4_8.r.v).add T5_9.r.v) T1_4.r T2_0.r T3_8.r T4_8.r T5_9.r suffix1656 = some suffix1656 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_8.r.v).add T4_8.r.v).add T5_9.r.v) T1_4.r T2_0.r T3_8.r T4_8.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1656
  | decide +kernel

theorem ok_root_8_8_9 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_0.v).add T3_8.v).add T4_8.v).add T5_9.v) T1_4 T2_0 T3_8 T4_8 T5_9 suffix1333 = some suffix1656 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_4 T2_0 T3_8 T4_8 T5_9 suffix1334 = some suffix1656
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1342)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1342)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1334)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1334)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1334)
            · exact ok_root_8_8_9_b0
            · exact ok_root_8_8_9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1334)
            · exact ok_root_8_8_9_b2
            · exact ok_root_8_8_9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1341)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1340)
            · exact ok_root_8_8_9_b4
            · exact ok_root_8_8_9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1342)
            · exact ok_root_8_8_9_b6
            · exact ok_root_8_8_9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1342)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1342)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1342)
            · exact ok_root_8_8_9_b8
            · exact ok_root_8_8_9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1342)
            · exact ok_root_8_8_9_b10
            · exact ok_root_8_8_9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1342)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1342)
            · exact ok_root_8_8_9_b12
            · exact ok_root_8_8_9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1342)
            · exact ok_root_8_8_9_b14
            · exact ok_root_8_8_9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1653)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1347)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1347)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1346)
            · exact ok_root_8_8_9_b16
            · exact ok_root_8_8_9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1347)
            · exact ok_root_8_8_9_b18
            · exact ok_root_8_8_9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1639)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1629)
            · exact ok_root_8_8_9_b20
            · exact ok_root_8_8_9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1648)
            · exact ok_root_8_8_9_b22
            · exact ok_root_8_8_9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1653)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1653)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1653)
            · exact ok_root_8_8_9_b24
            · exact ok_root_8_8_9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1653)
            · exact ok_root_8_8_9_b26
            · exact ok_root_8_8_9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1656)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1656)
            · exact ok_root_8_8_9_b28
            · exact ok_root_8_8_9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1656)
            · exact ok_root_8_8_9_b30
            · exact ok_root_8_8_9_b31

theorem ok_root_8_8_10 : run_root_8_8 T5_10 suffix1656 = some suffix1657 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_8 T5_10 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1657
  | decide +kernel

theorem ok_root_8_8_11 : run_root_8_8 T5_11 suffix1657 = some suffix1657 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_8 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1657
  | decide +kernel

theorem ok_root_8_8 : run_root_8 T4_8 suffix1211 = some suffix1657 := by
  have h12 : allH [] run_root_8_8 suffix1657 = some suffix1657 := rfl
  have h11 := prepend (f := run_root_8_8) ok_root_8_8_11 h12
  have h10 := prepend (f := run_root_8_8) ok_root_8_8_10 h11
  have h9 := prepend (f := run_root_8_8) ok_root_8_8_9 h10
  have h8 := prepend (f := run_root_8_8) ok_root_8_8_8 h9
  have h7 := prepend (f := run_root_8_8) ok_root_8_8_7 h8
  have h6 := prepend (f := run_root_8_8) ok_root_8_8_6 h7
  have h5 := prepend (f := run_root_8_8) ok_root_8_8_5 h6
  have h4 := prepend (f := run_root_8_8) ok_root_8_8_4 h5
  have h3 := prepend (f := run_root_8_8) ok_root_8_8_3 h4
  have h2 := prepend (f := run_root_8_8) ok_root_8_8_2 h3
  have h1 := prepend (f := run_root_8_8) ok_root_8_8_1 h2
  have h0 := prepend (f := run_root_8_8) ok_root_8_8_0 h1
  exact h0

theorem ok_root_8_9 : run_root_8 T4_9 suffix1657 = some suffix1659 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_9 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1659
  | decide +kernel

theorem ok_root_8_10 : run_root_8 T4_10 suffix1659 = some suffix1659 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1659
  | decide +kernel

theorem ok_root_8_11 : run_root_8 T4_11 suffix1659 = some suffix1659 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1659
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix407 = some suffix1659 := by
  have h12 : allH [] run_root_8 suffix1659 = some suffix1659 := rfl
  have h11 := prepend (f := run_root_8) ok_root_8_11 h12
  have h10 := prepend (f := run_root_8) ok_root_8_10 h11
  have h9 := prepend (f := run_root_8) ok_root_8_9 h10
  have h8 := prepend (f := run_root_8) ok_root_8_8 h9
  have h7 := prepend (f := run_root_8) ok_root_8_7 h8
  have h6 := prepend (f := run_root_8) ok_root_8_6 h7
  have h5 := prepend (f := run_root_8) ok_root_8_5 h6
  have h4 := prepend (f := run_root_8) ok_root_8_4 h5
  have h3 := prepend (f := run_root_8) ok_root_8_3 h4
  have h2 := prepend (f := run_root_8) ok_root_8_2 h3
  have h1 := prepend (f := run_root_8) ok_root_8_1 h2
  have h0 := prepend (f := run_root_8) ok_root_8_0 h1
  exact h0

noncomputable def run_root_9 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_4.v).add T2_0.v).add T3_9.v).add v.v) T1_4 T2_0 T3_9 v L5

theorem ok_root_9_0 : run_root_9 T4_0 suffix1659 = some suffix1661 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_0 ([1370716372640587774, 925370336903704574] ++ tail) = some tail from by
      intro tail
      rfl) suffix1661
  | decide +kernel

theorem ok_root_9_1 : run_root_9 T4_1 suffix1661 = some suffix1662 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_1 ([7083907029379762] ++ tail) = some tail from by
      intro tail
      rfl) suffix1662
  | decide +kernel

theorem ok_root_9_2 : run_root_9 T4_2 suffix1662 = some suffix1663 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_2 ([8153032047311338] ++ tail) = some tail from by
      intro tail
      rfl) suffix1663
  | decide +kernel

theorem ok_root_9_3 : run_root_9 T4_3 suffix1663 = some suffix1663 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1663
  | decide +kernel

theorem ok_root_9_4 : run_root_9 T4_4 suffix1663 = some suffix1663 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1663
  | decide +kernel

theorem ok_root_9_5 : run_root_9 T4_5 suffix1663 = some suffix1663 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1663
  | decide +kernel

theorem ok_root_9_6 : run_root_9 T4_6 suffix1663 = some suffix1666 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_6 ([0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1666
  | decide +kernel

noncomputable def run_root_9_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_0.v).add T3_9.v).add T4_7.v).add v.v) T1_4 T2_0 T3_9 T4_7 v

theorem ok_root_9_7_0 : run_root_9_7 T5_0 suffix1666 = some suffix1666 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_7 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1666
  | decide +kernel

theorem ok_root_9_7_1 : run_root_9_7 T5_1 suffix1666 = some suffix1666 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_7 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1666
  | decide +kernel

theorem ok_root_9_7_2 : run_root_9_7 T5_2 suffix1666 = some suffix1666 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_7 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1666
  | decide +kernel

theorem ok_root_9_7_3 : run_root_9_7 T5_3 suffix1666 = some suffix1666 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_7 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1666
  | decide +kernel

theorem ok_root_9_7_4 : run_root_9_7 T5_4 suffix1666 = some suffix1666 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_7 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1666
  | decide +kernel

theorem ok_root_9_7_5 : run_root_9_7 T5_5 suffix1666 = some suffix1666 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_7 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1666
  | decide +kernel

theorem ok_root_9_7_6 : run_root_9_7 T5_6 suffix1666 = some suffix1666 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_7 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1666
  | decide +kernel

theorem ok_root_9_7_7 : run_root_9_7 T5_7 suffix1666 = some suffix1668 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_7 T5_7 ([0, 4508964113155244038] ++ tail) = some tail from by
      intro tail
      rfl) suffix1668
  | decide +kernel

theorem ok_root_9_7_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_9.l.v).add T4_7.l.v).add T5_8.l.v) T1_4.l T2_0.l T3_9.l T4_7.l T5_8.l suffix1669 = some suffix1670 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_9.l.v).add T4_7.l.v).add T5_8.l.v) T1_4.l T2_0.l T3_9.l T4_7.l T5_8.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1670
  | decide +kernel

theorem ok_root_9_7_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_9.l.v).add T4_7.l.v).add T5_8.r.v) T1_4.l T2_0.l T3_9.l T4_7.l T5_8.r suffix1670 = some suffix1671 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_9.l.v).add T4_7.l.v).add T5_8.r.v) T1_4.l T2_0.l T3_9.l T4_7.l T5_8.r ([3565048816965681158] ++ tail) = some tail from by
      intro tail
      rfl) suffix1671
  | decide +kernel

theorem ok_root_9_7_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_9.l.v).add T4_7.r.v).add T5_8.l.v) T1_4.l T2_0.l T3_9.l T4_7.r T5_8.l suffix1671 = some suffix1672 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_9.l.v).add T4_7.r.v).add T5_8.l.v) T1_4.l T2_0.l T3_9.l T4_7.r T5_8.l ([4050216044905054214] ++ tail) = some tail from by
      intro tail
      rfl) suffix1672
  | decide +kernel

theorem ok_root_9_7_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_9.l.v).add T4_7.r.v).add T5_8.r.v) T1_4.l T2_0.l T3_9.l T4_7.r T5_8.r suffix1672 = some suffix1680 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_9.l.v).add T4_7.r.v).add T5_8.r.v) T1_4.l T2_0.l T3_9.l T4_7.r T5_8.r ([0, 4068678314123436038, 3906979310928093190, 4356390107191271430, 4113731868072566790, 21, 4293919460314112006, 3888798288726269958] ++ tail) = some tail from by
      intro tail
      rfl) suffix1680
  | decide +kernel

theorem ok_root_9_7_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_9.r.v).add T4_7.l.v).add T5_8.l.v) T1_4.l T2_0.l T3_9.r T4_7.l T5_8.l suffix1680 = some suffix1680 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_9.r.v).add T4_7.l.v).add T5_8.l.v) T1_4.l T2_0.l T3_9.r T4_7.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1680
  | decide +kernel

theorem ok_root_9_7_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_9.r.v).add T4_7.l.v).add T5_8.r.v) T1_4.l T2_0.l T3_9.r T4_7.l T5_8.r suffix1680 = some suffix1680 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_9.r.v).add T4_7.l.v).add T5_8.r.v) T1_4.l T2_0.l T3_9.r T4_7.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1680
  | decide +kernel

theorem ok_root_9_7_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_9.r.v).add T4_7.r.v).add T5_8.l.v) T1_4.l T2_0.l T3_9.r T4_7.r T5_8.l suffix1680 = some suffix1680 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_9.r.v).add T4_7.r.v).add T5_8.l.v) T1_4.l T2_0.l T3_9.r T4_7.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1680
  | decide +kernel

theorem ok_root_9_7_8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_9.r.v).add T4_7.r.v).add T5_8.r.v) T1_4.l T2_0.l T3_9.r T4_7.r T5_8.r suffix1680 = some suffix1681 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_9.r.v).add T4_7.r.v).add T5_8.r.v) T1_4.l T2_0.l T3_9.r T4_7.r T5_8.r ([4564433732238884870] ++ tail) = some tail from by
      intro tail
      rfl) suffix1681
  | decide +kernel

theorem ok_root_9_7_8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_9.l.v).add T4_7.l.v).add T5_8.l.v) T1_4.l T2_0.r T3_9.l T4_7.l T5_8.l suffix1681 = some suffix1681 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_9.l.v).add T4_7.l.v).add T5_8.l.v) T1_4.l T2_0.r T3_9.l T4_7.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1681
  | decide +kernel

theorem ok_root_9_7_8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_9.l.v).add T4_7.l.v).add T5_8.r.v) T1_4.l T2_0.r T3_9.l T4_7.l T5_8.r suffix1681 = some suffix1681 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_9.l.v).add T4_7.l.v).add T5_8.r.v) T1_4.l T2_0.r T3_9.l T4_7.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1681
  | decide +kernel

theorem ok_root_9_7_8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_9.l.v).add T4_7.r.v).add T5_8.l.v) T1_4.l T2_0.r T3_9.l T4_7.r T5_8.l suffix1681 = some suffix1681 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_9.l.v).add T4_7.r.v).add T5_8.l.v) T1_4.l T2_0.r T3_9.l T4_7.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1681
  | decide +kernel

theorem ok_root_9_7_8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_9.l.v).add T4_7.r.v).add T5_8.r.v) T1_4.l T2_0.r T3_9.l T4_7.r T5_8.r suffix1681 = some suffix1682 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_9.l.v).add T4_7.r.v).add T5_8.r.v) T1_4.l T2_0.r T3_9.l T4_7.r T5_8.r ([3645920671200681990] ++ tail) = some tail from by
      intro tail
      rfl) suffix1682
  | decide +kernel

theorem ok_root_9_7_8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_9.r.v).add T4_7.l.v).add T5_8.l.v) T1_4.l T2_0.r T3_9.r T4_7.l T5_8.l suffix1682 = some suffix1682 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_9.r.v).add T4_7.l.v).add T5_8.l.v) T1_4.l T2_0.r T3_9.r T4_7.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1682
  | decide +kernel

theorem ok_root_9_7_8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_9.r.v).add T4_7.l.v).add T5_8.r.v) T1_4.l T2_0.r T3_9.r T4_7.l T5_8.r suffix1682 = some suffix1682 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_9.r.v).add T4_7.l.v).add T5_8.r.v) T1_4.l T2_0.r T3_9.r T4_7.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1682
  | decide +kernel

theorem ok_root_9_7_8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_9.r.v).add T4_7.r.v).add T5_8.l.v) T1_4.l T2_0.r T3_9.r T4_7.r T5_8.l suffix1682 = some suffix1682 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_9.r.v).add T4_7.r.v).add T5_8.l.v) T1_4.l T2_0.r T3_9.r T4_7.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1682
  | decide +kernel

theorem ok_root_9_7_8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_9.r.v).add T4_7.r.v).add T5_8.r.v) T1_4.l T2_0.r T3_9.r T4_7.r T5_8.r suffix1682 = some suffix1682 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_9.r.v).add T4_7.r.v).add T5_8.r.v) T1_4.l T2_0.r T3_9.r T4_7.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1682
  | decide +kernel

theorem ok_root_9_7_8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_9.l.v).add T4_7.l.v).add T5_8.l.v) T1_4.r T2_0.l T3_9.l T4_7.l T5_8.l suffix1682 = some suffix1686 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_9.l.v).add T4_7.l.v).add T5_8.l.v) T1_4.r T2_0.l T3_9.l T4_7.l T5_8.l ([0, 1, 4500601769505587206, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1686
  | decide +kernel

theorem ok_root_9_7_8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_9.l.v).add T4_7.l.v).add T5_8.r.v) T1_4.r T2_0.l T3_9.l T4_7.l T5_8.r suffix1686 = some suffix1700 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_9.l.v).add T4_7.l.v).add T5_8.r.v) T1_4.r T2_0.l T3_9.l T4_7.l T5_8.r ([0, 1, 3745350457706102790, 1, 1, 1, 4051173363792723974, 3435050254949925094, 4303655645327835214, 3371885510940345062, 1, 1, 1, 3327152979616383206] ++ tail) = some tail from by
      intro tail
      rfl) suffix1700
  | decide +kernel

theorem ok_root_9_7_8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_9.l.v).add T4_7.r.v).add T5_8.l.v) T1_4.r T2_0.l T3_9.l T4_7.r T5_8.l suffix1700 = some suffix1716 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_9.l.v).add T4_7.r.v).add T5_8.l.v) T1_4.r T2_0.l T3_9.l T4_7.r T5_8.l ([0, 4536279083166040070, 4607813773290627398, 21, 1, 21, 4607550122620674662, 4607998276835107190, 4571160977610654654, 4607462221652247302, 4608252874283614782, 4607664111274689446, 4158434282633224198, 4608025110981935166, 4338709694213562374, 4608191756232737006] ++ tail) = some tail from by
      intro tail
      rfl) suffix1716
  | decide +kernel

theorem ok_root_9_7_8_b19_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.l T2_0.l.l T3_9.l.l T4_7.r.l T5_8.r.l suffix1717 = some suffix1718 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.l T2_0.l.l T3_9.l.l T4_7.r.l T5_8.r.l ([4248690315007344646] ++ tail) = some tail from by
      intro tail
      rfl) suffix1718
  | decide +kernel

theorem ok_root_9_7_8_b19_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.l T2_0.l.l T3_9.l.l T4_7.r.l T5_8.r.r suffix1718 = some suffix1719 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.l T2_0.l.l T3_9.l.l T4_7.r.l T5_8.r.r ([3952094266023124998] ++ tail) = some tail from by
      intro tail
      rfl) suffix1719
  | decide +kernel

theorem ok_root_9_7_8_b19_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.l T2_0.l.l T3_9.l.l T4_7.r.r T5_8.r.l suffix1719 = some suffix1720 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.l T2_0.l.l T3_9.l.l T4_7.r.r T5_8.r.l ([4608288315704533038] ++ tail) = some tail from by
      intro tail
      rfl) suffix1720
  | decide +kernel

theorem ok_root_9_7_8_b19_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.l T2_0.l.l T3_9.l.l T4_7.r.r T5_8.r.r suffix1720 = some suffix1753 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.l T2_0.l.l T3_9.l.l T4_7.r.r T5_8.r.r ([0, 511, 511, 511, 511, 4392787696232677382, 511, 4572562580318920710, 511, 4095726317103489030, 511, 4230544335343206406, 511, 4185806916991729670, 4014986554285719558, 4329623329845149702, 4131816549435269126, 511, 511, 511, 511, 4563827596380725254, 511, 4608477028212318374, 511, 1179, 511, 4320528384123494406, 511, 4266845219009970182, 4042078349070925830, 4455627319497285638, 511] ++ tail) = some tail from by
      intro tail
      rfl) suffix1753
  | decide +kernel

theorem ok_root_9_7_8_b19_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.l T2_0.l.l T3_9.l.r T4_7.r.l T5_8.r.l suffix1753 = some suffix1754 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.l T2_0.l.l T3_9.l.r T4_7.r.l T5_8.r.l ([4437946584711593990] ++ tail) = some tail from by
      intro tail
      rfl) suffix1754
  | decide +kernel

theorem ok_root_9_7_8_b19_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.l T2_0.l.l T3_9.l.r T4_7.r.l T5_8.r.r suffix1754 = some suffix1755 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.l T2_0.l.l T3_9.l.r T4_7.r.l T5_8.r.r ([4168398448764633094] ++ tail) = some tail from by
      intro tail
      rfl) suffix1755
  | decide +kernel

theorem ok_root_9_7_8_b19_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.l T2_0.l.l T3_9.l.r T4_7.r.r T5_8.r.l suffix1755 = some suffix1756 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.l T2_0.l.l T3_9.l.r T4_7.r.r T5_8.r.l ([4608424268955525358] ++ tail) = some tail from by
      intro tail
      rfl) suffix1756
  | decide +kernel

theorem ok_root_9_7_8_b19_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.l T2_0.l.l T3_9.l.r T4_7.r.r T5_8.r.r suffix1756 = some suffix1757 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.l T2_0.l.l T3_9.l.r T4_7.r.r T5_8.r.r ([4519046416288833542] ++ tail) = some tail from by
      intro tail
      rfl) suffix1757
  | decide +kernel

theorem ok_root_9_7_8_b19_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.l T2_0.l.r T3_9.l.l T4_7.r.l T5_8.r.l suffix1757 = some suffix1758 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.l T2_0.l.r T3_9.l.l T4_7.r.l T5_8.r.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1758
  | decide +kernel

theorem ok_root_9_7_8_b19_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.l T2_0.l.r T3_9.l.l T4_7.r.l T5_8.r.r suffix1758 = some suffix1759 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.l T2_0.l.r T3_9.l.l T4_7.r.l T5_8.r.r ([3664066461618249734] ++ tail) = some tail from by
      intro tail
      rfl) suffix1759
  | decide +kernel

theorem ok_root_9_7_8_b19_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.l T2_0.l.r T3_9.l.l T4_7.r.r T5_8.r.l suffix1759 = some suffix1760 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.l T2_0.l.r T3_9.l.l T4_7.r.r T5_8.r.l ([4131509295720947718] ++ tail) = some tail from by
      intro tail
      rfl) suffix1760
  | decide +kernel

theorem ok_root_9_7_8_b19_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.l T2_0.l.r T3_9.l.l T4_7.r.r T5_8.r.r suffix1760 = some suffix1761 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.l T2_0.l.r T3_9.l.l T4_7.r.r T5_8.r.r ([3870845445612642310] ++ tail) = some tail from by
      intro tail
      rfl) suffix1761
  | decide +kernel

theorem ok_root_9_7_8_b19_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.l T2_0.l.r T3_9.l.r T4_7.r.l T5_8.r.l suffix1761 = some suffix1762 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.l T2_0.l.r T3_9.l.r T4_7.r.l T5_8.r.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1762
  | decide +kernel

theorem ok_root_9_7_8_b19_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.l T2_0.l.r T3_9.l.r T4_7.r.l T5_8.r.r suffix1762 = some suffix1763 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.l T2_0.l.r T3_9.l.r T4_7.r.l T5_8.r.r ([3817276385004331014] ++ tail) = some tail from by
      intro tail
      rfl) suffix1763
  | decide +kernel

theorem ok_root_9_7_8_b19_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.l T2_0.l.r T3_9.l.r T4_7.r.r T5_8.r.l suffix1763 = some suffix1764 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.l T2_0.l.r T3_9.l.r T4_7.r.r T5_8.r.l ([4293664901620613126] ++ tail) = some tail from by
      intro tail
      rfl) suffix1764
  | decide +kernel

theorem ok_root_9_7_8_b19_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.l T2_0.l.r T3_9.l.r T4_7.r.r T5_8.r.r suffix1764 = some suffix1765 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.l T2_0.l.r T3_9.l.r T4_7.r.r T5_8.r.r ([4060013793079123974] ++ tail) = some tail from by
      intro tail
      rfl) suffix1765
  | decide +kernel

theorem ok_root_9_7_8_b19_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.r T2_0.l.l T3_9.l.l T4_7.r.l T5_8.r.l suffix1765 = some suffix1798 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.r T2_0.l.l T3_9.l.l T4_7.r.l T5_8.r.l ([0, 223, 223, 223, 223, 1179, 1179, 1179, 1179, 223, 223, 223, 223, 1179, 1179, 1179, 1179, 223, 223, 223, 223, 1179, 1179, 1179, 1179, 223, 223, 223, 223, 1179, 1179, 1179, 223] ++ tail) = some tail from by
      intro tail
      rfl) suffix1798
  | decide +kernel

theorem ok_root_9_7_8_b19_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.r T2_0.l.l T3_9.l.l T4_7.r.l T5_8.r.r suffix1798 = some suffix1831 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.r T2_0.l.l T3_9.l.l T4_7.r.l T5_8.r.r ([0, 1179, 511, 511, 511, 1179, 1179, 1179, 511, 1179, 1179, 1179, 511, 1179, 1179, 1179, 1179, 223, 1179, 223, 223, 1179, 1179, 1179, 1179, 223, 223, 223, 223, 1179, 1179, 1179, 1179] ++ tail) = some tail from by
      intro tail
      rfl) suffix1831
  | decide +kernel

theorem ok_root_9_7_8_b19_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.r T2_0.l.l T3_9.l.l T4_7.r.r T5_8.r.l suffix1831 = some suffix1864 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.r T2_0.l.l T3_9.l.l T4_7.r.r T5_8.r.l ([0, 1179, 1179, 4607576381774144214, 1179, 4607962817618657918, 1179, 4607655314959721262, 4607945311235506830, 1179, 1179, 4607831416680923526, 1179, 1179, 1179, 4607901536627147238, 1179, 223, 223, 1179, 223, 1179, 1179, 4607391612632843378, 1179, 223, 223, 223, 223, 1179, 1179, 1179, 1179] ++ tail) = some tail from by
      intro tail
      rfl) suffix1864
  | decide +kernel

theorem ok_root_9_7_8_b19_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.r T2_0.l.l T3_9.l.l T4_7.r.r T5_8.r.r suffix1864 = some suffix1897 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.r T2_0.l.l T3_9.l.l T4_7.r.r T5_8.r.r ([0, 511, 511, 511, 511, 1179, 511, 1179, 511, 1179, 511, 1179, 511, 1179, 511, 1179, 511, 223, 511, 511, 511, 1179, 511, 1179, 511, 223, 223, 223, 511, 1179, 1179, 667, 511] ++ tail) = some tail from by
      intro tail
      rfl) suffix1897
  | decide +kernel

theorem ok_root_9_7_8_b19_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.r T2_0.l.l T3_9.l.r T4_7.r.l T5_8.r.l suffix1897 = some suffix1898 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.r T2_0.l.l T3_9.l.r T4_7.r.l T5_8.r.l ([4608986442148577558] ++ tail) = some tail from by
      intro tail
      rfl) suffix1898
  | decide +kernel

theorem ok_root_9_7_8_b19_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.r T2_0.l.l T3_9.l.r T4_7.r.l T5_8.r.r suffix1898 = some suffix1899 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.r T2_0.l.l T3_9.l.r T4_7.r.l T5_8.r.r ([3961470034317967782] ++ tail) = some tail from by
      intro tail
      rfl) suffix1899
  | decide +kernel

theorem ok_root_9_7_8_b19_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.r T2_0.l.l T3_9.l.r T4_7.r.r T5_8.r.l suffix1899 = some suffix1930 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.r T2_0.l.l T3_9.l.r T4_7.r.r T5_8.r.l ([0, 21, 4608415181148267062, 21, 4608041819423048438, 4608538056119075502, 21, 21, 21, 1179, 21, 4608279236415938966, 4608775464530444606, 21, 21, 4607848339937248306, 1179, 4607514500509517002, 1179, 4607988794217571498, 4608388522780484650, 21, 4607962466059592914, 1179, 1179, 4607778279999136598, 1179, 4608270131554493206, 1179, 21, 4608235024441451318] ++ tail) = some tail from by
      intro tail
      rfl) suffix1930
  | decide +kernel

theorem ok_root_9_7_8_b19_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.r T2_0.l.l T3_9.l.r T4_7.r.r T5_8.r.r suffix1930 = some suffix1963 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.r T2_0.l.l T3_9.l.r T4_7.r.r T5_8.r.r ([0, 1179, 1179, 1407, 1407, 4609012461261701606, 4267336577222263262, 4608555665468195510, 4609100336334528958, 1179, 1179, 1179, 1179, 4609241099316330590, 4267512498839879806, 4608775507429802294, 4609311425094115358, 1179, 1179, 1179, 1179, 1179, 1179, 4608406097836909642, 1179, 1179, 1179, 1179, 1179, 1179, 1179, 1179, 1179] ++ tail) = some tail from by
      intro tail
      rfl) suffix1963
  | decide +kernel

theorem ok_root_9_7_8_b19_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.r T2_0.l.r T3_9.l.l T4_7.r.l T5_8.r.l suffix1963 = some suffix1988 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.r T2_0.l.r T3_9.l.l T4_7.r.l T5_8.r.l ([0, 1179, 1179, 1179, 1179, 1, 1179, 1179, 1179, 1179, 1179, 223, 223, 223, 223, 1179, 1179, 1179, 1179, 223, 223, 223, 1179, 1179, 1179] ++ tail) = some tail from by
      intro tail
      rfl) suffix1988
  | decide +kernel

theorem ok_root_9_7_8_b19_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.r T2_0.l.r T3_9.l.l T4_7.r.l T5_8.r.r suffix1988 = some suffix1989 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.r T2_0.l.r T3_9.l.l T4_7.r.l T5_8.r.r ([3434769689655304198] ++ tail) = some tail from by
      intro tail
      rfl) suffix1989
  | decide +kernel

theorem ok_root_9_7_8_b19_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.r T2_0.l.r T3_9.l.l T4_7.r.r T5_8.r.l suffix1989 = some suffix2021 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.r T2_0.l.r T3_9.l.l T4_7.r.r T5_8.r.l ([0, 1179, 1179, 4608104060945219630, 1179, 4536454850097569798, 1179, 21, 1179, 1, 1179, 1, 1, 1179, 21, 4212538852967849990, 223, 223, 1179, 223, 1179, 1179, 1179, 1179, 1179, 223, 4401154179447476230, 1179, 1179, 1179, 4545264626348949510, 1179] ++ tail) = some tail from by
      intro tail
      rfl) suffix2021
  | decide +kernel

theorem ok_root_9_7_8_b19_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.r T2_0.l.r T3_9.l.l T4_7.r.r T5_8.r.r suffix2021 = some suffix2054 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.r T2_0.l.r T3_9.l.l T4_7.r.r T5_8.r.r ([0, 1179, 1179, 1179, 1179, 1179, 1179, 1179, 1179, 1179, 1179, 1179, 1179, 1179, 1179, 1179, 1179, 223, 223, 223, 1179, 1179, 1179, 1179, 1179, 223, 1179, 1179, 1179, 1179, 1179, 1179, 1179] ++ tail) = some tail from by
      intro tail
      rfl) suffix2054
  | decide +kernel

theorem ok_root_9_7_8_b19_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.r T2_0.l.r T3_9.l.r T4_7.r.l T5_8.r.l suffix2054 = some suffix2055 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.r T2_0.l.r T3_9.l.r T4_7.r.l T5_8.r.l ([4060136822685507590] ++ tail) = some tail from by
      intro tail
      rfl) suffix2055
  | decide +kernel

theorem ok_root_9_7_8_b19_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.r T2_0.l.r T3_9.l.r T4_7.r.l T5_8.r.r suffix2055 = some suffix2056 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.r T2_0.l.r T3_9.l.r T4_7.r.l T5_8.r.r ([3736606960844972038] ++ tail) = some tail from by
      intro tail
      rfl) suffix2056
  | decide +kernel

theorem ok_root_9_7_8_b19_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.r T2_0.l.r T3_9.l.r T4_7.r.r T5_8.r.l suffix2056 = some suffix2057 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.r T2_0.l.r T3_9.l.r T4_7.r.r T5_8.r.l ([4536718518382862342] ++ tail) = some tail from by
      intro tail
      rfl) suffix2057
  | decide +kernel

theorem ok_root_9_7_8_b19_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.r T2_0.l.r T3_9.l.r T4_7.r.r T5_8.r.r suffix2057 = some suffix2090 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.r T2_0.l.r T3_9.l.r T4_7.r.r T5_8.r.r ([0, 1179, 1179, 1179, 1179, 4321230822639607814, 1179, 4545962606890188806, 4267231650433728518, 1179, 1179, 1179, 1179, 4051164592979230726, 3862364960318046214, 4230948286035009542, 4015162244268269574, 1179, 1179, 1179, 1179, 1179, 1179, 1179, 1179, 1179, 1179, 1179, 1179, 1179, 1179, 1179, 1179] ++ tail) = some tail from by
      intro tail
      rfl) suffix2090
  | decide +kernel

theorem ok_root_9_7_8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_9.l.v).add T4_7.r.v).add T5_8.r.v) T1_4.r T2_0.l T3_9.l T4_7.r T5_8.r suffix1716 = some suffix2090 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_0.l T3_9.l T4_7.r T5_8.r suffix1717 = some suffix2090
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1765)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1757)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1753)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1719)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1718)
            · exact ok_root_9_7_8_b19_b0
            · exact ok_root_9_7_8_b19_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1720)
            · exact ok_root_9_7_8_b19_b2
            · exact ok_root_9_7_8_b19_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1755)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1754)
            · exact ok_root_9_7_8_b19_b4
            · exact ok_root_9_7_8_b19_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1756)
            · exact ok_root_9_7_8_b19_b6
            · exact ok_root_9_7_8_b19_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1761)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1759)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1758)
            · exact ok_root_9_7_8_b19_b8
            · exact ok_root_9_7_8_b19_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1760)
            · exact ok_root_9_7_8_b19_b10
            · exact ok_root_9_7_8_b19_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1763)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1762)
            · exact ok_root_9_7_8_b19_b12
            · exact ok_root_9_7_8_b19_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1764)
            · exact ok_root_9_7_8_b19_b14
            · exact ok_root_9_7_8_b19_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1963)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1897)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1831)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1798)
            · exact ok_root_9_7_8_b19_b16
            · exact ok_root_9_7_8_b19_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1864)
            · exact ok_root_9_7_8_b19_b18
            · exact ok_root_9_7_8_b19_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1899)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1898)
            · exact ok_root_9_7_8_b19_b20
            · exact ok_root_9_7_8_b19_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1930)
            · exact ok_root_9_7_8_b19_b22
            · exact ok_root_9_7_8_b19_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2054)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1989)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1988)
            · exact ok_root_9_7_8_b19_b24
            · exact ok_root_9_7_8_b19_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2021)
            · exact ok_root_9_7_8_b19_b26
            · exact ok_root_9_7_8_b19_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2056)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2055)
            · exact ok_root_9_7_8_b19_b28
            · exact ok_root_9_7_8_b19_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2057)
            · exact ok_root_9_7_8_b19_b30
            · exact ok_root_9_7_8_b19_b31

theorem ok_root_9_7_8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_9.r.v).add T4_7.l.v).add T5_8.l.v) T1_4.r T2_0.l T3_9.r T4_7.l T5_8.l suffix2090 = some suffix2090 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_9.r.v).add T4_7.l.v).add T5_8.l.v) T1_4.r T2_0.l T3_9.r T4_7.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2090
  | decide +kernel

theorem ok_root_9_7_8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_9.r.v).add T4_7.l.v).add T5_8.r.v) T1_4.r T2_0.l T3_9.r T4_7.l T5_8.r suffix2090 = some suffix2091 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_9.r.v).add T4_7.l.v).add T5_8.r.v) T1_4.r T2_0.l T3_9.r T4_7.l T5_8.r ([3727990938872660206] ++ tail) = some tail from by
      intro tail
      rfl) suffix2091
  | decide +kernel

theorem ok_root_9_7_8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_9.r.v).add T4_7.r.v).add T5_8.l.v) T1_4.r T2_0.l T3_9.r T4_7.r T5_8.l suffix2091 = some suffix2092 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_9.r.v).add T4_7.r.v).add T5_8.l.v) T1_4.r T2_0.l T3_9.r T4_7.r T5_8.l ([4608802793163399486] ++ tail) = some tail from by
      intro tail
      rfl) suffix2092
  | decide +kernel

theorem ok_root_9_7_8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_9.r.v).add T4_7.r.v).add T5_8.r.v) T1_4.r T2_0.l T3_9.r T4_7.r T5_8.r suffix2092 = some suffix2104 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_9.r.v).add T4_7.r.v).add T5_8.r.v) T1_4.r T2_0.l T3_9.r T4_7.r T5_8.r ([0, 21, 4609258665665413334, 21, 4276274051198468102, 3754339635763610534, 4608459084521497534, 4600321534959379166, 4312566387796254726, 3700577914918879638, 4608951497892266198, 4483676562060959750] ++ tail) = some tail from by
      intro tail
      rfl) suffix2104
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay04_00
