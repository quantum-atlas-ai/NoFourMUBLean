import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell04_03.Part008

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay04_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_10_1_11_b30_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.r T3_10.r.r T4_1.r.l T5_11.l.r suffix11561 = some suffix11562 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.r T3_10.r.r T4_1.r.l T5_11.l.r ([4429677268843898946] ++ tail) = some tail from by
      intro tail
      rfl) suffix11562
  | decide +kernel

theorem ok_root_10_1_11_b30_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.r T3_10.r.r T4_1.r.r T5_11.l.l suffix11562 = some suffix11563 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.r T3_10.r.r T4_1.r.r T5_11.l.l ([4609557749629138562] ++ tail) = some tail from by
      intro tail
      rfl) suffix11563
  | decide +kernel

theorem ok_root_10_1_11_b30_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.r T3_10.r.r T4_1.r.r T5_11.l.r suffix11563 = some suffix11564 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.r T3_10.r.r T4_1.r.r T5_11.l.r ([4537939581878384626] ++ tail) = some tail from by
      intro tail
      rfl) suffix11564
  | decide +kernel

theorem ok_root_10_1_11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_10.r.v).add T4_1.r.v).add T5_11.l.v) T1_4.r T2_3.r T3_10.r T4_1.r T5_11.l suffix11049 = some suffix11564 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_3.r T3_10.r T4_1.r T5_11.l suffix11050 = some suffix11564
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11293)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11183)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11179)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11113)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11083)
            · exact ok_root_10_1_11_b30_b0
            · exact ok_root_10_1_11_b30_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11146)
            · exact ok_root_10_1_11_b30_b2
            · exact ok_root_10_1_11_b30_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11181)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11180)
            · exact ok_root_10_1_11_b30_b4
            · exact ok_root_10_1_11_b30_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11182)
            · exact ok_root_10_1_11_b30_b6
            · exact ok_root_10_1_11_b30_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11289)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11226)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11209)
            · exact ok_root_10_1_11_b30_b8
            · exact ok_root_10_1_11_b30_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11259)
            · exact ok_root_10_1_11_b30_b10
            · exact ok_root_10_1_11_b30_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11291)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11290)
            · exact ok_root_10_1_11_b30_b12
            · exact ok_root_10_1_11_b30_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11292)
            · exact ok_root_10_1_11_b30_b14
            · exact ok_root_10_1_11_b30_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11429)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11425)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11359)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11326)
            · exact ok_root_10_1_11_b30_b16
            · exact ok_root_10_1_11_b30_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11392)
            · exact ok_root_10_1_11_b30_b18
            · exact ok_root_10_1_11_b30_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11427)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11426)
            · exact ok_root_10_1_11_b30_b20
            · exact ok_root_10_1_11_b30_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11428)
            · exact ok_root_10_1_11_b30_b22
            · exact ok_root_10_1_11_b30_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11560)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11494)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11462)
            · exact ok_root_10_1_11_b30_b24
            · exact ok_root_10_1_11_b30_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11527)
            · exact ok_root_10_1_11_b30_b26
            · exact ok_root_10_1_11_b30_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11562)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11561)
            · exact ok_root_10_1_11_b30_b28
            · exact ok_root_10_1_11_b30_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11563)
            · exact ok_root_10_1_11_b30_b30
            · exact ok_root_10_1_11_b30_b31

theorem ok_root_10_1_11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_10.r.v).add T4_1.r.v).add T5_11.r.v) T1_4.r T2_3.r T3_10.r T4_1.r T5_11.r suffix11564 = some suffix11696 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_10.r.v).add T4_1.r.v).add T5_11.r.v) T1_4.r T2_3.r T3_10.r T4_1.r T5_11.r ([0, 3389979072352750694, 0, 455, 455, 13, 455, 3692797767593803710, 455, 13, 455, 1131, 13, 455, 13, 13, 455, 13, 13, 0, 455, 1131, 455, 1131, 455, 1131, 1131, 13, 0, 3864004921884524486, 3846069713998708694, 13, 4205653972063083814, 1423, 4124483625729858750, 13, 839, 13, 3837062729299500894, 3810041183175474990, 3512689541918752550, 4286868298681253222, 4322941076211342686, 4277799526792322278, 4169924241573715430, 627, 4179019401750167046, 4394462109229505426, 4439533289925516170, 13, 3746471527450987774, 0, 3792026613034983334, 3530818057734316022, 455, 3463264149265014750, 4250742744919973166, 455, 1131, 13, 455, 1131, 4367370142947507058, 13, 455, 13, 3801034035560922886, 3503752719998017358, 3792026887921204958, 3503796717659684702, 4377019456162086238, 4278116185872301614, 4431097836104441182, 4323196162636160574, 627, 4197121761189740070, 1131, 4224240115968679502, 4493620465952512898, 4385692404268088374, 4556714841234242434, 4439779580278307910, 3737613861928357094, 4133182962240789218, 4232376503394556586, 0, 839, 1423, 839, 1423, 1423, 627, 1423, 839, 839, 1423, 1423, 1423, 1423, 839, 13, 0, 1131, 1131, 1131, 1131, 13, 1131, 13, 1131, 1131, 1131, 1423, 1131, 627, 1423, 1131, 1131, 1423, 1423, 1131, 13, 1131, 1131, 1131, 1131, 1423, 1131, 1131, 3880924208705096130, 13, 4213909106690316546] ++ tail) = some tail from by
      intro tail
      rfl) suffix11696
  | decide +kernel

theorem ok_root_10_1_11 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_3.v).add T3_10.v).add T4_1.v).add T5_11.v) T1_4 T2_3 T3_10 T4_1 T5_11 suffix7003 = some suffix11696 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_4 T2_3 T3_10 T4_1 T5_11 suffix7004 = some suffix11696
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7974)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7524)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7394)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7108)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7107)
            · exact ok_root_10_1_11_b0
            · exact ok_root_10_1_11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7393)
            · exact ok_root_10_1_11_b2
            · exact ok_root_10_1_11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7409)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7409)
            · exact ok_root_10_1_11_b4
            · exact ok_root_10_1_11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7523)
            · exact ok_root_10_1_11_b6
            · exact ok_root_10_1_11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7842)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7560)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7559)
            · exact ok_root_10_1_11_b8
            · exact ok_root_10_1_11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7835)
            · exact ok_root_10_1_11_b10
            · exact ok_root_10_1_11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7851)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7851)
            · exact ok_root_10_1_11_b12
            · exact ok_root_10_1_11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7971)
            · exact ok_root_10_1_11_b14
            · exact ok_root_10_1_11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9497)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8939)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8330)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8325)
            · exact ok_root_10_1_11_b16
            · exact ok_root_10_1_11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8930)
            · exact ok_root_10_1_11_b18
            · exact ok_root_10_1_11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9089)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9088)
            · exact ok_root_10_1_11_b20
            · exact ok_root_10_1_11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9490)
            · exact ok_root_10_1_11_b22
            · exact ok_root_10_1_11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10907)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9768)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9755)
            · exact ok_root_10_1_11_b24
            · exact ok_root_10_1_11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10674)
            · exact ok_root_10_1_11_b26
            · exact ok_root_10_1_11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11049)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11046)
            · exact ok_root_10_1_11_b28
            · exact ok_root_10_1_11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11564)
            · exact ok_root_10_1_11_b30
            · exact ok_root_10_1_11_b31

theorem ok_root_10_1 : run_root_10 T4_1 suffix861 = some suffix11696 := by
  have h12 : allH [] run_root_10_1 suffix11696 = some suffix11696 := rfl
  have h11 := prepend (f := run_root_10_1) ok_root_10_1_11 h12
  have h10 := prepend (f := run_root_10_1) ok_root_10_1_10 h11
  have h9 := prepend (f := run_root_10_1) ok_root_10_1_9 h10
  have h8 := prepend (f := run_root_10_1) ok_root_10_1_8 h9
  have h7 := prepend (f := run_root_10_1) ok_root_10_1_7 h8
  have h6 := prepend (f := run_root_10_1) ok_root_10_1_6 h7
  have h5 := prepend (f := run_root_10_1) ok_root_10_1_5 h6
  have h4 := prepend (f := run_root_10_1) ok_root_10_1_4 h5
  have h3 := prepend (f := run_root_10_1) ok_root_10_1_3 h4
  have h2 := prepend (f := run_root_10_1) ok_root_10_1_2 h3
  have h1 := prepend (f := run_root_10_1) ok_root_10_1_1 h2
  have h0 := prepend (f := run_root_10_1) ok_root_10_1_0 h1
  exact h0

noncomputable def run_root_10_2 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_3.v).add T3_10.v).add T4_2.v).add v.v) T1_4 T2_3 T3_10 T4_2 v

theorem ok_root_10_2_0 : run_root_10_2 T5_0 suffix11696 = some suffix11699 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_2 T5_0 ([0, 657521179320646226, 3110892235552254266] ++ tail) = some tail from by
      intro tail
      rfl) suffix11699
  | decide +kernel

theorem ok_root_10_2_1 : run_root_10_2 T5_1 suffix11699 = some suffix11699 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_2 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11699
  | decide +kernel

theorem ok_root_10_2_2 : run_root_10_2 T5_2 suffix11699 = some suffix11699 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_2 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11699
  | decide +kernel

theorem ok_root_10_2_3 : run_root_10_2 T5_3 suffix11699 = some suffix11699 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_2 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11699
  | decide +kernel

theorem ok_root_10_2_4 : run_root_10_2 T5_4 suffix11699 = some suffix11699 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_2 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11699
  | decide +kernel

theorem ok_root_10_2_5 : run_root_10_2 T5_5 suffix11699 = some suffix11699 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_2 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11699
  | decide +kernel

theorem ok_root_10_2_6 : run_root_10_2 T5_6 suffix11699 = some suffix11699 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_2 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11699
  | decide +kernel

theorem ok_root_10_2_7 : run_root_10_2 T5_7 suffix11699 = some suffix11699 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_2 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11699
  | decide +kernel

theorem ok_root_10_2_8 : run_root_10_2 T5_8 suffix11699 = some suffix11699 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_2 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11699
  | decide +kernel

theorem ok_root_10_2_9 : run_root_10_2 T5_9 suffix11699 = some suffix11700 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_2 T5_9 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix11700
  | decide +kernel

theorem ok_root_10_2_10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_10.l.v).add T4_2.l.v).add T5_10.l.v) T1_4.l T2_3.l T3_10.l T4_2.l T5_10.l suffix11701 = some suffix11708 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_10.l.v).add T4_2.l.v).add T5_10.l.v) T1_4.l T2_3.l T3_10.l T4_2.l T5_10.l ([0, 5905939369645666, 590604079607186978, 9, 5897529966335050, 1496170755415171990, 1910114600983126566] ++ tail) = some tail from by
      intro tail
      rfl) suffix11708
  | decide +kernel

theorem ok_root_10_2_10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_10.l.v).add T4_2.l.v).add T5_10.r.v) T1_4.l T2_3.l T3_10.l T4_2.l T5_10.r suffix11708 = some suffix11887 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_10.l.v).add T4_2.l.v).add T5_10.r.v) T1_4.l T2_3.l T3_10.l T4_2.l T5_10.r ([0, 21, 21, 6955970039888642, 0, 455, 455, 455, 455, 455, 455, 5993685367125730, 21, 0, 455, 9, 455, 9, 455, 455, 455, 7007874645007118, 5835133473768994, 21, 0, 21, 455, 455, 21, 455, 647, 21, 5853523262239754, 455, 0, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 0, 647, 455, 647, 647, 5128069836321454, 455, 21, 808218823974516914, 455, 210057912616606046, 647, 647, 647, 647, 647, 455, 7902477488182878, 647, 455, 647, 0, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 6776675859555898, 8671190084815122, 6002773593511210, 0, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 21, 0, 364800365649735846, 455, 455, 1551, 455, 650997053568972802, 9, 455, 9, 9, 455, 9, 752285760940994566, 455, 5541408609563270, 2801826687252136510, 455, 750283310039168678, 1306201757528223750, 455, 293129799503523862, 9, 455, 9, 0, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 402240248662565558, 8187255454623446] ++ tail) = some tail from by
      intro tail
      rfl) suffix11887
  | decide +kernel

theorem ok_root_10_2_10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_10.l.v).add T4_2.r.v).add T5_10.l.v) T1_4.l T2_3.l T3_10.l T4_2.r T5_10.l suffix11887 = some suffix11887 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_10.l.v).add T4_2.r.v).add T5_10.l.v) T1_4.l T2_3.l T3_10.l T4_2.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11887
  | decide +kernel

theorem ok_root_10_2_10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_10.l.v).add T4_2.r.v).add T5_10.r.v) T1_4.l T2_3.l T3_10.l T4_2.r T5_10.r suffix11887 = some suffix11888 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_10.l.v).add T4_2.r.v).add T5_10.r.v) T1_4.l T2_3.l T3_10.l T4_2.r T5_10.r ([8438197110580654] ++ tail) = some tail from by
      intro tail
      rfl) suffix11888
  | decide +kernel

theorem ok_root_10_2_10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_10.r.v).add T4_2.l.v).add T5_10.l.v) T1_4.l T2_3.l T3_10.r T4_2.l T5_10.l suffix11888 = some suffix11892 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_10.r.v).add T4_2.l.v).add T5_10.l.v) T1_4.l T2_3.l T3_10.r T4_2.l T5_10.l ([0, 3126749089271068674, 3735078189555259026, 3590474887154414834] ++ tail) = some tail from by
      intro tail
      rfl) suffix11892
  | decide +kernel

theorem ok_root_10_2_10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_10.r.v).add T4_2.l.v).add T5_10.r.v) T1_4.l T2_3.l T3_10.r T4_2.l T5_10.r suffix11892 = some suffix11989 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_10.r.v).add T4_2.l.v).add T5_10.r.v) T1_4.l T2_3.l T3_10.r T4_2.l T5_10.r ([0, 2893185709697440498, 2263877149217791814, 1334690318776371758, 740645527981374854, 9, 2019900450468092554, 4096138218343406282, 0, 647, 4302205600085218858, 647, 5, 647, 647, 647, 647, 647, 647, 0, 455, 455, 455, 455, 647, 455, 647, 455, 647, 455, 455, 455, 455, 647, 455, 647, 5, 476649194942110622, 5, 3952613089160993418, 0, 9, 1551, 9, 9, 1551, 9, 9, 4139878427824837770, 647, 1191389422139422718, 9, 4609109587197663130, 9, 9, 1551, 9, 9, 9, 0, 455, 455, 455, 455, 455, 455, 4609540200350152994, 455, 455, 455, 455, 455, 455, 455, 9, 455, 455, 455, 455, 455, 455, 455, 5, 455, 455, 455, 455, 455, 455, 455, 455, 455, 3343616565165020650, 741736892055656790, 4312030367352625250, 4285536045174364618, 4060479483935725906] ++ tail) = some tail from by
      intro tail
      rfl) suffix11989
  | decide +kernel

theorem ok_root_10_2_10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_10.r.v).add T4_2.r.v).add T5_10.l.v) T1_4.l T2_3.l T3_10.r T4_2.r T5_10.l suffix11989 = some suffix11989 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_10.r.v).add T4_2.r.v).add T5_10.l.v) T1_4.l T2_3.l T3_10.r T4_2.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11989
  | decide +kernel

theorem ok_root_10_2_10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_10.r.v).add T4_2.r.v).add T5_10.r.v) T1_4.l T2_3.l T3_10.r T4_2.r T5_10.r suffix11989 = some suffix11990 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_10.r.v).add T4_2.r.v).add T5_10.r.v) T1_4.l T2_3.l T3_10.r T4_2.r T5_10.r ([1525297071819594090] ++ tail) = some tail from by
      intro tail
      rfl) suffix11990
  | decide +kernel

theorem ok_root_10_2_10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_10.l.v).add T4_2.l.v).add T5_10.l.v) T1_4.l T2_3.r T3_10.l T4_2.l T5_10.l suffix11990 = some suffix11991 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_10.l.v).add T4_2.l.v).add T5_10.l.v) T1_4.l T2_3.r T3_10.l T4_2.l T5_10.l ([833754710948946494] ++ tail) = some tail from by
      intro tail
      rfl) suffix11991
  | decide +kernel

theorem ok_root_10_2_10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_10.l.v).add T4_2.l.v).add T5_10.r.v) T1_4.l T2_3.r T3_10.l T4_2.l T5_10.r suffix11991 = some suffix12072 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_10.l.v).add T4_2.l.v).add T5_10.r.v) T1_4.l T2_3.r T3_10.l T4_2.l T5_10.r ([0, 5470498649085242, 6028680718817074, 9, 0, 455, 455, 455, 455, 455, 455, 455, 455, 5913804289447570, 9, 5347774518014566, 0, 455, 455, 455, 455, 455, 455, 68151955809104526, 455, 455, 5879808344700066, 455, 455, 455, 455, 455, 455, 1131, 203233607987229086, 455, 455, 6319123662706010, 1666902315386978878, 0, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 9, 455, 455, 455, 455, 455, 1343127081951265134, 0, 455, 455, 455, 455, 455, 455, 5373870756221638, 1712060907207459494, 1406269260185854422] ++ tail) = some tail from by
      intro tail
      rfl) suffix12072
  | decide +kernel

theorem ok_root_10_2_10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_10.l.v).add T4_2.r.v).add T5_10.l.v) T1_4.l T2_3.r T3_10.l T4_2.r T5_10.l suffix12072 = some suffix12072 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_10.l.v).add T4_2.r.v).add T5_10.l.v) T1_4.l T2_3.r T3_10.l T4_2.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12072
  | decide +kernel

theorem ok_root_10_2_10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_10.l.v).add T4_2.r.v).add T5_10.r.v) T1_4.l T2_3.r T3_10.l T4_2.r T5_10.r suffix12072 = some suffix12073 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_10.l.v).add T4_2.r.v).add T5_10.r.v) T1_4.l T2_3.r T3_10.l T4_2.r T5_10.r ([601826713187177426] ++ tail) = some tail from by
      intro tail
      rfl) suffix12073
  | decide +kernel

theorem ok_root_10_2_10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_10.r.v).add T4_2.l.v).add T5_10.l.v) T1_4.l T2_3.r T3_10.r T4_2.l T5_10.l suffix12073 = some suffix12074 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_10.r.v).add T4_2.l.v).add T5_10.l.v) T1_4.l T2_3.r T3_10.r T4_2.l T5_10.l ([2910343519930443314] ++ tail) = some tail from by
      intro tail
      rfl) suffix12074
  | decide +kernel

theorem ok_root_10_2_10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_10.r.v).add T4_2.l.v).add T5_10.r.v) T1_4.l T2_3.r T3_10.r T4_2.l T5_10.r suffix12074 = some suffix12116 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_10.r.v).add T4_2.l.v).add T5_10.r.v) T1_4.l T2_3.r T3_10.r T4_2.l T5_10.r ([0, 9, 1294179341132499506, 9, 4104661632834705778, 9, 3491434822504785162, 0, 455, 455, 455, 455, 9, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 9, 455, 455, 455, 455, 455, 455, 0, 455, 9, 455, 455, 455, 9, 4609311098875844738, 4483465584960346130, 3500564621601342770, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix12116
  | decide +kernel

theorem ok_root_10_2_10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_10.r.v).add T4_2.r.v).add T5_10.l.v) T1_4.l T2_3.r T3_10.r T4_2.r T5_10.l suffix12116 = some suffix12116 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_10.r.v).add T4_2.r.v).add T5_10.l.v) T1_4.l T2_3.r T3_10.r T4_2.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12116
  | decide +kernel

theorem ok_root_10_2_10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_10.r.v).add T4_2.r.v).add T5_10.r.v) T1_4.l T2_3.r T3_10.r T4_2.r T5_10.r suffix12116 = some suffix12117 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_10.r.v).add T4_2.r.v).add T5_10.r.v) T1_4.l T2_3.r T3_10.r T4_2.r T5_10.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix12117
  | decide +kernel

theorem ok_root_10_2_10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_10.l.v).add T4_2.l.v).add T5_10.l.v) T1_4.r T2_3.l T3_10.l T4_2.l T5_10.l suffix12117 = some suffix12120 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_10.l.v).add T4_2.l.v).add T5_10.l.v) T1_4.r T2_3.l T3_10.l T4_2.l T5_10.l ([0, 2523409430902419590, 2613089593466888198] ++ tail) = some tail from by
      intro tail
      rfl) suffix12120
  | decide +kernel

theorem ok_root_10_2_10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_10.l.v).add T4_2.l.v).add T5_10.r.v) T1_4.r T2_3.l T3_10.l T4_2.l T5_10.r suffix12120 = some suffix12325 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_10.l.v).add T4_2.l.v).add T5_10.r.v) T1_4.r T2_3.l T3_10.l T4_2.l T5_10.r ([0, 6662660471952682, 0, 647, 455, 21, 455, 455, 455, 6890902751893522, 647, 455, 0, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 0, 455, 455, 647, 455, 455, 455, 455, 455, 455, 455, 455, 455, 647, 647, 647, 647, 647, 455, 647, 455, 647, 455, 647, 455, 8522613011007498, 6047269614219774, 0, 455, 455, 455, 455, 455, 455, 6152401077294394, 455, 455, 455, 455, 455, 455, 6424993809896922, 6671120912004914, 1343, 455, 6416292348744970, 455, 6134886242669714, 1131, 5906394242675526, 455, 6011913032708902, 455, 6820646565827962, 0, 1343, 647, 203673532913791262, 1343, 647, 854112864519365894, 1603694264862281734, 932693448228098054, 815810981244956678, 2990933925496455462, 2873954624264544622, 2720946723582214398, 1343, 647, 564031863333007366, 1343, 647, 647, 1343, 1243890225490661382, 1343, 1343, 1343, 0, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 647, 455, 455, 455, 647, 455, 455, 455, 329853487317422126, 455, 455, 455, 455, 455, 1677251481265979398, 0, 175164219619050834, 455, 5756921411473862, 455, 455, 455, 455, 455, 796318096662258334, 455, 7533446912984658, 3083658965406453870, 0, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 898111693458051078, 6979620225495734, 0, 1343, 647, 1343, 1343, 1343, 1343, 0, 647, 647, 1343, 647, 647, 455, 647, 647, 1343, 455, 1343, 1343, 647, 455, 1343, 455, 1343, 647, 647, 647, 647, 1343, 1343, 1343, 1343, 647, 1343, 1343, 909726655537451414] ++ tail) = some tail from by
      intro tail
      rfl) suffix12325
  | decide +kernel

theorem ok_root_10_2_10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_10.l.v).add T4_2.r.v).add T5_10.l.v) T1_4.r T2_3.l T3_10.l T4_2.r T5_10.l suffix12325 = some suffix12325 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_10.l.v).add T4_2.r.v).add T5_10.l.v) T1_4.r T2_3.l T3_10.l T4_2.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12325
  | decide +kernel

theorem ok_root_10_2_10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_10.l.v).add T4_2.r.v).add T5_10.r.v) T1_4.r T2_3.l T3_10.l T4_2.r T5_10.r suffix12325 = some suffix12326 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_10.l.v).add T4_2.r.v).add T5_10.r.v) T1_4.r T2_3.l T3_10.l T4_2.r T5_10.r ([8302918643032606] ++ tail) = some tail from by
      intro tail
      rfl) suffix12326
  | decide +kernel

theorem ok_root_10_2_10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_10.r.v).add T4_2.l.v).add T5_10.l.v) T1_4.r T2_3.l T3_10.r T4_2.l T5_10.l suffix12326 = some suffix12329 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_10.r.v).add T4_2.l.v).add T5_10.l.v) T1_4.r T2_3.l T3_10.r T4_2.l T5_10.l ([0, 5, 4113160870795064102] ++ tail) = some tail from by
      intro tail
      rfl) suffix12329
  | decide +kernel

theorem ok_root_10_2_10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_10.r.v).add T4_2.l.v).add T5_10.r.v) T1_4.r T2_3.l T3_10.r T4_2.l T5_10.r suffix12329 = some suffix12470 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_10.r.v).add T4_2.l.v).add T5_10.r.v) T1_4.r T2_3.l T3_10.r T4_2.l T5_10.r ([0, 0, 647, 647, 647, 647, 647, 647, 647, 0, 647, 455, 647, 455, 455, 647, 455, 647, 455, 647, 455, 647, 647, 647, 455, 647, 455, 647, 647, 647, 5, 5, 5, 0, 4302074045237253126, 647, 647, 5, 647, 5, 9, 4257073078716994550, 4194110730763326390, 4608845910792123938, 9, 1343, 647, 647, 647, 647, 1343, 1343, 1343, 1343, 5, 0, 455, 455, 455, 455, 647, 455, 647, 455, 455, 455, 455, 455, 455, 455, 4609303083963635522, 455, 647, 455, 647, 455, 647, 455, 647, 455, 455, 455, 647, 455, 647, 455, 647, 455, 3933948936267502674, 1089020392598673094, 4321266604017981298, 4285694804039309506, 5, 5, 0, 647, 647, 647, 647, 647, 647, 647, 647, 5, 2497328791253160890, 0, 647, 647, 647, 647, 647, 647, 647, 647, 647, 455, 647, 455, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 1343, 647, 647, 647, 647, 647, 1715131258213766334, 5, 4285818288417544170, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix12470
  | decide +kernel

theorem ok_root_10_2_10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_10.r.v).add T4_2.r.v).add T5_10.l.v) T1_4.r T2_3.l T3_10.r T4_2.r T5_10.l suffix12470 = some suffix12470 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_10.r.v).add T4_2.r.v).add T5_10.l.v) T1_4.r T2_3.l T3_10.r T4_2.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12470
  | decide +kernel

theorem ok_root_10_2_10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_10.r.v).add T4_2.r.v).add T5_10.r.v) T1_4.r T2_3.l T3_10.r T4_2.r T5_10.r suffix12470 = some suffix12471 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_10.r.v).add T4_2.r.v).add T5_10.r.v) T1_4.r T2_3.l T3_10.r T4_2.r T5_10.r ([1246857756086900114] ++ tail) = some tail from by
      intro tail
      rfl) suffix12471
  | decide +kernel

theorem ok_root_10_2_10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_10.l.v).add T4_2.l.v).add T5_10.l.v) T1_4.r T2_3.r T3_10.l T4_2.l T5_10.l suffix12471 = some suffix12471 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_10.l.v).add T4_2.l.v).add T5_10.l.v) T1_4.r T2_3.r T3_10.l T4_2.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12471
  | decide +kernel

theorem ok_root_10_2_10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_10.l.v).add T4_2.l.v).add T5_10.r.v) T1_4.r T2_3.r T3_10.l T4_2.l T5_10.r suffix12471 = some suffix12560 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_10.l.v).add T4_2.l.v).add T5_10.r.v) T1_4.r T2_3.r T3_10.l T4_2.l T5_10.r ([0, 672161994353684486, 6082136075014838, 6407488496153190, 2396934107144962054, 0, 455, 455, 455, 455, 455, 455, 455, 455, 1450536590122545158, 455, 1360658128717582342, 455, 455, 455, 9, 455, 1343, 455, 1158304197451796486, 455, 455, 455, 2928244127577497662, 455, 1739013119305486342, 455, 1676138646315593734, 455, 3072130471206043782, 455, 3000187295096873006, 455, 2208288715164508166, 0, 455, 2423814744241946766, 455, 455, 455, 455, 2730217822740430854, 455, 1104410423835594758, 455, 636124177979084806, 2433015199778291718, 2244361046047760390, 735981969408897030, 2892932443380088838, 0, 1343, 1343, 1343, 1084623384883712006, 1343, 455, 1343, 455, 1343, 1131, 1, 1586348154313355270, 1343, 1343, 3117448019631538182, 3180665394186706950, 1343, 1343, 1343, 1343, 1343, 1343, 1343, 1343, 1343, 1, 1343, 1343, 1343, 1350164162081103878, 1, 2911008070968737798, 2803238364954812422] ++ tail) = some tail from by
      intro tail
      rfl) suffix12560
  | decide +kernel

theorem ok_root_10_2_10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_10.l.v).add T4_2.r.v).add T5_10.l.v) T1_4.r T2_3.r T3_10.l T4_2.r T5_10.l suffix12560 = some suffix12560 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_10.l.v).add T4_2.r.v).add T5_10.l.v) T1_4.r T2_3.r T3_10.l T4_2.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12560
  | decide +kernel

theorem ok_root_10_2_10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_10.l.v).add T4_2.r.v).add T5_10.r.v) T1_4.r T2_3.r T3_10.l T4_2.r T5_10.r suffix12560 = some suffix12561 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_10.l.v).add T4_2.r.v).add T5_10.r.v) T1_4.r T2_3.r T3_10.l T4_2.r T5_10.r ([850150018367438854] ++ tail) = some tail from by
      intro tail
      rfl) suffix12561
  | decide +kernel

theorem ok_root_10_2_10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_10.r.v).add T4_2.l.v).add T5_10.l.v) T1_4.r T2_3.r T3_10.r T4_2.l T5_10.l suffix12561 = some suffix12562 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_10.r.v).add T4_2.l.v).add T5_10.l.v) T1_4.r T2_3.r T3_10.r T4_2.l T5_10.l ([4131632898069860574] ++ tail) = some tail from by
      intro tail
      rfl) suffix12562
  | decide +kernel

theorem ok_root_10_2_10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_10.r.v).add T4_2.l.v).add T5_10.r.v) T1_4.r T2_3.r T3_10.r T4_2.l T5_10.r suffix12562 = some suffix12660 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_10.r.v).add T4_2.l.v).add T5_10.r.v) T1_4.r T2_3.r T3_10.r T4_2.l T5_10.r ([0, 4014125229961786118, 0, 455, 455, 455, 455, 4608889719458666018, 455, 9, 455, 9, 455, 9, 455, 9, 455, 455, 1343, 455, 4356363342391915286, 455, 1343, 455, 4609039416164816314, 455, 4094851253414462126, 455, 4067922066166522478, 455, 4608643643820717218, 455, 9, 455, 3897409991908987502, 0, 9, 455, 9, 455, 455, 455, 4266361838847759038, 455, 9, 455, 9, 455, 455, 4609048229655533018, 4609557887327532890, 4474661193667057418, 4005223042657813294, 3906504602338534038, 4609126887712142810, 9, 4554865254660083894, 0, 1343, 455, 1343, 455, 1343, 647, 1343, 1343, 1343, 1343, 1343, 1343, 1343, 1343, 1343, 1343, 1343, 1343, 1343, 1343, 1343, 1343, 1343, 1343, 1343, 1343, 1343, 1343, 1343, 1343, 1343, 1343, 1980311280179003918, 4609294850712556770, 4609751813414024786, 4465795126760838698, 4527939889933529270, 4465250238043230254, 4609355989589161146, 4609602366092899442] ++ tail) = some tail from by
      intro tail
      rfl) suffix12660
  | decide +kernel

theorem ok_root_10_2_10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_10.r.v).add T4_2.r.v).add T5_10.l.v) T1_4.r T2_3.r T3_10.r T4_2.r T5_10.l suffix12660 = some suffix12660 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_10.r.v).add T4_2.r.v).add T5_10.l.v) T1_4.r T2_3.r T3_10.r T4_2.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12660
  | decide +kernel

theorem ok_root_10_2_10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_10.r.v).add T4_2.r.v).add T5_10.r.v) T1_4.r T2_3.r T3_10.r T4_2.r T5_10.r suffix12660 = some suffix12662 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_10.r.v).add T4_2.r.v).add T5_10.r.v) T1_4.r T2_3.r T3_10.r T4_2.r T5_10.r ([0, 3709058839707243286] ++ tail) = some tail from by
      intro tail
      rfl) suffix12662
  | decide +kernel

theorem ok_root_10_2_10 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_3.v).add T3_10.v).add T4_2.v).add T5_10.v) T1_4 T2_3 T3_10 T4_2 T5_10 suffix11700 = some suffix12662 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_4 T2_3 T3_10 T4_2 T5_10 suffix11701 = some suffix12662
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12117)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11990)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11888)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11887)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11708)
            · exact ok_root_10_2_10_b0
            · exact ok_root_10_2_10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11887)
            · exact ok_root_10_2_10_b2
            · exact ok_root_10_2_10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11989)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11892)
            · exact ok_root_10_2_10_b4
            · exact ok_root_10_2_10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11989)
            · exact ok_root_10_2_10_b6
            · exact ok_root_10_2_10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12073)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12072)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11991)
            · exact ok_root_10_2_10_b8
            · exact ok_root_10_2_10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12072)
            · exact ok_root_10_2_10_b10
            · exact ok_root_10_2_10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12116)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12074)
            · exact ok_root_10_2_10_b12
            · exact ok_root_10_2_10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12116)
            · exact ok_root_10_2_10_b14
            · exact ok_root_10_2_10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12471)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12326)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12325)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12120)
            · exact ok_root_10_2_10_b16
            · exact ok_root_10_2_10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12325)
            · exact ok_root_10_2_10_b18
            · exact ok_root_10_2_10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12470)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12329)
            · exact ok_root_10_2_10_b20
            · exact ok_root_10_2_10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12470)
            · exact ok_root_10_2_10_b22
            · exact ok_root_10_2_10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12561)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12560)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12471)
            · exact ok_root_10_2_10_b24
            · exact ok_root_10_2_10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12560)
            · exact ok_root_10_2_10_b26
            · exact ok_root_10_2_10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12660)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12562)
            · exact ok_root_10_2_10_b28
            · exact ok_root_10_2_10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12660)
            · exact ok_root_10_2_10_b30
            · exact ok_root_10_2_10_b31

theorem ok_root_10_2_11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_10.l.v).add T4_2.l.v).add T5_11.l.v) T1_4.l T2_3.l T3_10.l T4_2.l T5_11.l suffix12663 = some suffix12731 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_10.l.v).add T4_2.l.v).add T5_11.l.v) T1_4.l T2_3.l T3_10.l T4_2.l T5_11.l ([0, 7320919415065622, 21, 7627465771728142, 21, 21, 0, 455, 455, 455, 455, 455, 455, 455, 455, 0, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 21, 21, 0, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 8885031277415718, 0, 455, 455, 455, 455] ++ tail) = some tail from by
      intro tail
      rfl) suffix12731
  | decide +kernel

theorem ok_root_10_2_11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_10.l.v).add T4_2.l.v).add T5_11.r.v) T1_4.l T2_3.l T3_10.l T4_2.l T5_11.r suffix12731 = some suffix12732 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_10.l.v).add T4_2.l.v).add T5_11.r.v) T1_4.l T2_3.l T3_10.l T4_2.l T5_11.r ([256701869137423654] ++ tail) = some tail from by
      intro tail
      rfl) suffix12732
  | decide +kernel

theorem ok_root_10_2_11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_10.l.v).add T4_2.r.v).add T5_11.l.v) T1_4.l T2_3.l T3_10.l T4_2.r T5_11.l suffix12732 = some suffix12733 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_10.l.v).add T4_2.r.v).add T5_11.l.v) T1_4.l T2_3.l T3_10.l T4_2.r T5_11.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix12733
  | decide +kernel

theorem ok_root_10_2_11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_10.l.v).add T4_2.r.v).add T5_11.r.v) T1_4.l T2_3.l T3_10.l T4_2.r T5_11.r suffix12733 = some suffix12733 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_10.l.v).add T4_2.r.v).add T5_11.r.v) T1_4.l T2_3.l T3_10.l T4_2.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12733
  | decide +kernel

theorem ok_root_10_2_11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_10.r.v).add T4_2.l.v).add T5_11.l.v) T1_4.l T2_3.l T3_10.r T4_2.l T5_11.l suffix12733 = some suffix12767 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_10.r.v).add T4_2.l.v).add T5_11.l.v) T1_4.l T2_3.l T3_10.r T4_2.l T5_11.l ([0, 2065524959229431318, 2760605680103595998, 0, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 2570952860964429494, 8801633211538614, 4123881094934346522, 4051946775131462346] ++ tail) = some tail from by
      intro tail
      rfl) suffix12767
  | decide +kernel

theorem ok_root_10_2_11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_10.r.v).add T4_2.l.v).add T5_11.r.v) T1_4.l T2_3.l T3_10.r T4_2.l T5_11.r suffix12767 = some suffix12767 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_10.r.v).add T4_2.l.v).add T5_11.r.v) T1_4.l T2_3.l T3_10.r T4_2.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12767
  | decide +kernel

theorem ok_root_10_2_11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_10.r.v).add T4_2.r.v).add T5_11.l.v) T1_4.l T2_3.l T3_10.r T4_2.r T5_11.l suffix12767 = some suffix12768 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_10.r.v).add T4_2.r.v).add T5_11.l.v) T1_4.l T2_3.l T3_10.r T4_2.r T5_11.l ([1008142744079981418] ++ tail) = some tail from by
      intro tail
      rfl) suffix12768
  | decide +kernel

theorem ok_root_10_2_11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_10.r.v).add T4_2.r.v).add T5_11.r.v) T1_4.l T2_3.l T3_10.r T4_2.r T5_11.r suffix12768 = some suffix12768 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_10.r.v).add T4_2.r.v).add T5_11.r.v) T1_4.l T2_3.l T3_10.r T4_2.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12768
  | decide +kernel

theorem ok_root_10_2_11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_10.l.v).add T4_2.l.v).add T5_11.l.v) T1_4.l T2_3.r T3_10.l T4_2.l T5_11.l suffix12768 = some suffix12895 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_10.l.v).add T4_2.l.v).add T5_11.l.v) T1_4.l T2_3.r T3_10.l T4_2.l T5_11.l ([0, 21, 21, 7002621921819362, 6757480657902362, 21, 6010886753285970, 131367205449905978, 6114808616663482, 5904398554666666, 0, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 8370756529371078, 21, 21, 0, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 0, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 8243523855517378, 8801546659567874, 6002301214455218, 6415412266112938, 6301303944181106, 21, 0, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 1131, 1131, 1131, 1131, 455, 9, 455, 6263848889350154, 750391818094597418, 6748213423134498] ++ tail) = some tail from by
      intro tail
      rfl) suffix12895
  | decide +kernel

theorem ok_root_10_2_11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_10.l.v).add T4_2.l.v).add T5_11.r.v) T1_4.l T2_3.r T3_10.l T4_2.l T5_11.r suffix12895 = some suffix12901 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_10.l.v).add T4_2.l.v).add T5_11.r.v) T1_4.l T2_3.r T3_10.l T4_2.l T5_11.r ([0, 21, 7504872931765454, 6679080073378042, 7099021465598842, 7231679960840690] ++ tail) = some tail from by
      intro tail
      rfl) suffix12901
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay04_03
