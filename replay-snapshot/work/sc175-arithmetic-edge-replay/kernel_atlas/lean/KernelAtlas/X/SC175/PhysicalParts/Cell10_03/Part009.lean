import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell10_03.Part008

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay10_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_4_1_5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_4.r.v).add T4_1.r.v).add T5_5.r.v) T1_10.r T2_3.r T3_4.r T4_1.r T5_5.r suffix11472 = some suffix11604 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_4.r.v).add T4_1.r.v).add T5_5.r.v) T1_10.r T2_3.r T3_4.r T4_1.r T5_5.r ([0, 1794124910619951110, 0, 903, 903, 903, 27, 903, 903, 1, 903, 903, 1, 903, 903, 1, 27, 1, 1, 0, 903, 903, 903, 903, 27, 1219, 903, 1, 0, 583, 221239288031866910, 583, 583, 583, 583, 1, 583, 583, 583, 583, 5347791605748254, 583, 583, 583, 707812233467015174, 583, 698673127185149958, 583, 583, 1, 771579260329037830, 0, 903, 32220079143776582, 903, 903, 1414560518122156038, 903, 903, 903, 903, 903, 903, 1, 903, 903, 903, 5233485337809446, 475, 903, 1216235060407644166, 842489291140214790, 903, 903, 903, 698532424073392134, 903, 903, 1955009606257356806, 1630812198910849030, 903, 903, 933427346159611910, 2018675555417722886, 2171498815548403718, 0, 583, 1219, 583, 1219, 583, 583, 1219, 583, 583, 1, 583, 1219, 1219, 583, 1, 0, 903, 1219, 903, 903, 1, 903, 903, 1219, 903, 903, 1, 903, 903, 1219, 903, 903, 2594696211448209414, 1, 903, 903, 1219, 1219, 903, 903, 1219, 903, 903, 2235248250291437574, 1, 2811326166700081158] ++ tail) = some tail from by
      intro tail
      rfl) suffix11604
  | decide +kernel

theorem ok_root_4_1_5 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_3.v).add T3_4.v).add T4_1.v).add T5_5.v) T1_10 T2_3 T3_4 T4_1 T5_5 suffix6911 = some suffix11604 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_10 T2_3 T3_4 T4_1 T5_5 suffix6912 = some suffix11604
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7882)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7432)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7302)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7016)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7015)
            · exact ok_root_4_1_5_b0
            · exact ok_root_4_1_5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7301)
            · exact ok_root_4_1_5_b2
            · exact ok_root_4_1_5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7317)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7317)
            · exact ok_root_4_1_5_b4
            · exact ok_root_4_1_5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7431)
            · exact ok_root_4_1_5_b6
            · exact ok_root_4_1_5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7750)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7468)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7467)
            · exact ok_root_4_1_5_b8
            · exact ok_root_4_1_5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7743)
            · exact ok_root_4_1_5_b10
            · exact ok_root_4_1_5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7759)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7759)
            · exact ok_root_4_1_5_b12
            · exact ok_root_4_1_5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7879)
            · exact ok_root_4_1_5_b14
            · exact ok_root_4_1_5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9405)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8847)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8238)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8233)
            · exact ok_root_4_1_5_b16
            · exact ok_root_4_1_5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8838)
            · exact ok_root_4_1_5_b18
            · exact ok_root_4_1_5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8997)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8996)
            · exact ok_root_4_1_5_b20
            · exact ok_root_4_1_5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9398)
            · exact ok_root_4_1_5_b22
            · exact ok_root_4_1_5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10815)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9676)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9663)
            · exact ok_root_4_1_5_b24
            · exact ok_root_4_1_5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10582)
            · exact ok_root_4_1_5_b26
            · exact ok_root_4_1_5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10957)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10954)
            · exact ok_root_4_1_5_b28
            · exact ok_root_4_1_5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11472)
            · exact ok_root_4_1_5_b30
            · exact ok_root_4_1_5_b31

theorem ok_root_4_1_6 : run_root_4_1 T5_6 suffix11604 = some suffix11607 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_1 T5_6 ([0, 971879005394964486, 2128006240573276166] ++ tail) = some tail from by
      intro tail
      rfl) suffix11607
  | decide +kernel

theorem ok_root_4_1_7 : run_root_4_1 T5_7 suffix11607 = some suffix11607 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_1 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11607
  | decide +kernel

theorem ok_root_4_1_8 : run_root_4_1 T5_8 suffix11607 = some suffix11607 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_1 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11607
  | decide +kernel

theorem ok_root_4_1_9 : run_root_4_1 T5_9 suffix11607 = some suffix11607 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_1 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11607
  | decide +kernel

theorem ok_root_4_1_10 : run_root_4_1 T5_10 suffix11607 = some suffix11607 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_1 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11607
  | decide +kernel

theorem ok_root_4_1_11 : run_root_4_1 T5_11 suffix11607 = some suffix11607 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_1 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11607
  | decide +kernel

theorem ok_root_4_1 : run_root_4 T4_1 suffix772 = some suffix11607 := by
  have h12 : allH [] run_root_4_1 suffix11607 = some suffix11607 := rfl
  have h11 := prepend (f := run_root_4_1) ok_root_4_1_11 h12
  have h10 := prepend (f := run_root_4_1) ok_root_4_1_10 h11
  have h9 := prepend (f := run_root_4_1) ok_root_4_1_9 h10
  have h8 := prepend (f := run_root_4_1) ok_root_4_1_8 h9
  have h7 := prepend (f := run_root_4_1) ok_root_4_1_7 h8
  have h6 := prepend (f := run_root_4_1) ok_root_4_1_6 h7
  have h5 := prepend (f := run_root_4_1) ok_root_4_1_5 h6
  have h4 := prepend (f := run_root_4_1) ok_root_4_1_4 h5
  have h3 := prepend (f := run_root_4_1) ok_root_4_1_3 h4
  have h2 := prepend (f := run_root_4_1) ok_root_4_1_2 h3
  have h1 := prepend (f := run_root_4_1) ok_root_4_1_1 h2
  have h0 := prepend (f := run_root_4_1) ok_root_4_1_0 h1
  exact h0

noncomputable def run_root_4_2 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_3.v).add T3_4.v).add T4_2.v).add v.v) T1_10 T2_3 T3_4 T4_2 v

theorem ok_root_4_2_0 : run_root_4_2 T5_0 suffix11607 = some suffix11607 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_2 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11607
  | decide +kernel

theorem ok_root_4_2_1 : run_root_4_2 T5_1 suffix11607 = some suffix11607 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_2 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11607
  | decide +kernel

theorem ok_root_4_2_2 : run_root_4_2 T5_2 suffix11607 = some suffix11607 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_2 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11607
  | decide +kernel

theorem ok_root_4_2_3 : run_root_4_2 T5_3 suffix11607 = some suffix11608 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_2 T5_3 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix11608
  | decide +kernel

theorem ok_root_4_2_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_4.l.v).add T4_2.l.v).add T5_4.l.v) T1_10.l T2_3.l T3_4.l T4_2.l T5_4.l suffix11609 = some suffix11616 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_4.l.v).add T4_2.l.v).add T5_4.l.v) T1_10.l T2_3.l T3_4.l T4_2.l T5_4.l ([0, 3065919557661355438, 4609576640279280926, 21, 3219094146024460054, 4608969010624454014, 4609637118942665838] ++ tail) = some tail from by
      intro tail
      rfl) suffix11616
  | decide +kernel

theorem ok_root_4_2_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_4.l.v).add T4_2.l.v).add T5_4.r.v) T1_10.l T2_3.l T3_4.l T4_2.l T5_4.r suffix11616 = some suffix11795 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_4.l.v).add T4_2.l.v).add T5_4.r.v) T1_10.l T2_3.l T3_4.l T4_2.l T5_4.r ([0, 9, 9, 4526943083868379562, 0, 9, 9, 9, 9, 4189230965025285970, 27, 2867946029449555174, 9, 0, 9, 21, 3192600477049929278, 21, 4608491379421329454, 21, 27, 4446784301041948286, 4069830779705945110, 9, 0, 51, 51, 9, 51, 9, 51, 9, 51, 51, 0, 9, 9, 9, 51, 9, 9, 903, 51, 903, 9, 0, 51, 51, 51, 51, 51, 51, 9, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 0, 51, 9, 51, 6759681951037362, 51, 27, 9, 9, 27, 27, 4193355623983716578, 9, 51, 51, 51, 51, 51, 51, 51, 9, 51, 27, 51, 51, 3699559269706780006, 3544968716527286682, 2949107107319074294, 0, 9, 9, 27, 9, 9, 903, 27, 27, 9, 9, 9, 903, 2120612253837962686, 903, 9, 903, 9, 903, 903, 2526129347800387174, 27, 9, 903, 9, 0, 51, 51, 9, 51, 27, 4608165382801537402, 21, 27, 21, 21, 27, 21, 51, 51, 51, 51, 51, 51, 51, 51, 4116092169071468542, 51, 27, 51, 0, 27, 27, 9, 9, 27, 27, 4608051428280891502, 4157823814810482446, 27, 27, 9, 9, 27, 27, 4608578803460192238, 27, 27, 27, 51, 3653683684637575526, 27, 27, 51, 51, 27, 27, 4608635153045715542, 903, 27, 27, 51, 27, 4609830786203659646, 4414576246801062158] ++ tail) = some tail from by
      intro tail
      rfl) suffix11795
  | decide +kernel

theorem ok_root_4_2_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_4.l.v).add T4_2.r.v).add T5_4.l.v) T1_10.l T2_3.l T3_4.l T4_2.r T5_4.l suffix11795 = some suffix11795 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_4.l.v).add T4_2.r.v).add T5_4.l.v) T1_10.l T2_3.l T3_4.l T4_2.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11795
  | decide +kernel

theorem ok_root_4_2_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_4.l.v).add T4_2.r.v).add T5_4.r.v) T1_10.l T2_3.l T3_4.l T4_2.r T5_4.r suffix11795 = some suffix11796 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_4.l.v).add T4_2.r.v).add T5_4.r.v) T1_10.l T2_3.l T3_4.l T4_2.r T5_4.r ([3986962662792096250] ++ tail) = some tail from by
      intro tail
      rfl) suffix11796
  | decide +kernel

theorem ok_root_4_2_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_4.r.v).add T4_2.l.v).add T5_4.l.v) T1_10.l T2_3.l T3_4.r T4_2.l T5_4.l suffix11796 = some suffix11800 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_4.r.v).add T4_2.l.v).add T5_4.l.v) T1_10.l T2_3.l T3_4.r T4_2.l T5_4.l ([0, 4607690396084061930, 4481087834644981578, 4608076582795327370] ++ tail) = some tail from by
      intro tail
      rfl) suffix11800
  | decide +kernel

theorem ok_root_4_2_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_4.r.v).add T4_2.l.v).add T5_4.r.v) T1_10.l T2_3.l T3_4.r T4_2.l T5_4.r suffix11800 = some suffix11897 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_4.r.v).add T4_2.l.v).add T5_4.r.v) T1_10.l T2_3.l T3_4.r T4_2.l T5_4.r ([0, 4607225010390213706, 3715478288918618390, 4608416669089863446, 4608290044310795450, 21, 4608122099396018950, 4021897754491068422, 0, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 0, 51, 51, 27, 51, 51, 2567059479643160718, 51, 51, 51, 51, 27, 51, 51, 51, 51, 51, 17, 3945160863227680682, 17, 3062455043147563686, 0, 51, 51, 51, 51, 27, 21, 21, 51, 51, 51, 51, 51, 51, 51, 27, 51, 51, 51, 0, 27, 27, 4607809896973715270, 4607590634087118230, 27, 27, 3670502179558490510, 3134512680663564438, 27, 27, 21, 27, 27, 27, 21, 27, 27, 27, 51, 51, 27, 27, 51, 51, 27, 27, 51, 27, 27, 27, 51, 27, 4607593063737173554, 4607717147214133014, 4084771566189912854, 3688455185503691086, 3634411860916625998] ++ tail) = some tail from by
      intro tail
      rfl) suffix11897
  | decide +kernel

theorem ok_root_4_2_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_4.r.v).add T4_2.r.v).add T5_4.l.v) T1_10.l T2_3.l T3_4.r T4_2.r T5_4.l suffix11897 = some suffix11897 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_4.r.v).add T4_2.r.v).add T5_4.l.v) T1_10.l T2_3.l T3_4.r T4_2.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11897
  | decide +kernel

theorem ok_root_4_2_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_4.r.v).add T4_2.r.v).add T5_4.r.v) T1_10.l T2_3.l T3_4.r T4_2.r T5_4.r suffix11897 = some suffix11898 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_4.r.v).add T4_2.r.v).add T5_4.r.v) T1_10.l T2_3.l T3_4.r T4_2.r T5_4.r ([4589175005327902314] ++ tail) = some tail from by
      intro tail
      rfl) suffix11898
  | decide +kernel

theorem ok_root_4_2_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_4.l.v).add T4_2.l.v).add T5_4.l.v) T1_10.l T2_3.r T3_4.l T4_2.l T5_4.l suffix11898 = some suffix11899 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_4.l.v).add T4_2.l.v).add T5_4.l.v) T1_10.l T2_3.r T3_4.l T4_2.l T5_4.l ([4610252870221585910] ++ tail) = some tail from by
      intro tail
      rfl) suffix11899
  | decide +kernel

theorem ok_root_4_2_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_4.l.v).add T4_2.l.v).add T5_4.r.v) T1_10.l T2_3.r T3_4.l T4_2.l T5_4.r suffix11899 = some suffix11980 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_4.l.v).add T4_2.l.v).add T5_4.r.v) T1_10.l T2_3.r T3_4.l T4_2.l T5_4.r ([0, 3327673375988235662, 2823024468284517430, 21, 0, 27, 27, 9, 27, 27, 21, 27, 27, 3962153527233743434, 21, 3611619277448937238, 0, 9, 9, 2913597022089985726, 27, 9, 9, 3400214020761354078, 2931611472139058822, 9, 2589267591844564638, 903, 9, 3012772717512245046, 27, 2976673560339181310, 903, 2607264441117658758, 3503796554618642318, 903, 3003703997146083014, 2904053570399227094, 4610191298346359626, 0, 27, 27, 21, 3030514853750074822, 27, 27, 21, 27, 27, 27, 21, 27, 27, 27, 27, 27, 4116285708736724958, 903, 27, 27, 4609900916253497850, 27, 27, 27, 21, 4134300210392563478, 27, 27, 21, 27, 4610103113776298970, 0, 21, 3084557761515826742, 21, 4608648631022253986, 21, 21, 3629783312619036166, 4610490477220321610, 4610411088760031682] ++ tail) = some tail from by
      intro tail
      rfl) suffix11980
  | decide +kernel

theorem ok_root_4_2_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_4.l.v).add T4_2.r.v).add T5_4.l.v) T1_10.l T2_3.r T3_4.l T4_2.r T5_4.l suffix11980 = some suffix11980 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_4.l.v).add T4_2.r.v).add T5_4.l.v) T1_10.l T2_3.r T3_4.l T4_2.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11980
  | decide +kernel

theorem ok_root_4_2_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_4.l.v).add T4_2.r.v).add T5_4.r.v) T1_10.l T2_3.r T3_4.l T4_2.r T5_4.r suffix11980 = some suffix11981 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_4.l.v).add T4_2.r.v).add T5_4.r.v) T1_10.l T2_3.r T3_4.l T4_2.r T5_4.r ([4609210966774151378] ++ tail) = some tail from by
      intro tail
      rfl) suffix11981
  | decide +kernel

theorem ok_root_4_2_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_4.r.v).add T4_2.l.v).add T5_4.l.v) T1_10.l T2_3.r T3_4.r T4_2.l T5_4.l suffix11981 = some suffix11982 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_4.r.v).add T4_2.l.v).add T5_4.l.v) T1_10.l T2_3.r T3_4.r T4_2.l T5_4.l ([4608336410503444490] ++ tail) = some tail from by
      intro tail
      rfl) suffix11982
  | decide +kernel

theorem ok_root_4_2_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_4.r.v).add T4_2.l.v).add T5_4.r.v) T1_10.l T2_3.r T3_4.r T4_2.l T5_4.r suffix11982 = some suffix12024 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_4.r.v).add T4_2.l.v).add T5_4.r.v) T1_10.l T2_3.r T3_4.r T4_2.l T5_4.r ([0, 21, 4609014807672612098, 21, 4400692335040184326, 21, 4608564791635625442, 0, 27, 27, 21, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 21, 27, 27, 27, 27, 27, 27, 0, 21, 21, 21, 21, 21, 21, 4391192297348153366, 4363994657347199174, 4608943066593756134, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix12024
  | decide +kernel

theorem ok_root_4_2_4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_4.r.v).add T4_2.r.v).add T5_4.l.v) T1_10.l T2_3.r T3_4.r T4_2.r T5_4.l suffix12024 = some suffix12024 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_4.r.v).add T4_2.r.v).add T5_4.l.v) T1_10.l T2_3.r T3_4.r T4_2.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12024
  | decide +kernel

theorem ok_root_4_2_4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_4.r.v).add T4_2.r.v).add T5_4.r.v) T1_10.l T2_3.r T3_4.r T4_2.r T5_4.r suffix12024 = some suffix12025 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_4.r.v).add T4_2.r.v).add T5_4.r.v) T1_10.l T2_3.r T3_4.r T4_2.r T5_4.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix12025
  | decide +kernel

theorem ok_root_4_2_4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_4.l.v).add T4_2.l.v).add T5_4.l.v) T1_10.r T2_3.l T3_4.l T4_2.l T5_4.l suffix12025 = some suffix12028 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_4.l.v).add T4_2.l.v).add T5_4.l.v) T1_10.r T2_3.l T3_4.l T4_2.l T5_4.l ([0, 4608251288186244614, 4483131125636414606] ++ tail) = some tail from by
      intro tail
      rfl) suffix12028
  | decide +kernel

theorem ok_root_4_2_4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_4.l.v).add T4_2.l.v).add T5_4.r.v) T1_10.r T2_3.l T3_4.l T4_2.l T5_4.r suffix12028 = some suffix12233 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_4.l.v).add T4_2.l.v).add T5_4.r.v) T1_10.r T2_3.l T3_4.l T4_2.l T5_4.r ([0, 2426355299009867422, 0, 51, 9, 9, 903, 51, 903, 1489941626915777782, 51, 51, 0, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 0, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 2181169394338045206, 3120392554862211030, 0, 2030575411302976966, 903, 51, 903, 2174672852573957614, 903, 2318955020388101710, 903, 903, 903, 903, 2589205890344537774, 903, 2048651253614595582, 903, 51, 903, 2201755825420840534, 903, 2364061205017341590, 903, 2643398374641102678, 903, 2679374360742293302, 903, 2444457744349064542, 0, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 0, 51, 27, 51, 51, 27, 27, 51, 51, 27, 27, 51, 903, 27, 27, 51, 27, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 27, 51, 51, 4392927190822104406, 0, 51, 51, 3309798765779603342, 4157949451194587814, 51, 4607751210072185222, 51, 3909995921345084486, 51, 51, 1354371362175258246, 3341675440391417334, 0, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 3047885819745070926, 2165471301754630070, 0, 51, 51, 51, 51, 51, 51, 0, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 3495044434129583690] ++ tail) = some tail from by
      intro tail
      rfl) suffix12233
  | decide +kernel

theorem ok_root_4_2_4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_4.l.v).add T4_2.r.v).add T5_4.l.v) T1_10.r T2_3.l T3_4.l T4_2.r T5_4.l suffix12233 = some suffix12233 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_4.l.v).add T4_2.r.v).add T5_4.l.v) T1_10.r T2_3.l T3_4.l T4_2.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12233
  | decide +kernel

theorem ok_root_4_2_4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_4.l.v).add T4_2.r.v).add T5_4.r.v) T1_10.r T2_3.l T3_4.l T4_2.r T5_4.r suffix12233 = some suffix12234 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_4.l.v).add T4_2.r.v).add T5_4.r.v) T1_10.r T2_3.l T3_4.l T4_2.r T5_4.r ([4112992104361622998] ++ tail) = some tail from by
      intro tail
      rfl) suffix12234
  | decide +kernel

theorem ok_root_4_2_4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_4.r.v).add T4_2.l.v).add T5_4.l.v) T1_10.r T2_3.l T3_4.r T4_2.l T5_4.l suffix12234 = some suffix12237 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_4.r.v).add T4_2.l.v).add T5_4.l.v) T1_10.r T2_3.l T3_4.r T4_2.l T5_4.l ([0, 17, 4607653876895811602] ++ tail) = some tail from by
      intro tail
      rfl) suffix12237
  | decide +kernel

theorem ok_root_4_2_4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_4.r.v).add T4_2.l.v).add T5_4.r.v) T1_10.r T2_3.l T3_4.r T4_2.l T5_4.r suffix12237 = some suffix12378 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_4.r.v).add T4_2.l.v).add T5_4.r.v) T1_10.r T2_3.l T3_4.r T4_2.l T5_4.r ([0, 0, 51, 51, 51, 51, 51, 51, 51, 0, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 17, 17, 17, 0, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 0, 27, 27, 51, 51, 51, 27, 51, 51, 27, 27, 51, 27, 27, 27, 51, 27, 51, 27, 51, 51, 51, 51, 51, 51, 27, 27, 51, 51, 51, 27, 51, 51, 4300943231260083930, 4431548292114147610, 3751504936075060306, 3359692129237951198, 17, 17, 0, 51, 51, 51, 51, 51, 51, 51, 51, 17, 4071259485717474614, 0, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 3692957395462748970, 17, 3116497517431825434, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix12378
  | decide +kernel

theorem ok_root_4_2_4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_4.r.v).add T4_2.r.v).add T5_4.l.v) T1_10.r T2_3.l T3_4.r T4_2.r T5_4.l suffix12378 = some suffix12378 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_4.r.v).add T4_2.r.v).add T5_4.l.v) T1_10.r T2_3.l T3_4.r T4_2.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12378
  | decide +kernel

theorem ok_root_4_2_4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_4.r.v).add T4_2.r.v).add T5_4.r.v) T1_10.r T2_3.l T3_4.r T4_2.r T5_4.r suffix12378 = some suffix12379 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_4.r.v).add T4_2.r.v).add T5_4.r.v) T1_10.r T2_3.l T3_4.r T4_2.r T5_4.r ([4125303186887469590] ++ tail) = some tail from by
      intro tail
      rfl) suffix12379
  | decide +kernel

theorem ok_root_4_2_4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_4.l.v).add T4_2.l.v).add T5_4.l.v) T1_10.r T2_3.r T3_4.l T4_2.l T5_4.l suffix12379 = some suffix12379 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_4.l.v).add T4_2.l.v).add T5_4.l.v) T1_10.r T2_3.r T3_4.l T4_2.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12379
  | decide +kernel

theorem ok_root_4_2_4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_4.l.v).add T4_2.l.v).add T5_4.r.v) T1_10.r T2_3.r T3_4.l T4_2.l T5_4.r suffix12379 = some suffix12468 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_4.l.v).add T4_2.l.v).add T5_4.r.v) T1_10.r T2_3.r T3_4.l T4_2.l T5_4.r ([0, 3620344349512957718, 3030505477836795566, 3093353476581428814, 4438631690835753850, 0, 27, 27, 3998796251809767158, 903, 27, 27, 51, 27, 4250689968395345246, 27, 4160591587485162862, 903, 27, 27, 21, 27, 51, 27, 3872343618958949918, 903, 27, 27, 51, 51, 4106337286076554462, 903, 4034235711514959070, 903, 4609698245999434122, 27, 4609689355350129098, 903, 4267327779052563338, 0, 3291828450814463750, 4609803807101844138, 4608401906718484658, 3998849028250615454, 4609865457121188282, 903, 51, 4608058318029941294, 3872361211094801846, 4609654127852452282, 3701611452911574598, 4538027542020307386, 4348691639541582314, 3021189677271674574, 3870808702342073066, 0, 51, 475, 3763984549366685038, 903, 51, 51, 51, 51, 3980047380720114806, 475, 13, 903, 51, 475, 4465459775224519122, 903, 475, 475, 475, 51, 51, 51, 51, 475, 475, 13, 475, 475, 475, 4130830006734748826, 13, 3898076590727752106, 3816862263753337282] ++ tail) = some tail from by
      intro tail
      rfl) suffix12468
  | decide +kernel

theorem ok_root_4_2_4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_4.l.v).add T4_2.r.v).add T5_4.l.v) T1_10.r T2_3.r T3_4.l T4_2.r T5_4.l suffix12468 = some suffix12468 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_4.l.v).add T4_2.r.v).add T5_4.l.v) T1_10.r T2_3.r T3_4.l T4_2.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12468
  | decide +kernel

theorem ok_root_4_2_4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_4.l.v).add T4_2.r.v).add T5_4.r.v) T1_10.r T2_3.r T3_4.l T4_2.r T5_4.r suffix12468 = some suffix12469 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_4.l.v).add T4_2.r.v).add T5_4.r.v) T1_10.r T2_3.r T3_4.l T4_2.r T5_4.r ([4514102167525743550] ++ tail) = some tail from by
      intro tail
      rfl) suffix12469
  | decide +kernel

theorem ok_root_4_2_4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_4.r.v).add T4_2.l.v).add T5_4.l.v) T1_10.r T2_3.r T3_4.r T4_2.l T5_4.l suffix12469 = some suffix12470 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_4.r.v).add T4_2.l.v).add T5_4.l.v) T1_10.r T2_3.r T3_4.r T4_2.l T5_4.l ([4607574085010589930] ++ tail) = some tail from by
      intro tail
      rfl) suffix12470
  | decide +kernel

theorem ok_root_4_2_4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_4.r.v).add T4_2.l.v).add T5_4.r.v) T1_10.r T2_3.r T3_4.r T4_2.l T5_4.r suffix12470 = some suffix12568 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_4.r.v).add T4_2.l.v).add T5_4.r.v) T1_10.r T2_3.r T3_4.r T4_2.l T5_4.r ([0, 4608181608025171586, 0, 27, 27, 51, 27, 27, 27, 51, 27, 27, 27, 21, 27, 27, 27, 27, 27, 27, 51, 27, 27, 27, 51, 27, 27, 27, 51, 27, 27, 27, 51, 27, 4607961542382159602, 0, 51, 4608147241338394526, 51, 51, 21, 21, 51, 51, 51, 51, 21, 4608260721574511906, 51, 4346173163115807686, 3994831231847088614, 3940656008898331286, 4608590669292086410, 4608388195851879666, 4373608177252147694, 21, 4607785148687615810, 0, 51, 27, 51, 51, 51, 27, 51, 51, 51, 27, 51, 51, 51, 27, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 4607517234819885686, 4066914535559005434, 3697558188600886118, 3643418192965452806, 4608251341592716634, 4607996108807800250, 4085324715304870758, 4085078347391067062] ++ tail) = some tail from by
      intro tail
      rfl) suffix12568
  | decide +kernel

theorem ok_root_4_2_4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_4.r.v).add T4_2.r.v).add T5_4.l.v) T1_10.r T2_3.r T3_4.r T4_2.r T5_4.l suffix12568 = some suffix12568 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_4.r.v).add T4_2.r.v).add T5_4.l.v) T1_10.r T2_3.r T3_4.r T4_2.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12568
  | decide +kernel

theorem ok_root_4_2_4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_4.r.v).add T4_2.r.v).add T5_4.r.v) T1_10.r T2_3.r T3_4.r T4_2.r T5_4.r suffix12568 = some suffix12570 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_4.r.v).add T4_2.r.v).add T5_4.r.v) T1_10.r T2_3.r T3_4.r T4_2.r T5_4.r ([0, 4607592286688437618] ++ tail) = some tail from by
      intro tail
      rfl) suffix12570
  | decide +kernel

theorem ok_root_4_2_4 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_3.v).add T3_4.v).add T4_2.v).add T5_4.v) T1_10 T2_3 T3_4 T4_2 T5_4 suffix11608 = some suffix12570 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_10 T2_3 T3_4 T4_2 T5_4 suffix11609 = some suffix12570
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12025)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11898)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11796)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11795)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11616)
            · exact ok_root_4_2_4_b0
            · exact ok_root_4_2_4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11795)
            · exact ok_root_4_2_4_b2
            · exact ok_root_4_2_4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11897)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11800)
            · exact ok_root_4_2_4_b4
            · exact ok_root_4_2_4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11897)
            · exact ok_root_4_2_4_b6
            · exact ok_root_4_2_4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11981)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11980)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11899)
            · exact ok_root_4_2_4_b8
            · exact ok_root_4_2_4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11980)
            · exact ok_root_4_2_4_b10
            · exact ok_root_4_2_4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12024)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11982)
            · exact ok_root_4_2_4_b12
            · exact ok_root_4_2_4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12024)
            · exact ok_root_4_2_4_b14
            · exact ok_root_4_2_4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12379)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12234)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12233)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12028)
            · exact ok_root_4_2_4_b16
            · exact ok_root_4_2_4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12233)
            · exact ok_root_4_2_4_b18
            · exact ok_root_4_2_4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12378)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12237)
            · exact ok_root_4_2_4_b20
            · exact ok_root_4_2_4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12378)
            · exact ok_root_4_2_4_b22
            · exact ok_root_4_2_4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12469)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12468)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12379)
            · exact ok_root_4_2_4_b24
            · exact ok_root_4_2_4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12468)
            · exact ok_root_4_2_4_b26
            · exact ok_root_4_2_4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12568)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12470)
            · exact ok_root_4_2_4_b28
            · exact ok_root_4_2_4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12568)
            · exact ok_root_4_2_4_b30
            · exact ok_root_4_2_4_b31

theorem ok_root_4_2_5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_4.l.v).add T4_2.l.v).add T5_5.l.v) T1_10.l T2_3.l T3_4.l T4_2.l T5_5.l suffix12571 = some suffix12639 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_4.l.v).add T4_2.l.v).add T5_5.l.v) T1_10.l T2_3.l T3_4.l T4_2.l T5_5.l ([0, 1750355462691752282, 9, 3528305613512402062, 9, 9, 0, 9, 27, 6627474871605074, 903, 903, 27, 903, 6847445321111618, 0, 903, 27, 903, 903, 903, 903, 903, 903, 903, 27, 903, 903, 903, 9, 9, 0, 27, 27, 9, 27, 27, 9, 27, 27, 903, 903, 27, 27, 27, 27, 27, 27, 903, 903, 27, 27, 903, 903, 27, 27, 903, 903, 27, 27, 27, 27, 2541986534563660686, 0, 9, 903, 4126385904039921334, 903] ++ tail) = some tail from by
      intro tail
      rfl) suffix12639
  | decide +kernel

theorem ok_root_4_2_5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_4.l.v).add T4_2.l.v).add T5_5.r.v) T1_10.l T2_3.l T3_4.l T4_2.l T5_5.r suffix12639 = some suffix12640 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_4.l.v).add T4_2.l.v).add T5_5.r.v) T1_10.l T2_3.l T3_4.l T4_2.l T5_5.r ([1929611334681359350] ++ tail) = some tail from by
      intro tail
      rfl) suffix12640
  | decide +kernel

theorem ok_root_4_2_5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_4.l.v).add T4_2.r.v).add T5_5.l.v) T1_10.l T2_3.l T3_4.l T4_2.r T5_5.l suffix12640 = some suffix12641 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_4.l.v).add T4_2.r.v).add T5_5.l.v) T1_10.l T2_3.l T3_4.l T4_2.r T5_5.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix12641
  | decide +kernel

theorem ok_root_4_2_5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_4.l.v).add T4_2.r.v).add T5_5.r.v) T1_10.l T2_3.l T3_4.l T4_2.r T5_5.r suffix12641 = some suffix12641 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_4.l.v).add T4_2.r.v).add T5_5.r.v) T1_10.l T2_3.l T3_4.l T4_2.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12641
  | decide +kernel

theorem ok_root_4_2_5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_4.r.v).add T4_2.l.v).add T5_5.l.v) T1_10.l T2_3.l T3_4.r T4_2.l T5_5.l suffix12641 = some suffix12675 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_4.r.v).add T4_2.l.v).add T5_5.l.v) T1_10.l T2_3.l T3_4.r T4_2.l T5_5.l ([0, 3415051803189370886, 1720383817664860406, 0, 27, 27, 4049333808497181746, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 752576125355389254, 27, 27, 2458973054251802766, 27, 27, 27, 27, 27, 27, 27, 27, 1946619012191842310, 4269719403773105190, 3161719107681509382, 3251606296309112958] ++ tail) = some tail from by
      intro tail
      rfl) suffix12675
  | decide +kernel

theorem ok_root_4_2_5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_4.r.v).add T4_2.l.v).add T5_5.r.v) T1_10.l T2_3.l T3_4.r T4_2.l T5_5.r suffix12675 = some suffix12675 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_4.r.v).add T4_2.l.v).add T5_5.r.v) T1_10.l T2_3.l T3_4.r T4_2.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12675
  | decide +kernel

theorem ok_root_4_2_5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_4.r.v).add T4_2.r.v).add T5_5.l.v) T1_10.l T2_3.l T3_4.r T4_2.r T5_5.l suffix12675 = some suffix12676 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_4.r.v).add T4_2.r.v).add T5_5.l.v) T1_10.l T2_3.l T3_4.r T4_2.r T5_5.l ([4607629757762671086] ++ tail) = some tail from by
      intro tail
      rfl) suffix12676
  | decide +kernel

theorem ok_root_4_2_5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_4.r.v).add T4_2.r.v).add T5_5.r.v) T1_10.l T2_3.l T3_4.r T4_2.r T5_5.r suffix12676 = some suffix12676 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_4.r.v).add T4_2.r.v).add T5_5.r.v) T1_10.l T2_3.l T3_4.r T4_2.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12676
  | decide +kernel

theorem ok_root_4_2_5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_4.l.v).add T4_2.l.v).add T5_5.l.v) T1_10.l T2_3.r T3_4.l T4_2.l T5_5.l suffix12676 = some suffix12803 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_4.l.v).add T4_2.l.v).add T5_5.l.v) T1_10.l T2_3.r T3_4.l T4_2.l T5_5.l ([0, 9, 9, 4470208249515443042, 2633540106142615442, 9, 2913193252214893434, 4611278984499091226, 3809427831672726922, 4223714175111915538, 0, 903, 27, 903, 903, 9, 903, 903, 903, 9, 903, 903, 903, 903, 903, 27, 903, 903, 903, 903, 903, 903, 903, 903, 903, 2908144419376395426, 9, 9, 0, 27, 27, 903, 903, 27, 27, 27, 27, 27, 27, 3111632449370639718, 903, 27, 27, 27, 27, 27, 27, 27, 903, 27, 27, 27, 27, 27, 27, 903, 903, 27, 27, 27, 27, 0, 27, 27, 903, 903, 903, 27, 903, 27, 903, 903, 27, 27, 27, 903, 27, 903, 903, 903, 27, 27, 27, 903, 4451458243368396226, 3568968839158633430, 3021419934083533886, 2615859014274853666, 3012271928621239298, 9, 0, 27, 3503647824011803910, 21, 3336891535446711542, 27, 27, 21, 4610367731442399050, 27, 27, 903, 903, 27, 27, 27, 27, 4611180325974957118, 4611470734018108502, 4611567370564279502, 27, 27, 21, 21, 4467146427458978750, 4609668733116855686, 4034404789937759706] ++ tail) = some tail from by
      intro tail
      rfl) suffix12803
  | decide +kernel

theorem ok_root_4_2_5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_4.l.v).add T4_2.l.v).add T5_5.r.v) T1_10.l T2_3.r T3_4.l T4_2.l T5_5.r suffix12803 = some suffix12809 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_4.l.v).add T4_2.l.v).add T5_5.r.v) T1_10.l T2_3.r T3_4.l T4_2.l T5_5.r ([0, 9, 1822738709740168850, 2363490670152182362, 3399495193502999062, 3228094103965582514] ++ tail) = some tail from by
      intro tail
      rfl) suffix12809
  | decide +kernel

theorem ok_root_4_2_5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_4.l.v).add T4_2.r.v).add T5_5.l.v) T1_10.l T2_3.r T3_4.l T4_2.r T5_5.l suffix12809 = some suffix12810 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_4.l.v).add T4_2.r.v).add T5_5.l.v) T1_10.l T2_3.r T3_4.l T4_2.r T5_5.l ([4037447834398180898] ++ tail) = some tail from by
      intro tail
      rfl) suffix12810
  | decide +kernel

theorem ok_root_4_2_5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_4.l.v).add T4_2.r.v).add T5_5.r.v) T1_10.l T2_3.r T3_4.l T4_2.r T5_5.r suffix12810 = some suffix12811 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_4.l.v).add T4_2.r.v).add T5_5.r.v) T1_10.l T2_3.r T3_4.l T4_2.r T5_5.r ([3299830331370767842] ++ tail) = some tail from by
      intro tail
      rfl) suffix12811
  | decide +kernel

theorem ok_root_4_2_5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_4.r.v).add T4_2.l.v).add T5_5.l.v) T1_10.l T2_3.r T3_4.r T4_2.l T5_5.l suffix12811 = some suffix12907 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_4.r.v).add T4_2.l.v).add T5_5.l.v) T1_10.l T2_3.r T3_4.r T4_2.l T5_5.l ([0, 4248656667494629382, 3343662171239571462, 4608865369298378774, 3698491638774087686, 4609269432061345934, 1, 21, 0, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 0, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 4608456019023860802, 4302176948370387122, 3626029270216015878, 3099442571213611014, 3751857312221347846, 3207326617779765254, 0, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 4425145775833702406, 0, 21, 21, 21, 21, 4609238806920237482, 3977679124895342598, 1, 4085527935575031814, 3563409703359094790] ++ tail) = some tail from by
      intro tail
      rfl) suffix12907
  | decide +kernel

theorem ok_root_4_2_5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_4.r.v).add T4_2.l.v).add T5_5.r.v) T1_10.l T2_3.r T3_4.r T4_2.l T5_5.r suffix12907 = some suffix12911 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_4.r.v).add T4_2.l.v).add T5_5.r.v) T1_10.l T2_3.r T3_4.r T4_2.l T5_5.r ([0, 2469664862677925894, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix12911
  | decide +kernel

theorem ok_root_4_2_5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_4.r.v).add T4_2.r.v).add T5_5.l.v) T1_10.l T2_3.r T3_4.r T4_2.r T5_5.l suffix12911 = some suffix12912 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_4.r.v).add T4_2.r.v).add T5_5.l.v) T1_10.l T2_3.r T3_4.r T4_2.r T5_5.l ([4608455958768714770] ++ tail) = some tail from by
      intro tail
      rfl) suffix12912
  | decide +kernel

theorem ok_root_4_2_5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_4.r.v).add T4_2.r.v).add T5_5.r.v) T1_10.l T2_3.r T3_4.r T4_2.r T5_5.r suffix12912 = some suffix12913 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_4.r.v).add T4_2.r.v).add T5_5.r.v) T1_10.l T2_3.r T3_4.r T4_2.r T5_5.r ([3744596092489908230] ++ tail) = some tail from by
      intro tail
      rfl) suffix12913
  | decide +kernel

theorem ok_root_4_2_5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_4.l.v).add T4_2.l.v).add T5_5.l.v) T1_10.r T2_3.l T3_4.l T4_2.l T5_5.l suffix12913 = some suffix13126 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_4.l.v).add T4_2.l.v).add T5_5.l.v) T1_10.r T2_3.l T3_4.l T4_2.l T5_5.l ([0, 1255293115265747990, 0, 7647313848974066, 51, 903, 903, 903, 51, 903, 51, 7453748548147850, 51, 51, 903, 903, 51, 903, 51, 6847230690105578, 0, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 1354464691814321090, 1948956859287514174, 0, 27, 903, 903, 903, 27, 27, 51, 903, 27, 27, 903, 903, 27, 27, 27, 27, 51, 903, 903, 903, 27, 903, 51, 903, 27, 903, 903, 903, 27, 27, 51, 903, 0, 903, 903, 903, 903, 903, 903, 27, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 27, 903, 903, 903, 0, 3319889684397553754, 903, 903, 903, 903, 51, 903, 903, 903, 903, 2401973474798073550, 692290256437726478, 0, 51, 51, 475, 51, 475, 51, 475, 475, 51, 475, 6327824067303562, 0, 903, 475, 475, 903, 903, 903, 475, 475, 903, 903, 475, 475, 475, 903, 475, 475, 475, 903, 809529025233734806, 1687738846720691566, 0, 51, 475, 903, 903, 51, 51, 51, 903, 475, 475, 475, 903, 51, 475, 51, 475, 475, 475, 475, 475, 51, 475, 51, 475, 475, 475, 475, 475, 51, 475, 51, 475, 0, 475, 475, 903, 903, 475, 903, 903, 475, 903, 903, 903, 475, 475, 475, 475, 475, 475, 475, 475, 0, 903, 903, 51, 903, 51, 903, 2086611116347095106] ++ tail) = some tail from by
      intro tail
      rfl) suffix13126
  | decide +kernel

theorem ok_root_4_2_5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_4.l.v).add T4_2.l.v).add T5_5.r.v) T1_10.r T2_3.l T3_4.l T4_2.l T5_5.r suffix13126 = some suffix13129 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_4.l.v).add T4_2.l.v).add T5_5.r.v) T1_10.r T2_3.l T3_4.l T4_2.l T5_5.r ([0, 7243269288884258, 6653365240616954] ++ tail) = some tail from by
      intro tail
      rfl) suffix13129
  | decide +kernel

theorem ok_root_4_2_5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_4.l.v).add T4_2.r.v).add T5_5.l.v) T1_10.r T2_3.l T3_4.l T4_2.r T5_5.l suffix13129 = some suffix13130 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_4.l.v).add T4_2.r.v).add T5_5.l.v) T1_10.r T2_3.l T3_4.l T4_2.r T5_5.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix13130
  | decide +kernel

theorem ok_root_4_2_5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_4.l.v).add T4_2.r.v).add T5_5.r.v) T1_10.r T2_3.l T3_4.l T4_2.r T5_5.r suffix13130 = some suffix13130 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_4.l.v).add T4_2.r.v).add T5_5.r.v) T1_10.r T2_3.l T3_4.l T4_2.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13130
  | decide +kernel

theorem ok_root_4_2_5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_4.r.v).add T4_2.l.v).add T5_5.l.v) T1_10.r T2_3.l T3_4.r T4_2.l T5_5.l suffix13130 = some suffix13314 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_4.r.v).add T4_2.l.v).add T5_5.l.v) T1_10.r T2_3.l T3_4.r T4_2.l T5_5.l ([0, 0, 51, 51, 356399983949247102, 51, 51, 1288037782244716670, 51, 51, 51, 51, 51, 51, 51, 51, 680597266565690118, 1891519465699030082, 2350886439512806030, 0, 27, 27, 51, 903, 27, 27, 51, 1846483792583544982, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 51, 51, 27, 27, 51, 51, 27, 27, 27, 27, 27, 27, 27, 27, 0, 27, 27, 27, 27, 27, 27, 27, 27, 903, 903, 903, 903, 903, 27, 903, 903, 903, 27, 27, 27, 903, 0, 51, 51, 4467722722146776682, 903, 51, 2413936980727459982, 51, 903, 51, 51, 903, 51, 51, 1765586167023005990, 2900325370981917006, 2360016956078428166, 2945361229648896582, 2485994479999529150, 0, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 608266573219623926, 17, 0, 51, 51, 51, 51, 51, 51, 51, 51, 27, 27, 51, 51, 27, 27, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 0, 475, 903, 903, 903, 903, 903, 475, 903, 903, 903, 27, 903, 903, 903, 475, 475, 475, 475, 680051952800674094, 1333073434979635670, 475, 475, 475, 475, 475, 475, 51, 903, 0, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 2302252186043676390, 2666137924070744790, 2134713580391846270, 17, 2296843012207268462] ++ tail) = some tail from by
      intro tail
      rfl) suffix13314
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay10_03
