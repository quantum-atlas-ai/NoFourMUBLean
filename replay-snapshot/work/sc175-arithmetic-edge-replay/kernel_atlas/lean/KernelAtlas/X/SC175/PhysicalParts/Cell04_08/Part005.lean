import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell04_08.Part004

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay04_08
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_9_8_5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_9.r.v).add T4_8.l.v).add T5_5.l.v) T1_4.r T2_8.r T3_9.r T4_8.l T5_5.l suffix4247 = some suffix4264 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_9.r.v).add T4_8.l.v).add T5_5.l.v) T1_4.r T2_8.r T3_9.r T4_8.l T5_5.l ([0, 4446062247506018310, 4220785963932311558, 4057751063238530346, 4608077768977977510, 3189514709845940546, 4328459845135409158, 3098994782123333954, 3996814346668302342, 3262121561850648434, 3699304899312173062, 3090624831863920442, 4607234387397333670, 4102787814751626006, 3206676930594085362, 4112594969302360070, 3045153991131404474] ++ tail) = some tail from by
      intro tail
      rfl) suffix4264
  | decide +kernel

theorem ok_root_9_8_5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_9.r.v).add T4_8.l.v).add T5_5.r.v) T1_4.r T2_8.r T3_9.r T4_8.l T5_5.r suffix4264 = some suffix4268 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_9.r.v).add T4_8.l.v).add T5_5.r.v) T1_4.r T2_8.r T3_9.r T4_8.l T5_5.r ([0, 5, 2595075043637599138, 2514383869671643874] ++ tail) = some tail from by
      intro tail
      rfl) suffix4268
  | decide +kernel

theorem ok_root_9_8_5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_9.r.v).add T4_8.r.v).add T5_5.l.v) T1_4.r T2_8.r T3_9.r T4_8.r T5_5.l suffix4268 = some suffix4287 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_9.r.v).add T4_8.r.v).add T5_5.l.v) T1_4.r T2_8.r T3_9.r T4_8.r T5_5.l ([0, 1, 3859592936883995794, 4418039274282221686, 3760980675874799798, 2927480494029535506, 13, 2639540388302432362, 3406343040583950342, 2873982416341440234, 3117928706067537926, 2504801835882895058, 13, 3026427709783210410, 13, 3734091019866218638, 2900687594708949162, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix4287
  | decide +kernel

theorem ok_root_9_8_5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_9.r.v).add T4_8.r.v).add T5_5.r.v) T1_4.r T2_8.r T3_9.r T4_8.r T5_5.r suffix4287 = some suffix4300 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_9.r.v).add T4_8.r.v).add T5_5.r.v) T1_4.r T2_8.r T3_9.r T4_8.r T5_5.r ([0, 3323664624406215026, 2486716347283676130, 2396960661872581742, 2378243443429219366, 2315684985685679262, 2361050732532079370, 2280179208367905786, 2180656522579680042, 2162936286355135510, 2675524707201063966, 2486839561221577602, 2387452926986558394] ++ tail) = some tail from by
      intro tail
      rfl) suffix4300
  | decide +kernel

theorem ok_root_9_8_5 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_8.v).add T3_9.v).add T4_8.v).add T5_5.v) T1_4 T2_8 T3_9 T4_8 T5_5 suffix2267 = some suffix4300 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_4 T2_8 T3_9 T4_8 T5_5 suffix2268 = some suffix4300
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2279)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2276)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2272)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2270)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2269)
            · exact ok_root_9_8_5_b0
            · exact ok_root_9_8_5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2271)
            · exact ok_root_9_8_5_b2
            · exact ok_root_9_8_5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2274)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2273)
            · exact ok_root_9_8_5_b4
            · exact ok_root_9_8_5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2275)
            · exact ok_root_9_8_5_b6
            · exact ok_root_9_8_5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2277)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2277)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2277)
            · exact ok_root_9_8_5_b8
            · exact ok_root_9_8_5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2277)
            · exact ok_root_9_8_5_b10
            · exact ok_root_9_8_5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2277)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2277)
            · exact ok_root_9_8_5_b12
            · exact ok_root_9_8_5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2278)
            · exact ok_root_9_8_5_b14
            · exact ok_root_9_8_5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4190)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3593)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3099)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3011)
            · exact ok_root_9_8_5_b16
            · exact ok_root_9_8_5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3475)
            · exact ok_root_9_8_5_b18
            · exact ok_root_9_8_5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3873)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3851)
            · exact ok_root_9_8_5_b20
            · exact ok_root_9_8_5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4095)
            · exact ok_root_9_8_5_b22
            · exact ok_root_9_8_5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4247)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4235)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4234)
            · exact ok_root_9_8_5_b24
            · exact ok_root_9_8_5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4246)
            · exact ok_root_9_8_5_b26
            · exact ok_root_9_8_5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4268)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4264)
            · exact ok_root_9_8_5_b28
            · exact ok_root_9_8_5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4287)
            · exact ok_root_9_8_5_b30
            · exact ok_root_9_8_5_b31

theorem ok_root_9_8_6 : run_root_9_8 T5_6 suffix4300 = some suffix4307 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_8 T5_6 ([0, 2423524506740989366, 1990607656489852366, 2235327397819849758, 0, 17, 2261843988833115074] ++ tail) = some tail from by
      intro tail
      rfl) suffix4307
  | decide +kernel

theorem ok_root_9_8_7 : run_root_9_8 T5_7 suffix4307 = some suffix4307 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_8 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4307
  | decide +kernel

theorem ok_root_9_8_8 : run_root_9_8 T5_8 suffix4307 = some suffix4307 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_8 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4307
  | decide +kernel

theorem ok_root_9_8_9 : run_root_9_8 T5_9 suffix4307 = some suffix4307 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_8 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4307
  | decide +kernel

theorem ok_root_9_8_10 : run_root_9_8 T5_10 suffix4307 = some suffix4307 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_8 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4307
  | decide +kernel

theorem ok_root_9_8_11 : run_root_9_8 T5_11 suffix4307 = some suffix4307 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_8 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4307
  | decide +kernel

theorem ok_root_9_8 : run_root_9 T4_8 suffix1750 = some suffix4307 := by
  have h12 : allH [] run_root_9_8 suffix4307 = some suffix4307 := rfl
  have h11 := prepend (f := run_root_9_8) ok_root_9_8_11 h12
  have h10 := prepend (f := run_root_9_8) ok_root_9_8_10 h11
  have h9 := prepend (f := run_root_9_8) ok_root_9_8_9 h10
  have h8 := prepend (f := run_root_9_8) ok_root_9_8_8 h9
  have h7 := prepend (f := run_root_9_8) ok_root_9_8_7 h8
  have h6 := prepend (f := run_root_9_8) ok_root_9_8_6 h7
  have h5 := prepend (f := run_root_9_8) ok_root_9_8_5 h6
  have h4 := prepend (f := run_root_9_8) ok_root_9_8_4 h5
  have h3 := prepend (f := run_root_9_8) ok_root_9_8_3 h4
  have h2 := prepend (f := run_root_9_8) ok_root_9_8_2 h3
  have h1 := prepend (f := run_root_9_8) ok_root_9_8_1 h2
  have h0 := prepend (f := run_root_9_8) ok_root_9_8_0 h1
  exact h0

theorem ok_root_9_9 : run_root_9 T4_9 suffix4307 = some suffix4340 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_9 ([0, 2182349271291551750, 1, 0, 2965033922811396102, 3008702604631720142, 0, 248502820623795158, 2279577872632932306, 0, 4767322777695730, 2071946097815485338, 0, 925397362470797990, 1007226351941517318, 955831845028242218, 1829978773300716478, 0, 285156141334379186, 1190536823365966966, 727369680989640762, 1739022773629803306, 1856476205155359886, 1469338711098399250, 1712804953673702346, 2675402059244897554, 2440959208713292226, 2064077992859697950, 1802152333707442354, 0, 1567260607202810926, 1122552074320550690, 2000266049810865018] ++ tail) = some tail from by
      intro tail
      rfl) suffix4340
  | decide +kernel

theorem ok_root_9_10 : run_root_9 T4_10 suffix4340 = some suffix4340 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4340
  | decide +kernel

theorem ok_root_9_11 : run_root_9 T4_11 suffix4340 = some suffix4340 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4340
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix1134 = some suffix4340 := by
  have h12 : allH [] run_root_9 suffix4340 = some suffix4340 := rfl
  have h11 := prepend (f := run_root_9) ok_root_9_11 h12
  have h10 := prepend (f := run_root_9) ok_root_9_10 h11
  have h9 := prepend (f := run_root_9) ok_root_9_9 h10
  have h8 := prepend (f := run_root_9) ok_root_9_8 h9
  have h7 := prepend (f := run_root_9) ok_root_9_7 h8
  have h6 := prepend (f := run_root_9) ok_root_9_6 h7
  have h5 := prepend (f := run_root_9) ok_root_9_5 h6
  have h4 := prepend (f := run_root_9) ok_root_9_4 h5
  have h3 := prepend (f := run_root_9) ok_root_9_3 h4
  have h2 := prepend (f := run_root_9) ok_root_9_2 h3
  have h1 := prepend (f := run_root_9) ok_root_9_1 h2
  have h0 := prepend (f := run_root_9) ok_root_9_0 h1
  exact h0

theorem ok_root_10 : run_root T3_10 suffix4340 = some suffix4385 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([7932180477985790, 0, 0, 0, 2399094150519250950, 1, 0, 1, 1, 1, 1, 0, 1, 9, 0, 1, 3065158253224674038, 2164360330933704434, 1272854871428198406, 0, 9, 9, 2659775269237354502, 2064843253610295598, 0, 2271365583545047594, 2036985322616658490, 0, 9, 2028276898278152954, 0, 0, 9, 1227577922451914758, 565100271743956490, 1731418551120945726, 1397677190178625498, 1131938423901984490, 1217964213683779330, 0, 9, 1685818875263851154, 1234380700448647634, 1096560537486623238, 131919147398986090] ++ tail) = some tail from by
      intro tail
      rfl) suffix4385
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix4385 = some suffix4390 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([1065426501007101958, 1172724692567500258, 9, 6433637575563418, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix4390
  | decide +kernel

theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_4.v).add T2_8.v) T1_4 T2_8 L3 L4 L5 suffix0 = some suffix4390 := by
  have h12 : allH [] run_root suffix4390 = some suffix4390 := rfl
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

end NoFourMUBs.KernelAtlas.X.SC175.Replay04_08
