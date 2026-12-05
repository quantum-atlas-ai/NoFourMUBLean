import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell07_10.Part004

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay07_10
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_7_8_1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.r.v).add T3_7.r.v).add T4_8.l.v).add T5_1.r.v) T1_7.r T2_10.r T3_7.r T4_8.l T5_1.r suffix6840 = some suffix6841 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.r.v).add T3_7.r.v).add T4_8.l.v).add T5_1.r.v) T1_7.r T2_10.r T3_7.r T4_8.l T5_1.r ([3002513438455896834] ++ tail) = some tail from by
      intro tail
      rfl) suffix6841
  | decide +kernel

theorem ok_root_7_8_1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.r.v).add T3_7.r.v).add T4_8.r.v).add T5_1.l.v) T1_7.r T2_10.r T3_7.r T4_8.r T5_1.l suffix6841 = some suffix6943 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.r.v).add T3_7.r.v).add T4_8.r.v).add T5_1.l.v) T1_7.r T2_10.r T3_7.r T4_8.r T5_1.l ([0, 3862400221610777630, 3745404027886639946, 0, 1187, 523, 1187, 135, 523, 135, 523, 523, 523, 523, 523, 0, 523, 523, 135, 135, 523, 135, 135, 135, 523, 523, 523, 523, 523, 523, 523, 135, 523, 523, 135, 135, 523, 523, 135, 135, 523, 523, 523, 523, 523, 523, 523, 3453755333611102094, 3372594521769516654, 2760052015450464254, 0, 523, 523, 135, 135, 523, 523, 135, 135, 523, 523, 523, 135, 523, 523, 523, 523, 523, 135, 135, 135, 523, 523, 523, 523, 3529248705074961282, 5, 1456568592404381694, 0, 523, 523, 523, 523, 523, 523, 523, 523, 523, 523, 523, 523, 523, 523, 523, 3210394412223831638, 3183276611294207350, 2580119488825409534, 2733128080783580846, 3799069017411427202, 3475799081551404582, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix6943
  | decide +kernel

theorem ok_root_7_8_1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.r.v).add T3_7.r.v).add T4_8.r.v).add T5_1.r.v) T1_7.r T2_10.r T3_7.r T4_8.r T5_1.r suffix6943 = some suffix7044 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.r.v).add T3_7.r.v).add T4_8.r.v).add T5_1.r.v) T1_7.r T2_10.r T3_7.r T4_8.r T5_1.r ([0, 3655402884842920602, 5, 0, 523, 523, 135, 135, 523, 523, 135, 135, 523, 523, 523, 523, 523, 523, 135, 523, 523, 135, 523, 523, 523, 135, 135, 523, 523, 523, 523, 0, 523, 523, 963, 523, 963, 523, 963, 523, 523, 523, 523, 963, 523, 523, 963, 3309483099624054166, 3264394721794989294, 0, 523, 523, 135, 135, 523, 523, 135, 135, 523, 523, 135, 523, 523, 523, 523, 523, 523, 523, 135, 135, 523, 523, 135, 135, 523, 523, 523, 523, 523, 523, 523, 523, 3048442159238749702, 5, 0, 523, 523, 523, 523, 523, 523, 523, 5, 5, 2832110919155195310, 2913105635685965030, 3718127781452716770, 5, 3408236776169413990, 3363192361592036558, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix7044
  | decide +kernel

theorem ok_root_7_8_1 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_10.v).add T3_7.v).add T4_8.v).add T5_1.v) T1_7 T2_10 T3_7 T4_8 T5_1 suffix907 = some suffix7044 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_7 T2_10 T3_7 T4_8 T5_1 suffix908 = some suffix7044
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6583)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4265)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1953)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1137)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1065)
            · exact ok_root_7_8_1_b0
            · exact ok_root_7_8_1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1652)
            · exact ok_root_7_8_1_b2
            · exact ok_root_7_8_1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2401)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2228)
            · exact ok_root_7_8_1_b4
            · exact ok_root_7_8_1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3347)
            · exact ok_root_7_8_1_b6
            · exact ok_root_7_8_1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4895)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4349)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4346)
            · exact ok_root_7_8_1_b8
            · exact ok_root_7_8_1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4777)
            · exact ok_root_7_8_1_b10
            · exact ok_root_7_8_1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5079)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5047)
            · exact ok_root_7_8_1_b12
            · exact ok_root_7_8_1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5997)
            · exact ok_root_7_8_1_b14
            · exact ok_root_7_8_1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6823)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6604)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6585)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6584)
            · exact ok_root_7_8_1_b16
            · exact ok_root_7_8_1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6595)
            · exact ok_root_7_8_1_b18
            · exact ok_root_7_8_1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6608)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6605)
            · exact ok_root_7_8_1_b20
            · exact ok_root_7_8_1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6679)
            · exact ok_root_7_8_1_b22
            · exact ok_root_7_8_1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6839)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6824)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6824)
            · exact ok_root_7_8_1_b24
            · exact ok_root_7_8_1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6834)
            · exact ok_root_7_8_1_b26
            · exact ok_root_7_8_1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6841)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6840)
            · exact ok_root_7_8_1_b28
            · exact ok_root_7_8_1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6943)
            · exact ok_root_7_8_1_b30
            · exact ok_root_7_8_1_b31

theorem ok_root_7_8_2 : run_root_7_8 T5_2 suffix7044 = some suffix7090 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_8 T5_2 ([0, 4609886201401471598, 4609095170976772894, 4610624316185867514, 0, 3201081568580905298, 2489148064474548586, 9, 9, 3318492157543119098, 2408307919445928202, 2435671607060155346, 2048159926535703434, 4214522988130736826, 3398866118231636602, 2859035956584926326, 9, 3773003194108484042, 3511821529027648074, 2904274391846730950, 2480637208819821622, 3574111433081754850, 3129015196765395314, 0, 2318544236830365866, 2435821303849950210, 1958211251089066922, 3493670118028745042, 3255098750128888218, 2994575254610853166, 2462807708652035198, 2463027834315381966, 4149595325054589042, 0, 4357956350559394730, 3030031919037193502, 3808666472922749474, 3853588488960088698, 3408721135766871414, 3102335941118172542, 3538973587060825462, 0, 3529373365343099362, 3093425653739953494, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix7090
  | decide +kernel

theorem ok_root_7_8_3 : run_root_7_8 T5_3 suffix7090 = some suffix7091 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_8 T5_3 ([4520584414849209706] ++ tail) = some tail from by
      intro tail
      rfl) suffix7091
  | decide +kernel

theorem ok_root_7_8_4 : run_root_7_8 T5_4 suffix7091 = some suffix7091 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_8 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7091
  | decide +kernel

theorem ok_root_7_8_5 : run_root_7_8 T5_5 suffix7091 = some suffix7091 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_8 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7091
  | decide +kernel

theorem ok_root_7_8_6 : run_root_7_8 T5_6 suffix7091 = some suffix7091 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_8 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7091
  | decide +kernel

theorem ok_root_7_8_7 : run_root_7_8 T5_7 suffix7091 = some suffix7091 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_8 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7091
  | decide +kernel

theorem ok_root_7_8_8 : run_root_7_8 T5_8 suffix7091 = some suffix7091 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_8 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7091
  | decide +kernel

theorem ok_root_7_8_9 : run_root_7_8 T5_9 suffix7091 = some suffix7091 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_8 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7091
  | decide +kernel

theorem ok_root_7_8_10 : run_root_7_8 T5_10 suffix7091 = some suffix7091 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_8 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7091
  | decide +kernel

theorem ok_root_7_8_11 : run_root_7_8 T5_11 suffix7091 = some suffix7092 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_8 T5_11 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix7092
  | decide +kernel

theorem ok_root_7_8 : run_root_7 T4_8 suffix142 = some suffix7092 := by
  have h12 : allH [] run_root_7_8 suffix7092 = some suffix7092 := rfl
  have h11 := prepend (f := run_root_7_8) ok_root_7_8_11 h12
  have h10 := prepend (f := run_root_7_8) ok_root_7_8_10 h11
  have h9 := prepend (f := run_root_7_8) ok_root_7_8_9 h10
  have h8 := prepend (f := run_root_7_8) ok_root_7_8_8 h9
  have h7 := prepend (f := run_root_7_8) ok_root_7_8_7 h8
  have h6 := prepend (f := run_root_7_8) ok_root_7_8_6 h7
  have h5 := prepend (f := run_root_7_8) ok_root_7_8_5 h6
  have h4 := prepend (f := run_root_7_8) ok_root_7_8_4 h5
  have h3 := prepend (f := run_root_7_8) ok_root_7_8_3 h4
  have h2 := prepend (f := run_root_7_8) ok_root_7_8_2 h3
  have h1 := prepend (f := run_root_7_8) ok_root_7_8_1 h2
  have h0 := prepend (f := run_root_7_8) ok_root_7_8_0 h1
  exact h0

noncomputable def run_root_7_9 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_10.v).add T3_7.v).add T4_9.v).add v.v) T1_7 T2_10 T3_7 T4_9 v

theorem ok_root_7_9_0 : run_root_7_9 T5_0 suffix7092 = some suffix7119 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_9 T5_0 ([0, 0, 17, 17, 977288424450356714, 1999604964379068170, 0, 157984886039247186, 5658733836794154, 7241779920288814, 499905910332087218, 0, 4520178108495202, 21, 1495202089933629146, 923711465228478186, 274727123031300338, 0, 6239387460425994, 21, 21, 5574767841971082, 7689916790550198, 6371131731053258, 5869934801111586, 1756410739428977418, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix7119
  | decide +kernel

theorem ok_root_7_9_1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.l.v).add T3_7.l.v).add T4_9.l.v).add T5_1.l.v) T1_7.l T2_10.l T3_7.l T4_9.l T5_1.l suffix7120 = some suffix7233 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.l.v).add T3_7.l.v).add T4_9.l.v).add T5_1.l.v) T1_7.l T2_10.l T3_7.l T4_9.l T5_1.l ([0, 17, 1729389800893389638, 0, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 1972584010818241542, 2134713837904904934, 0, 135, 135, 135, 135, 1224987095512633870, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 0, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 752108945274410330, 707073386877744226, 17, 0, 135, 135, 135, 135, 17, 2783231780527146050, 0, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 0, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 17, 1891519388887926226] ++ tail) = some tail from by
      intro tail
      rfl) suffix7233
  | decide +kernel

theorem ok_root_7_9_1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.l.v).add T3_7.l.v).add T4_9.l.v).add T5_1.r.v) T1_7.l T2_10.l T3_7.l T4_9.l T5_1.r suffix7233 = some suffix7294 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.l.v).add T3_7.l.v).add T4_9.l.v).add T5_1.r.v) T1_7.l T2_10.l T3_7.l T4_9.l T5_1.r ([0, 0, 135, 135, 135, 135, 135, 135, 2153063667517723238, 0, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 1883428232132010590, 0, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 3386714941273842698, 3035433608759444262, 0, 135, 135, 135, 135, 135, 135, 135, 963, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 963, 135, 135, 135, 135, 3422744434387354182, 2062656582544270562] ++ tail) = some tail from by
      intro tail
      rfl) suffix7294
  | decide +kernel

theorem ok_root_7_9_1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.l.v).add T3_7.l.v).add T4_9.r.v).add T5_1.l.v) T1_7.l T2_10.l T3_7.l T4_9.r T5_1.l suffix7294 = some suffix7295 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.l.v).add T3_7.l.v).add T4_9.r.v).add T5_1.l.v) T1_7.l T2_10.l T3_7.l T4_9.r T5_1.l ([1729389561419573346] ++ tail) = some tail from by
      intro tail
      rfl) suffix7295
  | decide +kernel

theorem ok_root_7_9_1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.l.v).add T3_7.l.v).add T4_9.r.v).add T5_1.r.v) T1_7.l T2_10.l T3_7.l T4_9.r T5_1.r suffix7295 = some suffix7295 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.l.v).add T3_7.l.v).add T4_9.r.v).add T5_1.r.v) T1_7.l T2_10.l T3_7.l T4_9.r T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7295
  | decide +kernel

theorem ok_root_7_9_1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.l.v).add T3_7.r.v).add T4_9.l.v).add T5_1.l.v) T1_7.l T2_10.l T3_7.r T4_9.l T5_1.l suffix7295 = some suffix7532 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.l.v).add T3_7.r.v).add T4_9.l.v).add T5_1.l.v) T1_7.l T2_10.l T3_7.r T4_9.l T5_1.l ([0, 0, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 0, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 5549782168721618, 97700928214449670, 908445712653102246, 0, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 0, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 5800016316233842, 6117018666768506, 7699485185428766, 494286319856979158, 7559224295955434, 0, 135, 135, 135, 135, 0, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 986296098496387682, 1061399892018786302, 0, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 0, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 0, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 22525697633024546, 1396123960435224250, 0, 135, 135, 135, 135, 135, 135, 0, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 457962819362155950] ++ tail) = some tail from by
      intro tail
      rfl) suffix7532
  | decide +kernel

theorem ok_root_7_9_1_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_1.r.l.v) T1_7.l.l T2_10.l.l T3_7.r.l T4_9.l.l T5_1.r.l suffix7533 = some suffix7553 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_1.r.l.v) T1_7.l.l T2_10.l.l T3_7.r.l T4_9.l.l T5_1.r.l ([0, 135, 135, 9, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135] ++ tail) = some tail from by
      intro tail
      rfl) suffix7553
  | decide +kernel

theorem ok_root_7_9_1_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_1.r.r.v) T1_7.l.l T2_10.l.l T3_7.r.l T4_9.l.l T5_1.r.r suffix7553 = some suffix7558 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_1.r.r.v) T1_7.l.l T2_10.l.l T3_7.r.l T4_9.l.l T5_1.r.r ([0, 963, 963, 963, 963] ++ tail) = some tail from by
      intro tail
      rfl) suffix7558
  | decide +kernel

theorem ok_root_7_9_1_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_1.r.l.v) T1_7.l.l T2_10.l.l T3_7.r.l T4_9.l.r T5_1.r.l suffix7558 = some suffix7558 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_1.r.l.v) T1_7.l.l T2_10.l.l T3_7.r.l T4_9.l.r T5_1.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7558
  | decide +kernel

theorem ok_root_7_9_1_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_1.r.r.v) T1_7.l.l T2_10.l.l T3_7.r.l T4_9.l.r T5_1.r.r suffix7558 = some suffix7558 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_1.r.r.v) T1_7.l.l T2_10.l.l T3_7.r.l T4_9.l.r T5_1.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7558
  | decide +kernel

theorem ok_root_7_9_1_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_1.r.l.v) T1_7.l.l T2_10.l.l T3_7.r.r T4_9.l.l T5_1.r.l suffix7558 = some suffix7559 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_1.r.l.v) T1_7.l.l T2_10.l.l T3_7.r.r T4_9.l.l T5_1.r.l ([1345338908512463858] ++ tail) = some tail from by
      intro tail
      rfl) suffix7559
  | decide +kernel

theorem ok_root_7_9_1_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_1.r.r.v) T1_7.l.l T2_10.l.l T3_7.r.r T4_9.l.l T5_1.r.r suffix7559 = some suffix7560 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_1.r.r.v) T1_7.l.l T2_10.l.l T3_7.r.r T4_9.l.l T5_1.r.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix7560
  | decide +kernel

theorem ok_root_7_9_1_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_1.r.l.v) T1_7.l.l T2_10.l.l T3_7.r.r T4_9.l.r T5_1.r.l suffix7560 = some suffix7560 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_1.r.l.v) T1_7.l.l T2_10.l.l T3_7.r.r T4_9.l.r T5_1.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7560
  | decide +kernel

theorem ok_root_7_9_1_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_1.r.r.v) T1_7.l.l T2_10.l.l T3_7.r.r T4_9.l.r T5_1.r.r suffix7560 = some suffix7560 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_1.r.r.v) T1_7.l.l T2_10.l.l T3_7.r.r T4_9.l.r T5_1.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7560
  | decide +kernel

theorem ok_root_7_9_1_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_1.r.l.v) T1_7.l.l T2_10.l.r T3_7.r.l T4_9.l.l T5_1.r.l suffix7560 = some suffix7591 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_1.r.l.v) T1_7.l.l T2_10.l.r T3_7.r.l T4_9.l.l T5_1.r.l ([0, 135, 135, 135, 135, 135, 135, 135, 135, 963, 135, 135, 963, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135] ++ tail) = some tail from by
      intro tail
      rfl) suffix7591
  | decide +kernel

theorem ok_root_7_9_1_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_1.r.r.v) T1_7.l.l T2_10.l.r T3_7.r.l T4_9.l.l T5_1.r.r suffix7591 = some suffix7602 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_1.r.r.v) T1_7.l.l T2_10.l.r T3_7.r.l T4_9.l.l T5_1.r.r ([0, 963, 963, 963, 135, 963, 135, 963, 963, 963, 135] ++ tail) = some tail from by
      intro tail
      rfl) suffix7602
  | decide +kernel

theorem ok_root_7_9_1_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_1.r.l.v) T1_7.l.l T2_10.l.r T3_7.r.l T4_9.l.r T5_1.r.l suffix7602 = some suffix7603 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_1.r.l.v) T1_7.l.l T2_10.l.r T3_7.r.l T4_9.l.r T5_1.r.l ([6478104439986314] ++ tail) = some tail from by
      intro tail
      rfl) suffix7603
  | decide +kernel

theorem ok_root_7_9_1_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_1.r.r.v) T1_7.l.l T2_10.l.r T3_7.r.l T4_9.l.r T5_1.r.r suffix7603 = some suffix7603 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_1.r.r.v) T1_7.l.l T2_10.l.r T3_7.r.l T4_9.l.r T5_1.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7603
  | decide +kernel

theorem ok_root_7_9_1_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_1.r.l.v) T1_7.l.l T2_10.l.r T3_7.r.r T4_9.l.l T5_1.r.l suffix7603 = some suffix7604 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_1.r.l.v) T1_7.l.l T2_10.l.r T3_7.r.r T4_9.l.l T5_1.r.l ([1043725474395876374] ++ tail) = some tail from by
      intro tail
      rfl) suffix7604
  | decide +kernel

theorem ok_root_7_9_1_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_1.r.r.v) T1_7.l.l T2_10.l.r T3_7.r.r T4_9.l.l T5_1.r.r suffix7604 = some suffix7605 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_1.r.r.v) T1_7.l.l T2_10.l.r T3_7.r.r T4_9.l.l T5_1.r.r ([1408503841483230106] ++ tail) = some tail from by
      intro tail
      rfl) suffix7605
  | decide +kernel

theorem ok_root_7_9_1_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_1.r.l.v) T1_7.l.l T2_10.l.r T3_7.r.r T4_9.l.r T5_1.r.l suffix7605 = some suffix7606 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_1.r.l.v) T1_7.l.l T2_10.l.r T3_7.r.r T4_9.l.r T5_1.r.l ([494106322072751018] ++ tail) = some tail from by
      intro tail
      rfl) suffix7606
  | decide +kernel

theorem ok_root_7_9_1_b5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_1.r.r.v) T1_7.l.l T2_10.l.r T3_7.r.r T4_9.l.r T5_1.r.r suffix7606 = some suffix7607 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_1.r.r.v) T1_7.l.l T2_10.l.r T3_7.r.r T4_9.l.r T5_1.r.r ([989519774485031746] ++ tail) = some tail from by
      intro tail
      rfl) suffix7607
  | decide +kernel

theorem ok_root_7_9_1_b5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_1.r.l.v) T1_7.l.r T2_10.l.l T3_7.r.l T4_9.l.l T5_1.r.l suffix7607 = some suffix7632 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_1.r.l.v) T1_7.l.r T2_10.l.l T3_7.r.l T4_9.l.l T5_1.r.l ([0, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135] ++ tail) = some tail from by
      intro tail
      rfl) suffix7632
  | decide +kernel

theorem ok_root_7_9_1_b5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_1.r.r.v) T1_7.l.r T2_10.l.l T3_7.r.l T4_9.l.l T5_1.r.r suffix7632 = some suffix7648 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_1.r.r.v) T1_7.l.r T2_10.l.l T3_7.r.l T4_9.l.l T5_1.r.r ([0, 963, 1315, 135, 963, 135, 963, 135, 1315, 135, 135, 963, 135, 135, 963, 135] ++ tail) = some tail from by
      intro tail
      rfl) suffix7648
  | decide +kernel

theorem ok_root_7_9_1_b5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_1.r.l.v) T1_7.l.r T2_10.l.l T3_7.r.l T4_9.l.r T5_1.r.l suffix7648 = some suffix7649 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_1.r.l.v) T1_7.l.r T2_10.l.l T3_7.r.l T4_9.l.r T5_1.r.l ([986640158155307850] ++ tail) = some tail from by
      intro tail
      rfl) suffix7649
  | decide +kernel

theorem ok_root_7_9_1_b5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_1.r.r.v) T1_7.l.r T2_10.l.l T3_7.r.l T4_9.l.r T5_1.r.r suffix7649 = some suffix7650 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_1.r.r.v) T1_7.l.r T2_10.l.l T3_7.r.l T4_9.l.r T5_1.r.r ([1794134270498581066] ++ tail) = some tail from by
      intro tail
      rfl) suffix7650
  | decide +kernel

theorem ok_root_7_9_1_b5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_1.r.l.v) T1_7.l.r T2_10.l.l T3_7.r.r T4_9.l.l T5_1.r.l suffix7650 = some suffix7674 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_1.r.l.v) T1_7.l.r T2_10.l.l T3_7.r.r T4_9.l.l T5_1.r.l ([0, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135] ++ tail) = some tail from by
      intro tail
      rfl) suffix7674
  | decide +kernel

theorem ok_root_7_9_1_b5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_1.r.r.v) T1_7.l.r T2_10.l.l T3_7.r.r T4_9.l.l T5_1.r.r suffix7674 = some suffix7687 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_1.r.r.v) T1_7.l.r T2_10.l.l T3_7.r.r T4_9.l.l T5_1.r.r ([0, 1315, 135, 963, 135, 1315, 1315, 135, 963, 135, 9, 135, 135] ++ tail) = some tail from by
      intro tail
      rfl) suffix7687
  | decide +kernel

theorem ok_root_7_9_1_b5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_1.r.l.v) T1_7.l.r T2_10.l.l T3_7.r.r T4_9.l.r T5_1.r.l suffix7687 = some suffix7688 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_1.r.l.v) T1_7.l.r T2_10.l.l T3_7.r.r T4_9.l.r T5_1.r.l ([1489190145078242390] ++ tail) = some tail from by
      intro tail
      rfl) suffix7688
  | decide +kernel

theorem ok_root_7_9_1_b5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_1.r.r.v) T1_7.l.r T2_10.l.l T3_7.r.r T4_9.l.r T5_1.r.r suffix7688 = some suffix7689 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_1.r.r.v) T1_7.l.r T2_10.l.l T3_7.r.r T4_9.l.r T5_1.r.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix7689
  | decide +kernel

theorem ok_root_7_9_1_b5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_1.r.l.v) T1_7.l.r T2_10.l.r T3_7.r.l T4_9.l.l T5_1.r.l suffix7689 = some suffix7722 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_1.r.l.v) T1_7.l.r T2_10.l.r T3_7.r.l T4_9.l.l T5_1.r.l ([0, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135] ++ tail) = some tail from by
      intro tail
      rfl) suffix7722
  | decide +kernel

theorem ok_root_7_9_1_b5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_1.r.r.v) T1_7.l.r T2_10.l.r T3_7.r.l T4_9.l.l T5_1.r.r suffix7722 = some suffix7752 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_1.r.r.v) T1_7.l.r T2_10.l.r T3_7.r.l T4_9.l.l T5_1.r.r ([0, 135, 963, 135, 135, 963, 135, 963, 135, 963, 135, 135, 963, 135, 963, 135, 963, 135, 135, 963, 135, 135, 135, 963, 135, 963, 135, 963, 135, 135] ++ tail) = some tail from by
      intro tail
      rfl) suffix7752
  | decide +kernel

theorem ok_root_7_9_1_b5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_1.r.l.v) T1_7.l.r T2_10.l.r T3_7.r.l T4_9.l.r T5_1.r.l suffix7752 = some suffix7768 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_1.r.l.v) T1_7.l.r T2_10.l.r T3_7.r.l T4_9.l.r T5_1.r.l ([0, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135] ++ tail) = some tail from by
      intro tail
      rfl) suffix7768
  | decide +kernel

theorem ok_root_7_9_1_b5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_1.r.r.v) T1_7.l.r T2_10.l.r T3_7.r.l T4_9.l.r T5_1.r.r suffix7768 = some suffix7769 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_1.r.r.v) T1_7.l.r T2_10.l.r T3_7.r.l T4_9.l.r T5_1.r.r ([1281014605172713898] ++ tail) = some tail from by
      intro tail
      rfl) suffix7769
  | decide +kernel

theorem ok_root_7_9_1_b5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_1.r.l.v) T1_7.l.r T2_10.l.r T3_7.r.r T4_9.l.l T5_1.r.l suffix7769 = some suffix7802 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_1.r.l.v) T1_7.l.r T2_10.l.r T3_7.r.r T4_9.l.l T5_1.r.l ([0, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135] ++ tail) = some tail from by
      intro tail
      rfl) suffix7802
  | decide +kernel

theorem ok_root_7_9_1_b5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_1.r.r.v) T1_7.l.r T2_10.l.r T3_7.r.r T4_9.l.l T5_1.r.r suffix7802 = some suffix7834 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_1.r.r.v) T1_7.l.r T2_10.l.r T3_7.r.r T4_9.l.l T5_1.r.r ([0, 135, 963, 135, 963, 135, 963, 135, 135, 963, 135, 963, 135, 963, 135, 963, 135, 963, 135, 135, 135, 963, 135, 135, 135, 963, 135, 135, 135, 963, 135, 135] ++ tail) = some tail from by
      intro tail
      rfl) suffix7834
  | decide +kernel

theorem ok_root_7_9_1_b5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_1.r.l.v) T1_7.l.r T2_10.l.r T3_7.r.r T4_9.l.r T5_1.r.l suffix7834 = some suffix7835 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_1.r.l.v) T1_7.l.r T2_10.l.r T3_7.r.r T4_9.l.r T5_1.r.l ([1261649563793219582] ++ tail) = some tail from by
      intro tail
      rfl) suffix7835
  | decide +kernel

theorem ok_root_7_9_1_b5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_1.r.r.v) T1_7.l.r T2_10.l.r T3_7.r.r T4_9.l.r T5_1.r.r suffix7835 = some suffix7836 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_1.r.r.v) T1_7.l.r T2_10.l.r T3_7.r.r T4_9.l.r T5_1.r.r ([1489401509008509906] ++ tail) = some tail from by
      intro tail
      rfl) suffix7836
  | decide +kernel

theorem ok_root_7_9_1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.l.v).add T3_7.r.v).add T4_9.l.v).add T5_1.r.v) T1_7.l T2_10.l T3_7.r T4_9.l T5_1.r suffix7532 = some suffix7836 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_10.l T3_7.r T4_9.l T5_1.r suffix7533 = some suffix7836
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7607)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7560)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7558)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7558)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7553)
            · exact ok_root_7_9_1_b5_b0
            · exact ok_root_7_9_1_b5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7558)
            · exact ok_root_7_9_1_b5_b2
            · exact ok_root_7_9_1_b5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7560)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7559)
            · exact ok_root_7_9_1_b5_b4
            · exact ok_root_7_9_1_b5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7560)
            · exact ok_root_7_9_1_b5_b6
            · exact ok_root_7_9_1_b5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7603)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7602)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7591)
            · exact ok_root_7_9_1_b5_b8
            · exact ok_root_7_9_1_b5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7603)
            · exact ok_root_7_9_1_b5_b10
            · exact ok_root_7_9_1_b5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7605)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7604)
            · exact ok_root_7_9_1_b5_b12
            · exact ok_root_7_9_1_b5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7606)
            · exact ok_root_7_9_1_b5_b14
            · exact ok_root_7_9_1_b5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7689)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7650)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7648)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7632)
            · exact ok_root_7_9_1_b5_b16
            · exact ok_root_7_9_1_b5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7649)
            · exact ok_root_7_9_1_b5_b18
            · exact ok_root_7_9_1_b5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7687)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7674)
            · exact ok_root_7_9_1_b5_b20
            · exact ok_root_7_9_1_b5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7688)
            · exact ok_root_7_9_1_b5_b22
            · exact ok_root_7_9_1_b5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7769)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7752)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7722)
            · exact ok_root_7_9_1_b5_b24
            · exact ok_root_7_9_1_b5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7768)
            · exact ok_root_7_9_1_b5_b26
            · exact ok_root_7_9_1_b5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7834)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7802)
            · exact ok_root_7_9_1_b5_b28
            · exact ok_root_7_9_1_b5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7835)
            · exact ok_root_7_9_1_b5_b30
            · exact ok_root_7_9_1_b5_b31

theorem ok_root_7_9_1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.l.v).add T3_7.r.v).add T4_9.r.v).add T5_1.l.v) T1_7.l T2_10.l T3_7.r T4_9.r T5_1.l suffix7836 = some suffix7837 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.l.v).add T3_7.r.v).add T4_9.r.v).add T5_1.l.v) T1_7.l T2_10.l T3_7.r T4_9.r T5_1.l ([49547839716957526] ++ tail) = some tail from by
      intro tail
      rfl) suffix7837
  | decide +kernel

theorem ok_root_7_9_1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.l.v).add T3_7.r.v).add T4_9.r.v).add T5_1.r.v) T1_7.l T2_10.l T3_7.r T4_9.r T5_1.r suffix7837 = some suffix7838 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.l.v).add T3_7.r.v).add T4_9.r.v).add T5_1.r.v) T1_7.l T2_10.l T3_7.r T4_9.r T5_1.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix7838
  | decide +kernel

theorem ok_root_7_9_1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.r.v).add T3_7.l.v).add T4_9.l.v).add T5_1.l.v) T1_7.l T2_10.r T3_7.l T4_9.l T5_1.l suffix7838 = some suffix7923 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.r.v).add T3_7.l.v).add T4_9.l.v).add T5_1.l.v) T1_7.l T2_10.r T3_7.l T4_9.l T5_1.l ([0, 1576267570287235854, 1801447865188262294, 4511940210168866, 0, 959275189977944150, 13, 14126507060359742, 149357658237727254, 5365434958156566, 13, 716168942812155910, 5383113152500398, 523, 5594055958131582, 1774426207277912374, 1828469523073831062, 135, 135, 135, 135, 1567260822062944414, 523, 523, 523, 68011390324879870, 230299306429305318, 4784489808712962, 4855313576162294, 5505777983878402, 140719895253730214, 2422943836375721098, 2693160071724172126, 0, 1187, 2467979970206032542, 1187, 135, 135, 2269848009290900166, 2341923281414177350, 1187, 523, 986296538675630710, 3089564241676501926, 1187, 135, 135, 3035626659393782662, 1187, 1187, 2206771277742932894, 0, 135, 135, 135, 135, 135, 135, 135, 135, 523, 523, 523, 523, 995303944046875078, 135, 135, 135, 135, 135, 135, 135, 3125725117529613078, 523, 523, 135, 135, 135, 1197965141164869146, 1333073555045008674, 239473052705463338, 897447778274732266, 175648734874314122, 491103465295660146] ++ tail) = some tail from by
      intro tail
      rfl) suffix7923
  | decide +kernel

theorem ok_root_7_9_1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.r.v).add T3_7.l.v).add T4_9.l.v).add T5_1.r.v) T1_7.l T2_10.r T3_7.l T4_9.l T5_1.r suffix7923 = some suffix7955 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.r.v).add T3_7.l.v).add T4_9.l.v).add T5_1.r.v) T1_7.l T2_10.r T3_7.l T4_9.l T5_1.r ([0, 0, 963, 963, 135, 135, 523, 870712052722074430, 0, 963, 135, 135, 135, 523, 523, 523, 1094462669927542886, 3332829239406617158, 135, 135, 135, 135, 523, 523, 523, 135, 2594081571512451254, 3063362539020690086, 1558254128909099966, 2198864925127799702, 2748827446610088774, 1171736346623116298] ++ tail) = some tail from by
      intro tail
      rfl) suffix7955
  | decide +kernel

theorem ok_root_7_9_1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.r.v).add T3_7.l.v).add T4_9.r.v).add T5_1.l.v) T1_7.l T2_10.r T3_7.l T4_9.r T5_1.l suffix7955 = some suffix7956 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.r.v).add T3_7.l.v).add T4_9.r.v).add T5_1.l.v) T1_7.l T2_10.r T3_7.l T4_9.r T5_1.l ([355792427156424874] ++ tail) = some tail from by
      intro tail
      rfl) suffix7956
  | decide +kernel

theorem ok_root_7_9_1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.r.v).add T3_7.l.v).add T4_9.r.v).add T5_1.r.v) T1_7.l T2_10.r T3_7.l T4_9.r T5_1.r suffix7956 = some suffix7957 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.r.v).add T3_7.l.v).add T4_9.r.v).add T5_1.r.v) T1_7.l T2_10.r T3_7.l T4_9.r T5_1.r ([797313054515103746] ++ tail) = some tail from by
      intro tail
      rfl) suffix7957
  | decide +kernel

theorem ok_root_7_9_1_b12_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_1.l.l.v) T1_7.l.l T2_10.r.l T3_7.r.l T4_9.l.l T5_1.l.l suffix7958 = some suffix7987 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_1.l.l.v) T1_7.l.l T2_10.r.l T3_7.r.l T4_9.l.l T5_1.l.l ([0, 1187, 6310532998510226, 21, 21, 7172239958161762, 21, 21, 21, 21, 735, 735, 21, 1187, 135, 1187, 135, 1187, 135, 21, 135, 1187, 523, 21, 6222580825970266, 1187, 1187, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix7987
  | decide +kernel

theorem ok_root_7_9_1_b12_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_1.l.r.v) T1_7.l.l T2_10.r.l T3_7.r.l T4_9.l.l T5_1.l.r suffix7987 = some suffix8020 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_1.l.r.v) T1_7.l.l T2_10.r.l T3_7.r.l T4_9.l.l T5_1.l.r ([0, 135, 135, 135, 135, 135, 135, 135, 135, 523, 523, 21, 6495353863386706, 735, 523, 21, 21, 135, 135, 135, 135, 135, 135, 135, 135, 523, 523, 6284256438892082, 135, 523, 135, 135, 135] ++ tail) = some tail from by
      intro tail
      rfl) suffix8020
  | decide +kernel

theorem ok_root_7_9_1_b12_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_1.l.l.v) T1_7.l.l T2_10.r.l T3_7.r.l T4_9.l.r T5_1.l.l suffix8020 = some suffix8021 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_1.l.l.v) T1_7.l.l T2_10.r.l T3_7.r.l T4_9.l.r T5_1.l.l ([6283775620339810] ++ tail) = some tail from by
      intro tail
      rfl) suffix8021
  | decide +kernel

theorem ok_root_7_9_1_b12_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_1.l.r.v) T1_7.l.l T2_10.r.l T3_7.r.l T4_9.l.r T5_1.l.r suffix8021 = some suffix8022 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_1.l.r.v) T1_7.l.l T2_10.r.l T3_7.r.l T4_9.l.r T5_1.l.r ([6512774250354778] ++ tail) = some tail from by
      intro tail
      rfl) suffix8022
  | decide +kernel

theorem ok_root_7_9_1_b12_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_1.l.l.v) T1_7.l.l T2_10.r.l T3_7.r.r T4_9.l.l T5_1.l.l suffix8022 = some suffix8023 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_1.l.l.v) T1_7.l.l T2_10.r.l T3_7.r.r T4_9.l.l T5_1.l.l ([7699588616719438] ++ tail) = some tail from by
      intro tail
      rfl) suffix8023
  | decide +kernel

theorem ok_root_7_9_1_b12_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_1.l.r.v) T1_7.l.l T2_10.r.l T3_7.r.r T4_9.l.l T5_1.l.r suffix8023 = some suffix8024 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_1.l.r.v) T1_7.l.l T2_10.r.l T3_7.r.r T4_9.l.l T5_1.l.r ([17107348667993374] ++ tail) = some tail from by
      intro tail
      rfl) suffix8024
  | decide +kernel

theorem ok_root_7_9_1_b12_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_1.l.l.v) T1_7.l.l T2_10.r.l T3_7.r.r T4_9.l.r T5_1.l.l suffix8024 = some suffix8025 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_1.l.l.v) T1_7.l.l T2_10.r.l T3_7.r.r T4_9.l.r T5_1.l.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix8025
  | decide +kernel

theorem ok_root_7_9_1_b12_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_1.l.r.v) T1_7.l.l T2_10.r.l T3_7.r.r T4_9.l.r T5_1.l.r suffix8025 = some suffix8026 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_1.l.r.v) T1_7.l.l T2_10.r.l T3_7.r.r T4_9.l.r T5_1.l.r ([7541632537520954] ++ tail) = some tail from by
      intro tail
      rfl) suffix8026
  | decide +kernel

theorem ok_root_7_9_1_b12_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_1.l.l.v) T1_7.l.l T2_10.r.r T3_7.r.l T4_9.l.l T5_1.l.l suffix8026 = some suffix8027 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_1.l.l.v) T1_7.l.l T2_10.r.r T3_7.r.l T4_9.l.l T5_1.l.l ([6609227289979658] ++ tail) = some tail from by
      intro tail
      rfl) suffix8027
  | decide +kernel

theorem ok_root_7_9_1_b12_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_1.l.r.v) T1_7.l.l T2_10.r.r T3_7.r.l T4_9.l.l T5_1.l.r suffix8027 = some suffix8049 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_1.l.r.v) T1_7.l.l T2_10.r.r T3_7.r.l T4_9.l.l T5_1.l.r ([0, 21, 523, 21, 735, 523, 21, 21, 735, 523, 523, 21, 6433875835639314, 523, 523, 21, 7207570375833842, 523, 523, 523, 523, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix8049
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay07_10
