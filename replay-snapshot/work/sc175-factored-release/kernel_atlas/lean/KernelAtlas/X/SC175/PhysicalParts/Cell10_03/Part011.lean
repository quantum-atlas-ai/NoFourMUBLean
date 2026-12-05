import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell10_03.Part010

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay10_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_4_2_5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_4.r.v).add T4_2.l.v).add T5_5.r.v) T1_10.r T2_3.r T3_4.r T4_2.l T5_5.r suffix14526 = some suffix14659 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_4.r.v).add T4_2.l.v).add T5_5.r.v) T1_10.r T2_3.r T3_4.r T4_2.l T5_5.r ([0, 0, 903, 903, 903, 27, 903, 903, 903, 903, 903, 903, 27, 903, 2243767832686325766, 2549906762848198662, 2648757221922467846, 0, 903, 903, 903, 903, 903, 903, 903, 903, 903, 27, 903, 903, 903, 903, 903, 903, 1, 3667942409989255218, 1, 3126455038062034950, 0, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 1104278224625266694, 2320847066625995966, 2315288496751996934, 2450088579468431366, 0, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 2361129086017933318, 0, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 2496039094026702854, 2928147018090864646, 1, 3035978271002886150, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix14659
  | decide +kernel

theorem ok_root_4_2_5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_4.r.v).add T4_2.r.v).add T5_5.l.v) T1_10.r T2_3.r T3_4.r T4_2.r T5_5.l suffix14659 = some suffix14676 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_4.r.v).add T4_2.r.v).add T5_5.l.v) T1_10.r T2_3.r T3_4.r T4_2.r T5_5.l ([0, 4607782026928387706, 3332978548464537606, 3589375538443813286, 3224628352819171334, 4608626186152515134, 4184720926428717062, 4174992577200103566, 3643902484728700934, 3607388914617226346, 3004980144923211458, 3287634131490194262, 2936353729956327918, 4544453330518836126, 3874332511211353502, 3832674767356904054, 3508451182285521134] ++ tail) = some tail from by
      intro tail
      rfl) suffix14676
  | decide +kernel

theorem ok_root_4_2_5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_4.r.v).add T4_2.r.v).add T5_5.r.v) T1_10.r T2_3.r T3_4.r T4_2.r T5_5.r suffix14676 = some suffix14680 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_4.r.v).add T4_2.r.v).add T5_5.r.v) T1_10.r T2_3.r T3_4.r T4_2.r T5_5.r ([0, 3360927910695239686, 3207088230293139462, 3143844699671887878] ++ tail) = some tail from by
      intro tail
      rfl) suffix14680
  | decide +kernel

theorem ok_root_4_2_5 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_3.v).add T3_4.v).add T4_2.v).add T5_5.v) T1_10 T2_3 T3_4 T4_2 T5_5 suffix12570 = some suffix14680 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_10 T2_3 T3_4 T4_2 T5_5 suffix12571 = some suffix14680
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12913)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12676)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12641)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12640)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12639)
            · exact ok_root_4_2_5_b0
            · exact ok_root_4_2_5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12641)
            · exact ok_root_4_2_5_b2
            · exact ok_root_4_2_5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12675)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12675)
            · exact ok_root_4_2_5_b4
            · exact ok_root_4_2_5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12676)
            · exact ok_root_4_2_5_b6
            · exact ok_root_4_2_5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12811)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12809)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12803)
            · exact ok_root_4_2_5_b8
            · exact ok_root_4_2_5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12810)
            · exact ok_root_4_2_5_b10
            · exact ok_root_4_2_5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12911)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12907)
            · exact ok_root_4_2_5_b12
            · exact ok_root_4_2_5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12912)
            · exact ok_root_4_2_5_b14
            · exact ok_root_4_2_5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13319)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13130)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13129)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13126)
            · exact ok_root_4_2_5_b16
            · exact ok_root_4_2_5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13130)
            · exact ok_root_4_2_5_b18
            · exact ok_root_4_2_5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13318)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13314)
            · exact ok_root_4_2_5_b20
            · exact ok_root_4_2_5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13319)
            · exact ok_root_4_2_5_b22
            · exact ok_root_4_2_5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14022)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14015)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13896)
            · exact ok_root_4_2_5_b24
            · exact ok_root_4_2_5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14020)
            · exact ok_root_4_2_5_b26
            · exact ok_root_4_2_5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14659)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14526)
            · exact ok_root_4_2_5_b28
            · exact ok_root_4_2_5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14676)
            · exact ok_root_4_2_5_b30
            · exact ok_root_4_2_5_b31

theorem ok_root_4_2_6 : run_root_4_2 T5_6 suffix14680 = some suffix14683 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_2 T5_6 ([0, 1832119060653928478, 2497028627979333638] ++ tail) = some tail from by
      intro tail
      rfl) suffix14683
  | decide +kernel

theorem ok_root_4_2_7 : run_root_4_2 T5_7 suffix14683 = some suffix14683 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_2 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14683
  | decide +kernel

theorem ok_root_4_2_8 : run_root_4_2 T5_8 suffix14683 = some suffix14683 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_2 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14683
  | decide +kernel

theorem ok_root_4_2_9 : run_root_4_2 T5_9 suffix14683 = some suffix14683 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_2 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14683
  | decide +kernel

theorem ok_root_4_2_10 : run_root_4_2 T5_10 suffix14683 = some suffix14683 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_2 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14683
  | decide +kernel

theorem ok_root_4_2_11 : run_root_4_2 T5_11 suffix14683 = some suffix14683 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_2 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14683
  | decide +kernel

theorem ok_root_4_2 : run_root_4 T4_2 suffix11607 = some suffix14683 := by
  have h12 : allH [] run_root_4_2 suffix14683 = some suffix14683 := rfl
  have h11 := prepend (f := run_root_4_2) ok_root_4_2_11 h12
  have h10 := prepend (f := run_root_4_2) ok_root_4_2_10 h11
  have h9 := prepend (f := run_root_4_2) ok_root_4_2_9 h10
  have h8 := prepend (f := run_root_4_2) ok_root_4_2_8 h9
  have h7 := prepend (f := run_root_4_2) ok_root_4_2_7 h8
  have h6 := prepend (f := run_root_4_2) ok_root_4_2_6 h7
  have h5 := prepend (f := run_root_4_2) ok_root_4_2_5 h6
  have h4 := prepend (f := run_root_4_2) ok_root_4_2_4 h5
  have h3 := prepend (f := run_root_4_2) ok_root_4_2_3 h4
  have h2 := prepend (f := run_root_4_2) ok_root_4_2_2 h3
  have h1 := prepend (f := run_root_4_2) ok_root_4_2_1 h2
  have h0 := prepend (f := run_root_4_2) ok_root_4_2_0 h1
  exact h0

theorem ok_root_4_3 : run_root_4 T4_3 suffix14683 = some suffix14685 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_3 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix14685
  | decide +kernel

theorem ok_root_4_4 : run_root_4 T4_4 suffix14685 = some suffix14685 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14685
  | decide +kernel

theorem ok_root_4_5 : run_root_4 T4_5 suffix14685 = some suffix14685 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14685
  | decide +kernel

theorem ok_root_4_6 : run_root_4 T4_6 suffix14685 = some suffix14685 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14685
  | decide +kernel

theorem ok_root_4_7 : run_root_4 T4_7 suffix14685 = some suffix14685 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14685
  | decide +kernel

theorem ok_root_4_8 : run_root_4 T4_8 suffix14685 = some suffix14685 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14685
  | decide +kernel

theorem ok_root_4_9 : run_root_4 T4_9 suffix14685 = some suffix14685 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14685
  | decide +kernel

theorem ok_root_4_10 : run_root_4 T4_10 suffix14685 = some suffix14689 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_10 ([13, 2389854501476108706, 1327357426622842970, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix14689
  | decide +kernel

theorem ok_root_4_11 : run_root_4 T4_11 suffix14689 = some suffix14695 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_11 ([2948292059913771666, 2200731547986827738, 656512383878961338, 0, 0, 3806170612895988098] ++ tail) = some tail from by
      intro tail
      rfl) suffix14695
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix709 = some suffix14695 := by
  have h12 : allH [] run_root_4 suffix14695 = some suffix14695 := rfl
  have h11 := prepend (f := run_root_4) ok_root_4_11 h12
  have h10 := prepend (f := run_root_4) ok_root_4_10 h11
  have h9 := prepend (f := run_root_4) ok_root_4_9 h10
  have h8 := prepend (f := run_root_4) ok_root_4_8 h9
  have h7 := prepend (f := run_root_4) ok_root_4_7 h8
  have h6 := prepend (f := run_root_4) ok_root_4_6 h7
  have h5 := prepend (f := run_root_4) ok_root_4_5 h6
  have h4 := prepend (f := run_root_4) ok_root_4_4 h5
  have h3 := prepend (f := run_root_4) ok_root_4_3 h4
  have h2 := prepend (f := run_root_4) ok_root_4_2 h3
  have h1 := prepend (f := run_root_4) ok_root_4_1 h2
  have h0 := prepend (f := run_root_4) ok_root_4_0 h1
  exact h0

theorem ok_root_5 : run_root T3_5 suffix14695 = some suffix14744 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([5, 0, 2830022696975201262, 3143519361969297050, 2972382327775213722, 0, 3994700492480340214, 4283994895172247558, 2972902269807624942, 3152526743737566242, 3761994904336069118, 4013100948982055326, 0, 3397396890355171334, 2045706095471304710, 2648141495847268358, 2884065595133927430, 3207678066548064262, 2730863930953711622, 0, 3679448062757340078, 17, 4490210268015673350, 4327966125639426486, 3143519320708605314, 17, 3796540914959663918, 3652425657778685058, 0, 3616617776588644358, 3644610990238597126, 3932502647955496966, 2927346744980173574, 17, 3562705818601086982, 3036642426861043718, 3751505038794658078, 3378498106838536198, 0, 0, 4608644873165263662, 4609278175014068430, 0, 3209316249238698474, 2407932169256180034, 2290796618091032582, 2929163894834205614, 0, 3296641209156478938] ++ tail) = some tail from by
      intro tail
      rfl) suffix14744
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix14744 = some suffix14754 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([2513517393020449614, 2747202835974534842, 4192858634464256478, 4607233720601796646, 4032342795387379718, 4050779337491259398, 4609973383263584310, 4610114146437579006, 2307192483768956266, 2828267912927892738] ++ tail) = some tail from by
      intro tail
      rfl) suffix14754
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix14754 = some suffix14767 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([3388873432612888582, 3483624955045044230, 3727259207404609542, 3647104181286626030, 3354379310838006678, 2067148713016168606, 2364272982323687430, 2364387674526126494, 1985294002524323846, 1580436511989358598, 8812399019872278, 0, 3000000975120033994] ++ tail) = some tail from by
      intro tail
      rfl) suffix14767
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix14767 = some suffix14798 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([0, 0, 3350685624939551602, 3135128839894604546, 3432445562580900650, 0, 2948843662616807090, 2759547945474904070, 2129479532912316422, 1503667265361408854, 2841045692313016210, 1868991225898365374, 2012922090695808082, 1364526357081102090, 1525924233194347018, 1450154903881974858, 0, 0, 1292284991370637318, 0, 7886297342573106, 0, 918196613123407878, 288176166982201350, 8284418840626250, 0, 8389816399107538, 5652026012110514, 7529584214698674, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix14798
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix14798 = some suffix14817 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([0, 0, 3010324825282451970, 1957880978453385222, 1107285700249554950, 0, 1724022688445363086, 1616279653373179090, 305748264810969698, 0, 0, 0, 8978278961722506, 0, 8318511368812930, 21, 0, 21, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix14817
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix14817 = some suffix14824 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([1984964407209236922, 0, 0, 0, 0, 0, 7531760164105342] ++ tail) = some tail from by
      intro tail
      rfl) suffix14824
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix14824 = some suffix14833 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([1088748098567543982, 873696380110076698, 8248667716348378, 2327531685823912794, 936745564216228818, 0, 7672360801503042, 0, 8319319691837366] ++ tail) = some tail from by
      intro tail
      rfl) suffix14833
  | decide +kernel

theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_10.v).add T2_3.v) T1_10 T2_3 L3 L4 L5 suffix0 = some suffix14833 := by
  have h12 : allH [] run_root suffix14833 = some suffix14833 := rfl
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

end NoFourMUBs.KernelAtlas.X.SC175.Replay10_03
