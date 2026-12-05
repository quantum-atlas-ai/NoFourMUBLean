import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell03_04.Part000

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay03_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_2_0_8 : run_root_2_0 T5_8 suffix615 = some suffix617 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_8 ([0, 4608731174350585934] ++ tail) = some tail from by
      intro tail
      rfl) suffix617
  | decide +kernel

theorem ok_root_2_0_9 : run_root_2_0 T5_9 suffix617 = some suffix617 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix617
  | decide +kernel

theorem ok_root_2_0_10 : run_root_2_0 T5_10 suffix617 = some suffix617 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix617
  | decide +kernel

theorem ok_root_2_0_11 : run_root_2_0 T5_11 suffix617 = some suffix617 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix617
  | decide +kernel

theorem ok_root_2_0 : run_root_2 T4_0 suffix73 = some suffix617 := by
  have h12 : allH [] run_root_2_0 suffix617 = some suffix617 := rfl
  have h11 := prepend (f := run_root_2_0) ok_root_2_0_11 h12
  have h10 := prepend (f := run_root_2_0) ok_root_2_0_10 h11
  have h9 := prepend (f := run_root_2_0) ok_root_2_0_9 h10
  have h8 := prepend (f := run_root_2_0) ok_root_2_0_8 h9
  have h7 := prepend (f := run_root_2_0) ok_root_2_0_7 h8
  have h6 := prepend (f := run_root_2_0) ok_root_2_0_6 h7
  have h5 := prepend (f := run_root_2_0) ok_root_2_0_5 h6
  have h4 := prepend (f := run_root_2_0) ok_root_2_0_4 h5
  have h3 := prepend (f := run_root_2_0) ok_root_2_0_3 h4
  have h2 := prepend (f := run_root_2_0) ok_root_2_0_2 h3
  have h1 := prepend (f := run_root_2_0) ok_root_2_0_1 h2
  have h0 := prepend (f := run_root_2_0) ok_root_2_0_0 h1
  exact h0

theorem ok_root_2_1 : run_root_2 T4_1 suffix617 = some suffix619 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_1 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix619
  | decide +kernel

theorem ok_root_2_2 : run_root_2 T4_2 suffix619 = some suffix619 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix619
  | decide +kernel

theorem ok_root_2_3 : run_root_2 T4_3 suffix619 = some suffix619 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix619
  | decide +kernel

theorem ok_root_2_4 : run_root_2 T4_4 suffix619 = some suffix621 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_4 ([0, 1738394300626595582] ++ tail) = some tail from by
      intro tail
      rfl) suffix621
  | decide +kernel

theorem ok_root_2_5 : run_root_2 T4_5 suffix621 = some suffix638 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_5 ([0, 6730285851749210, 581664242620075710, 131977592770416638, 6123733532961682, 0, 6608050306452426, 21, 6264753629375750, 6564490471610954, 21, 4940212781497894, 5956632910458398, 0, 6916110912187510, 6792810118991694, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix638
  | decide +kernel

theorem ok_root_2_6 : run_root_2 T4_6 suffix638 = some suffix644 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_6 ([0, 6687155500755338, 21, 6616975273749218, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix644
  | decide +kernel

theorem ok_root_2_7 : run_root_2 T4_7 suffix644 = some suffix647 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_7 ([0, 8133940282804130, 8995051245049474] ++ tail) = some tail from by
      intro tail
      rfl) suffix647
  | decide +kernel

theorem ok_root_2_8 : run_root_2 T4_8 suffix647 = some suffix649 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_8 ([954760965976740798, 1400617183489397158] ++ tail) = some tail from by
      intro tail
      rfl) suffix649
  | decide +kernel

theorem ok_root_2_9 : run_root_2 T4_9 suffix649 = some suffix651 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_9 ([2562336072456323078, 2696801616826859526] ++ tail) = some tail from by
      intro tail
      rfl) suffix651
  | decide +kernel

theorem ok_root_2_10 : run_root_2 T4_10 suffix651 = some suffix668 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_10 ([287613925921397738, 0, 17, 306243203414067762, 0, 0, 17, 2931515017606627334, 1161927072267429346, 2535014579557117958, 17, 1, 2229279798257746878, 3066025670907158534, 1841971229912130254, 2858711180911542278, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix668
  | decide +kernel

noncomputable def run_root_2_11 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_4.v).add T3_2.v).add T4_11.v).add v.v) T1_3 T2_4 T3_2 T4_11 v

theorem ok_root_2_11_0 : run_root_2_11 T5_0 suffix668 = some suffix668 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_11 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix668
  | decide +kernel

theorem ok_root_2_11_1 : run_root_2_11 T5_1 suffix668 = some suffix668 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_11 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix668
  | decide +kernel

theorem ok_root_2_11_2 : run_root_2_11 T5_2 suffix668 = some suffix669 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_11 T5_2 ([2317685591264488378] ++ tail) = some tail from by
      intro tail
      rfl) suffix669
  | decide +kernel

theorem ok_root_2_11_3 : run_root_2_11 T5_3 suffix669 = some suffix670 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_11 T5_3 ([927019922171633142] ++ tail) = some tail from by
      intro tail
      rfl) suffix670
  | decide +kernel

theorem ok_root_2_11_4 : run_root_2_11 T5_4 suffix670 = some suffix671 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_11 T5_4 ([1079833872318864050] ++ tail) = some tail from by
      intro tail
      rfl) suffix671
  | decide +kernel

theorem ok_root_2_11_5 : run_root_2_11 T5_5 suffix671 = some suffix677 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_11 T5_5 ([0, 882703493121776586, 8873859009883174, 35605542923672982, 8856061235698538, 432344693599419354] ++ tail) = some tail from by
      intro tail
      rfl) suffix677
  | decide +kernel

theorem ok_root_2_11_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_2.l.v).add T4_11.l.v).add T5_6.l.v) T1_3.l T2_4.l T3_2.l T4_11.l T5_6.l suffix678 = some suffix698 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_2.l.v).add T4_11.l.v).add T5_6.l.v) T1_3.l T2_4.l T3_2.l T4_11.l T5_6.l ([0, 17, 5, 17, 17, 5, 0, 1223, 1223, 1223, 1223, 1223, 1223, 1223, 1223, 1223, 17, 17, 17, 2855047381362152870] ++ tail) = some tail from by
      intro tail
      rfl) suffix698
  | decide +kernel

theorem ok_root_2_11_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_2.l.v).add T4_11.l.v).add T5_6.r.v) T1_3.l T2_4.l T3_2.l T4_11.l T5_6.r suffix698 = some suffix770 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_2.l.v).add T4_11.l.v).add T5_6.r.v) T1_3.l T2_4.l T3_2.l T4_11.l T5_6.r ([0, 17, 2706043259239917178, 3547657837668729590, 2958862457207345978, 3264191283629920262, 0, 1223, 1223, 1223, 1223, 1223, 1223, 1223, 191, 1223, 1223, 1223, 1223, 1223, 1223, 1223, 1223, 1223, 1223, 1223, 1223, 1223, 1223, 1223, 1223, 0, 1223, 1223, 1223, 191, 191, 191, 191, 1223, 1223, 1223, 1223, 1223, 1223, 1223, 1223, 1223, 191, 1223, 1223, 1223, 17, 17, 2976232848314868270, 3521001278199837978, 3575856052602577406, 3529336927724314630, 0, 1223, 1223, 1223, 1223, 1223, 1223, 0, 1223, 1223, 1223, 1223, 2409421607666369610, 3583972713710395398] ++ tail) = some tail from by
      intro tail
      rfl) suffix770
  | decide +kernel

theorem ok_root_2_11_6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_2.l.v).add T4_11.r.v).add T5_6.l.v) T1_3.l T2_4.l T3_2.l T4_11.r T5_6.l suffix770 = some suffix772 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_2.l.v).add T4_11.r.v).add T5_6.l.v) T1_3.l T2_4.l T3_2.l T4_11.r T5_6.l ([0, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix772
  | decide +kernel

theorem ok_root_2_11_6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_2.l.v).add T4_11.r.v).add T5_6.r.v) T1_3.l T2_4.l T3_2.l T4_11.r T5_6.r suffix772 = some suffix851 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_2.l.v).add T4_11.r.v).add T5_6.r.v) T1_3.l T2_4.l T3_2.l T4_11.r T5_6.r ([0, 5, 3664373196424160626, 0, 1223, 1223, 1223, 1223, 191, 1223, 1223, 1223, 1223, 1223, 1223, 1223, 1223, 1223, 1223, 1223, 1223, 1223, 1223, 1223, 0, 1223, 1223, 1223, 1223, 191, 191, 191, 191, 1223, 1223, 1223, 1223, 1223, 1223, 1223, 1223, 191, 191, 1223, 191, 1223, 1223, 1223, 1223, 2560658302996323162, 3744857860270880642, 2039783193473693858, 3056919409988543626, 3218692755283736290, 0, 1223, 1223, 1223, 1223, 1223, 1223, 0, 1223, 1223, 1223, 1223, 1223, 1223, 1223, 1223, 1223, 1223, 1223, 1223, 5, 4491251282857768714, 5, 3997753918243611254, 3960925261067122274] ++ tail) = some tail from by
      intro tail
      rfl) suffix851
  | decide +kernel

theorem ok_root_2_11_6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_2.r.v).add T4_11.l.v).add T5_6.l.v) T1_3.l T2_4.l T3_2.r T4_11.l T5_6.l suffix851 = some suffix958 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_2.r.v).add T4_11.l.v).add T5_6.l.v) T1_3.l T2_4.l T3_2.r T4_11.l T5_6.l ([0, 17, 1981582286832096450, 8556624412716214, 0, 259, 259, 259, 259, 259, 259, 259, 259, 1223, 17, 259, 17, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 1223, 259, 259, 259, 259, 259, 8469074973985586, 8856154045122922, 8284314460458046, 0, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 17, 17, 17, 17, 8424768816442330, 1206963447834793190, 17, 2463468017884767178, 8592203795508582, 0, 259, 259, 259, 259, 259, 259, 259, 259, 259, 548945465235662898, 8249516429659310, 0, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 17, 2121194086496363618, 17, 8460245120224270, 1630302538337817574] ++ tail) = some tail from by
      intro tail
      rfl) suffix958
  | decide +kernel

theorem ok_root_2_11_6_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.l.l.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.l T3_2.r.l T4_11.l.l T5_6.r.l suffix959 = some suffix960 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.l.l.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.l T3_2.r.l T4_11.l.l T5_6.r.l ([2567049843153081014] ++ tail) = some tail from by
      intro tail
      rfl) suffix960
  | decide +kernel

theorem ok_root_2_11_6_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.l.l.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.l T3_2.r.l T4_11.l.l T5_6.r.r suffix960 = some suffix961 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.l.l.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.l T3_2.r.l T4_11.l.l T5_6.r.r ([2939906438693498886] ++ tail) = some tail from by
      intro tail
      rfl) suffix961
  | decide +kernel

theorem ok_root_2_11_6_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.l.r.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.l T3_2.r.l T4_11.l.r T5_6.r.l suffix961 = some suffix994 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.l.r.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.l T3_2.r.l T4_11.l.r T5_6.r.l ([0, 1223, 191, 259, 191, 259, 191, 259, 191, 1223, 1223, 1223, 1223, 1223, 1223, 259, 259, 259, 1223, 259, 259, 259, 259, 259, 191, 1223, 1223, 259, 1223, 259, 1223, 259, 259] ++ tail) = some tail from by
      intro tail
      rfl) suffix994
  | decide +kernel

theorem ok_root_2_11_6_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.l.r.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.l T3_2.r.l T4_11.l.r T5_6.r.r suffix994 = some suffix1027 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.l.r.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.l T3_2.r.l T4_11.l.r T5_6.r.r ([0, 191, 191, 191, 191, 191, 191, 191, 191, 1223, 1223, 191, 191, 1223, 1223, 191, 191, 1223, 191, 191, 191, 191, 191, 191, 191, 1223, 1223, 1223, 1223, 1223, 1223, 1223, 191] ++ tail) = some tail from by
      intro tail
      rfl) suffix1027
  | decide +kernel

theorem ok_root_2_11_6_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.l.l.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.l T3_2.r.r T4_11.l.l T5_6.r.l suffix1027 = some suffix1028 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.l.l.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.l T3_2.r.r T4_11.l.l T5_6.r.l ([945639854559655082] ++ tail) = some tail from by
      intro tail
      rfl) suffix1028
  | decide +kernel

theorem ok_root_2_11_6_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.l.l.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.l T3_2.r.r T4_11.l.l T5_6.r.r suffix1028 = some suffix1029 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.l.l.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.l T3_2.r.r T4_11.l.l T5_6.r.r ([2516709574711259142] ++ tail) = some tail from by
      intro tail
      rfl) suffix1029
  | decide +kernel

theorem ok_root_2_11_6_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.l.r.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.l T3_2.r.r T4_11.l.r T5_6.r.l suffix1029 = some suffix1062 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.l.r.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.l T3_2.r.r T4_11.l.r T5_6.r.l ([0, 259, 259, 259, 191, 259, 259, 259, 259, 259, 17, 259, 259, 259, 522415486692971922, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259] ++ tail) = some tail from by
      intro tail
      rfl) suffix1062
  | decide +kernel

theorem ok_root_2_11_6_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.l.r.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.l T3_2.r.r T4_11.l.r T5_6.r.r suffix1062 = some suffix1095 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.l.r.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.l T3_2.r.r T4_11.l.r T5_6.r.r ([0, 191, 191, 191, 191, 1715016364592198454, 191, 191, 191, 1976804483480416534, 1, 191, 191, 1670331697037570702, 1, 259, 191, 1223, 191, 191, 191, 2290962846059590182, 1, 191, 191, 1223, 1, 259, 191, 1, 1, 259, 3029473084953063430] ++ tail) = some tail from by
      intro tail
      rfl) suffix1095
  | decide +kernel

theorem ok_root_2_11_6_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.l.l.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.r T3_2.r.l T4_11.l.l T5_6.r.l suffix1095 = some suffix1096 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.l.l.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.r T3_2.r.l T4_11.l.l T5_6.r.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1096
  | decide +kernel

theorem ok_root_2_11_6_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.l.l.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.r T3_2.r.l T4_11.l.l T5_6.r.r suffix1096 = some suffix1097 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.l.l.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.r T3_2.r.l T4_11.l.l T5_6.r.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1097
  | decide +kernel

theorem ok_root_2_11_6_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.l.r.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.r T3_2.r.l T4_11.l.r T5_6.r.l suffix1097 = some suffix1114 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.l.r.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.r T3_2.r.l T4_11.l.r T5_6.r.l ([0, 1223, 1223, 1223, 17, 1223, 1223, 1223, 17, 1223, 1223, 1223, 1223, 1223, 259, 1223, 1223] ++ tail) = some tail from by
      intro tail
      rfl) suffix1114
  | decide +kernel

theorem ok_root_2_11_6_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.l.r.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.r T3_2.r.l T4_11.l.r T5_6.r.r suffix1114 = some suffix1115 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.l.r.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.r T3_2.r.l T4_11.l.r T5_6.r.r ([2787477668129484806] ++ tail) = some tail from by
      intro tail
      rfl) suffix1115
  | decide +kernel

theorem ok_root_2_11_6_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.l.l.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.r T3_2.r.r T4_11.l.l T5_6.r.l suffix1115 = some suffix1116 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.l.l.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.r T3_2.r.r T4_11.l.l T5_6.r.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1116
  | decide +kernel

theorem ok_root_2_11_6_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.l.l.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.r T3_2.r.r T4_11.l.l T5_6.r.r suffix1116 = some suffix1117 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.l.l.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.r T3_2.r.r T4_11.l.l T5_6.r.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1117
  | decide +kernel

theorem ok_root_2_11_6_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.l.r.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.r T3_2.r.r T4_11.l.r T5_6.r.l suffix1117 = some suffix1142 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.l.r.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.r T3_2.r.r T4_11.l.r T5_6.r.l ([0, 17, 17, 259, 17, 17, 17, 259, 259, 17, 17, 17, 17, 17, 17, 259, 259, 17, 17, 259, 259, 17, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1142
  | decide +kernel

theorem ok_root_2_11_6_b5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.l.r.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.r T3_2.r.r T4_11.l.r T5_6.r.r suffix1142 = some suffix1143 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.l.r.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.r T3_2.r.r T4_11.l.r T5_6.r.r ([2238065832929841158] ++ tail) = some tail from by
      intro tail
      rfl) suffix1143
  | decide +kernel

theorem ok_root_2_11_6_b5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.l.l.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.l T3_2.r.l T4_11.l.l T5_6.r.l suffix1143 = some suffix1144 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.l.l.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.l T3_2.r.l T4_11.l.l T5_6.r.l ([2319087769952464902] ++ tail) = some tail from by
      intro tail
      rfl) suffix1144
  | decide +kernel

theorem ok_root_2_11_6_b5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.l.l.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.l T3_2.r.l T4_11.l.l T5_6.r.r suffix1144 = some suffix1145 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.l.l.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.l T3_2.r.l T4_11.l.l T5_6.r.r ([3308564415371145222] ++ tail) = some tail from by
      intro tail
      rfl) suffix1145
  | decide +kernel

theorem ok_root_2_11_6_b5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.l.r.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.l T3_2.r.l T4_11.l.r T5_6.r.l suffix1145 = some suffix1174 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.l.r.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.l T3_2.r.l T4_11.l.r T5_6.r.l ([0, 1223, 1223, 259, 259, 259, 259, 259, 259, 1223, 1223, 259, 1223, 259, 1223, 259, 259, 1223, 259, 1223, 259, 1223, 259, 259, 1223, 1223, 1223, 259, 259] ++ tail) = some tail from by
      intro tail
      rfl) suffix1174
  | decide +kernel

theorem ok_root_2_11_6_b5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.l.r.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.l T3_2.r.l T4_11.l.r T5_6.r.r suffix1174 = some suffix1198 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.l.r.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.l T3_2.r.l T4_11.l.r T5_6.r.r ([0, 1223, 1223, 1223, 1223, 1223, 1223, 259, 191, 1223, 1223, 1223, 1223, 1223, 259, 1223, 1223, 1223, 1223, 259, 1223, 1223, 1223, 1223] ++ tail) = some tail from by
      intro tail
      rfl) suffix1198
  | decide +kernel

theorem ok_root_2_11_6_b5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.l.l.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.l T3_2.r.r T4_11.l.l T5_6.r.l suffix1198 = some suffix1199 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.l.l.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.l T3_2.r.r T4_11.l.l T5_6.r.l ([1823129762218447598] ++ tail) = some tail from by
      intro tail
      rfl) suffix1199
  | decide +kernel

theorem ok_root_2_11_6_b5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.l.l.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.l T3_2.r.r T4_11.l.l T5_6.r.r suffix1199 = some suffix1200 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.l.l.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.l T3_2.r.r T4_11.l.l T5_6.r.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1200
  | decide +kernel

theorem ok_root_2_11_6_b5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.l.r.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.l T3_2.r.r T4_11.l.r T5_6.r.l suffix1200 = some suffix1227 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.l.r.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.l T3_2.r.r T4_11.l.r T5_6.r.l ([0, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259] ++ tail) = some tail from by
      intro tail
      rfl) suffix1227
  | decide +kernel

theorem ok_root_2_11_6_b5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.l.r.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.l T3_2.r.r T4_11.l.r T5_6.r.r suffix1227 = some suffix1250 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.l.r.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.l T3_2.r.r T4_11.l.r T5_6.r.r ([0, 1223, 1, 259, 191, 259, 259, 259, 1223, 1, 259, 1223, 1, 259, 259, 259, 1223, 259, 259, 259, 1223, 259, 259] ++ tail) = some tail from by
      intro tail
      rfl) suffix1250
  | decide +kernel

theorem ok_root_2_11_6_b5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.l.l.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.r T3_2.r.l T4_11.l.l T5_6.r.l suffix1250 = some suffix1251 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.l.l.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.r T3_2.r.l T4_11.l.l T5_6.r.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1251
  | decide +kernel

theorem ok_root_2_11_6_b5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.l.l.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.r T3_2.r.l T4_11.l.l T5_6.r.r suffix1251 = some suffix1251 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.l.l.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.r T3_2.r.l T4_11.l.l T5_6.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1251
  | decide +kernel

theorem ok_root_2_11_6_b5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.l.r.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.r T3_2.r.l T4_11.l.r T5_6.r.l suffix1251 = some suffix1261 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.l.r.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.r T3_2.r.l T4_11.l.r T5_6.r.l ([0, 1223, 1223, 1223, 1223, 259, 259, 1223, 259, 1223] ++ tail) = some tail from by
      intro tail
      rfl) suffix1261
  | decide +kernel

theorem ok_root_2_11_6_b5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.l.r.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.r T3_2.r.l T4_11.l.r T5_6.r.r suffix1261 = some suffix1266 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.l.r.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.r T3_2.r.l T4_11.l.r T5_6.r.r ([0, 1223, 1223, 1223, 1223] ++ tail) = some tail from by
      intro tail
      rfl) suffix1266
  | decide +kernel

theorem ok_root_2_11_6_b5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.l.l.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.r T3_2.r.r T4_11.l.l T5_6.r.l suffix1266 = some suffix1267 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.l.l.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.r T3_2.r.r T4_11.l.l T5_6.r.l ([1418632010510537078] ++ tail) = some tail from by
      intro tail
      rfl) suffix1267
  | decide +kernel

theorem ok_root_2_11_6_b5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.l.l.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.r T3_2.r.r T4_11.l.l T5_6.r.r suffix1267 = some suffix1267 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.l.l.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.r T3_2.r.r T4_11.l.l T5_6.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1267
  | decide +kernel

theorem ok_root_2_11_6_b5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.l.r.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.r T3_2.r.r T4_11.l.r T5_6.r.l suffix1267 = some suffix1286 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.l.r.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.r T3_2.r.r T4_11.l.r T5_6.r.l ([0, 17, 17, 259, 259, 259, 1, 259, 259, 17, 17, 259, 259, 259, 259, 259, 259, 17, 259] ++ tail) = some tail from by
      intro tail
      rfl) suffix1286
  | decide +kernel

theorem ok_root_2_11_6_b5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.l.r.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.r T3_2.r.r T4_11.l.r T5_6.r.r suffix1286 = some suffix1300 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.l.r.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.r T3_2.r.r T4_11.l.r T5_6.r.r ([0, 1, 259, 1223, 259, 1, 1223, 1223, 1, 259, 1223, 259, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1300
  | decide +kernel

theorem ok_root_2_11_6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_2.r.v).add T4_11.l.v).add T5_6.r.v) T1_3.l T2_4.l T3_2.r T4_11.l T5_6.r suffix958 = some suffix1300 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_4.l T3_2.r T4_11.l T5_6.r suffix959 = some suffix1300
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1143)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1095)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1027)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix961)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix960)
            · exact ok_root_2_11_6_b5_b0
            · exact ok_root_2_11_6_b5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix994)
            · exact ok_root_2_11_6_b5_b2
            · exact ok_root_2_11_6_b5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1029)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1028)
            · exact ok_root_2_11_6_b5_b4
            · exact ok_root_2_11_6_b5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1062)
            · exact ok_root_2_11_6_b5_b6
            · exact ok_root_2_11_6_b5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1115)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1097)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1096)
            · exact ok_root_2_11_6_b5_b8
            · exact ok_root_2_11_6_b5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1114)
            · exact ok_root_2_11_6_b5_b10
            · exact ok_root_2_11_6_b5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1117)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1116)
            · exact ok_root_2_11_6_b5_b12
            · exact ok_root_2_11_6_b5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1142)
            · exact ok_root_2_11_6_b5_b14
            · exact ok_root_2_11_6_b5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1250)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1198)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1145)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1144)
            · exact ok_root_2_11_6_b5_b16
            · exact ok_root_2_11_6_b5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1174)
            · exact ok_root_2_11_6_b5_b18
            · exact ok_root_2_11_6_b5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1200)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1199)
            · exact ok_root_2_11_6_b5_b20
            · exact ok_root_2_11_6_b5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1227)
            · exact ok_root_2_11_6_b5_b22
            · exact ok_root_2_11_6_b5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1266)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1251)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1251)
            · exact ok_root_2_11_6_b5_b24
            · exact ok_root_2_11_6_b5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1261)
            · exact ok_root_2_11_6_b5_b26
            · exact ok_root_2_11_6_b5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1267)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1267)
            · exact ok_root_2_11_6_b5_b28
            · exact ok_root_2_11_6_b5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1286)
            · exact ok_root_2_11_6_b5_b30
            · exact ok_root_2_11_6_b5_b31

theorem ok_root_2_11_6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_2.r.v).add T4_11.r.v).add T5_6.l.v) T1_3.l T2_4.l T3_2.r T4_11.r T5_6.l suffix1300 = some suffix1422 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_2.r.v).add T4_11.r.v).add T5_6.l.v) T1_3.l T2_4.l T3_2.r T4_11.r T5_6.l ([0, 5, 0, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 971328520682741374, 8108435935022422, 0, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 7915042599870134, 7857842309111662, 81061926864231734, 5, 8275278519766238, 8503719257238622, 8257523719773782, 0, 259, 259, 259, 259, 259, 259, 259, 259, 5, 7941812594343550, 0, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 1150611626299236038, 5, 5, 0, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 791053229596089926] ++ tail) = some tail from by
      intro tail
      rfl) suffix1422
  | decide +kernel

theorem ok_root_2_11_6_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.l T3_2.r.l T4_11.r.l T5_6.r.l suffix1423 = some suffix1456 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.l T3_2.r.l T4_11.r.l T5_6.r.l ([0, 259, 191, 259, 191, 259, 191, 259, 191, 259, 1223, 259, 1223, 259, 259, 259, 259, 259, 191, 259, 259, 259, 191, 259, 191, 259, 259, 259, 259, 259, 259, 259, 259] ++ tail) = some tail from by
      intro tail
      rfl) suffix1456
  | decide +kernel

theorem ok_root_2_11_6_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.l T3_2.r.l T4_11.r.l T5_6.r.r suffix1456 = some suffix1489 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.l T3_2.r.l T4_11.r.l T5_6.r.r ([0, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 1223, 191, 1223, 191, 191, 191, 191, 191] ++ tail) = some tail from by
      intro tail
      rfl) suffix1489
  | decide +kernel

theorem ok_root_2_11_6_b7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.l T3_2.r.l T4_11.r.r T5_6.r.l suffix1489 = some suffix1518 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.l T3_2.r.l T4_11.r.r T5_6.r.l ([0, 259, 1223, 5, 5, 259, 191, 259, 259, 5, 1223, 5, 259, 259, 259, 1561316363673279846, 259, 259, 5, 259, 259, 259, 259, 259, 5, 259, 259, 259, 259] ++ tail) = some tail from by
      intro tail
      rfl) suffix1518
  | decide +kernel

theorem ok_root_2_11_6_b7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.l T3_2.r.l T4_11.r.r T5_6.r.r suffix1518 = some suffix1551 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.l T3_2.r.l T4_11.r.r T5_6.r.r ([0, 191, 191, 2956578864345676434, 191, 191, 191, 191, 191, 1223, 191, 2776988534895376850, 3407351496131368650, 191, 191, 2461886120330590810, 191, 191, 191, 3545689021042661866, 4212080702130689794, 191, 191, 259, 191, 1223, 1223, 5, 3897487932680509082, 259, 191, 259, 4050425730906740218] ++ tail) = some tail from by
      intro tail
      rfl) suffix1551
  | decide +kernel

theorem ok_root_2_11_6_b7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.l T3_2.r.r T4_11.r.l T5_6.r.l suffix1551 = some suffix1584 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.l T3_2.r.r T4_11.r.l T5_6.r.l ([0, 259, 191, 259, 191, 259, 191, 259, 191, 259, 259, 259, 259, 259, 259, 259, 259, 259, 191, 259, 191, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259] ++ tail) = some tail from by
      intro tail
      rfl) suffix1584
  | decide +kernel

theorem ok_root_2_11_6_b7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.l T3_2.r.r T4_11.r.l T5_6.r.r suffix1584 = some suffix1617 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.l T3_2.r.r T4_11.r.l T5_6.r.r ([0, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 259, 191, 191, 191] ++ tail) = some tail from by
      intro tail
      rfl) suffix1617
  | decide +kernel

theorem ok_root_2_11_6_b7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.l T3_2.r.r T4_11.r.r T5_6.r.l suffix1617 = some suffix1650 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.l T3_2.r.r T4_11.r.r T5_6.r.l ([0, 259, 191, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259] ++ tail) = some tail from by
      intro tail
      rfl) suffix1650
  | decide +kernel

theorem ok_root_2_11_6_b7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.l T3_2.r.r T4_11.r.r T5_6.r.r suffix1650 = some suffix1683 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.l T3_2.r.r T4_11.r.r T5_6.r.r ([0, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 259, 191, 191, 191, 259, 191, 191, 191, 191, 191, 191, 191, 259, 191, 191, 191, 259, 191, 259, 191, 259, 191] ++ tail) = some tail from by
      intro tail
      rfl) suffix1683
  | decide +kernel

theorem ok_root_2_11_6_b7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.r T3_2.r.l T4_11.r.l T5_6.r.l suffix1683 = some suffix1708 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.r T3_2.r.l T4_11.r.l T5_6.r.l ([0, 1223, 1223, 1223, 1223, 259, 1223, 259, 259, 17, 17, 17, 17, 1223, 1223, 1223, 1223, 259, 259, 259, 259, 17, 1223, 17, 1223] ++ tail) = some tail from by
      intro tail
      rfl) suffix1708
  | decide +kernel

theorem ok_root_2_11_6_b7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.r T3_2.r.l T4_11.r.l T5_6.r.r suffix1708 = some suffix1733 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.r T3_2.r.l T4_11.r.l T5_6.r.r ([0, 1223, 1223, 1223, 1223, 1223, 1223, 1223, 1223, 17, 17, 2021584076579931746, 2669759375314674730, 1223, 1223, 1223, 1223, 1223, 1223, 259, 1223, 1223, 1223, 1223, 1223] ++ tail) = some tail from by
      intro tail
      rfl) suffix1733
  | decide +kernel

theorem ok_root_2_11_6_b7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.r T3_2.r.l T4_11.r.r T5_6.r.l suffix1733 = some suffix1734 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.r T3_2.r.l T4_11.r.r T5_6.r.l ([1499000107691940886] ++ tail) = some tail from by
      intro tail
      rfl) suffix1734
  | decide +kernel

theorem ok_root_2_11_6_b7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.r T3_2.r.l T4_11.r.r T5_6.r.r suffix1734 = some suffix1759 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.r T3_2.r.l T4_11.r.r T5_6.r.r ([0, 2498411483836467146, 3038601546470999402, 2615280774194780498, 3110465626772293298, 2192412999662618570, 2948652699133838546, 707, 3038487197538141778, 2102420171776460722, 2714610653886154066, 2210286660884678922, 2795486331463583354, 1223, 1223, 5, 3636815269290997346, 259, 1223, 3010894429520533794, 3708802554714396098, 1223, 1223, 2768227359957571802, 3362508876339725786] ++ tail) = some tail from by
      intro tail
      rfl) suffix1759
  | decide +kernel

theorem ok_root_2_11_6_b7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.r T3_2.r.r T4_11.r.l T5_6.r.l suffix1759 = some suffix1792 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.r T3_2.r.r T4_11.r.l T5_6.r.l ([0, 259, 259, 259, 259, 259, 259, 259, 259, 17, 17, 17, 747593628131567986, 17, 17, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259] ++ tail) = some tail from by
      intro tail
      rfl) suffix1792
  | decide +kernel

theorem ok_root_2_11_6_b7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.r T3_2.r.r T4_11.r.l T5_6.r.r suffix1792 = some suffix1825 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.r T3_2.r.r T4_11.r.l T5_6.r.r ([0, 1616788209817179178, 2733328738987462726, 259, 191, 259, 2355202781062500358, 259, 707, 17, 17, 707, 2507867283052495734, 17, 1, 707, 707, 259, 1223, 259, 259, 259, 259, 259, 259, 1223, 1223, 259, 1223, 259, 1, 259, 259] ++ tail) = some tail from by
      intro tail
      rfl) suffix1825
  | decide +kernel

theorem ok_root_2_11_6_b7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.r T3_2.r.r T4_11.r.r T5_6.r.l suffix1825 = some suffix1858 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.r T3_2.r.r T4_11.r.r T5_6.r.l ([0, 259, 259, 259, 259, 259, 259, 259, 259, 8968517429808558, 707, 707, 707, 259, 259, 707, 707, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259] ++ tail) = some tail from by
      intro tail
      rfl) suffix1858
  | decide +kernel

theorem ok_root_2_11_6_b7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.r T3_2.r.r T4_11.r.r T5_6.r.r suffix1858 = some suffix1891 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.r T3_2.r.r T4_11.r.r T5_6.r.r ([0, 259, 707, 707, 707, 259, 707, 259, 707, 707, 707, 707, 707, 707, 707, 707, 707, 259, 259, 259, 259, 259, 259, 259, 259, 259, 707, 259, 707, 259, 259, 259, 259] ++ tail) = some tail from by
      intro tail
      rfl) suffix1891
  | decide +kernel

theorem ok_root_2_11_6_b7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.l T3_2.r.l T4_11.r.l T5_6.r.l suffix1891 = some suffix1922 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.l T3_2.r.l T4_11.r.l T5_6.r.l ([0, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259] ++ tail) = some tail from by
      intro tail
      rfl) suffix1922
  | decide +kernel

theorem ok_root_2_11_6_b7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.l T3_2.r.l T4_11.r.l T5_6.r.r suffix1922 = some suffix1955 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.l T3_2.r.l T4_11.r.l T5_6.r.r ([0, 1223, 191, 259, 191, 191, 191, 191, 191, 1223, 1223, 1223, 1223, 259, 1223, 259, 191, 1223, 1223, 1223, 1223, 259, 1223, 259, 259, 1223, 1223, 1223, 1223, 259, 1223, 259, 259] ++ tail) = some tail from by
      intro tail
      rfl) suffix1955
  | decide +kernel

theorem ok_root_2_11_6_b7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.l T3_2.r.l T4_11.r.r T5_6.r.l suffix1955 = some suffix1966 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.l T3_2.r.l T4_11.r.r T5_6.r.l ([0, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259] ++ tail) = some tail from by
      intro tail
      rfl) suffix1966
  | decide +kernel

theorem ok_root_2_11_6_b7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.l T3_2.r.l T4_11.r.r T5_6.r.r suffix1966 = some suffix1997 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.l T3_2.r.l T4_11.r.r T5_6.r.r ([0, 1223, 1223, 5, 4607681111643272922, 259, 191, 259, 4607479161970906730, 1223, 1223, 1223, 1223, 259, 259, 259, 1223, 1223, 1223, 5, 259, 259, 259, 4607198047486408314, 1223, 1223, 1223, 259, 259, 259, 259] ++ tail) = some tail from by
      intro tail
      rfl) suffix1997
  | decide +kernel

theorem ok_root_2_11_6_b7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.l T3_2.r.r T4_11.r.l T5_6.r.l suffix1997 = some suffix2030 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.l T3_2.r.r T4_11.r.l T5_6.r.l ([0, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259] ++ tail) = some tail from by
      intro tail
      rfl) suffix2030
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay03_04
