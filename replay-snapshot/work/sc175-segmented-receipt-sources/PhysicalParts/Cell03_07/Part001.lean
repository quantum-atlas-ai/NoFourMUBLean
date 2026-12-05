import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell03_07.Part000

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay03_07
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_2_0 : run_root_2 T4_0 suffix55 = some suffix669 := by
  have h12 : allH [] run_root_2_0 suffix669 = some suffix669 := rfl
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

theorem ok_root_2_1 : run_root_2 T4_1 suffix669 = some suffix671 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_1 ([3490297161219984082, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix671
  | decide +kernel

theorem ok_root_2_2 : run_root_2 T4_2 suffix671 = some suffix671 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix671
  | decide +kernel

theorem ok_root_2_3 : run_root_2 T4_3 suffix671 = some suffix671 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix671
  | decide +kernel

theorem ok_root_2_4 : run_root_2 T4_4 suffix671 = some suffix671 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix671
  | decide +kernel

theorem ok_root_2_5 : run_root_2 T4_5 suffix671 = some suffix671 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix671
  | decide +kernel

theorem ok_root_2_6 : run_root_2 T4_6 suffix671 = some suffix671 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix671
  | decide +kernel

theorem ok_root_2_7 : run_root_2 T4_7 suffix671 = some suffix671 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix671
  | decide +kernel

theorem ok_root_2_8 : run_root_2 T4_8 suffix671 = some suffix671 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix671
  | decide +kernel

theorem ok_root_2_9 : run_root_2 T4_9 suffix671 = some suffix671 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix671
  | decide +kernel

theorem ok_root_2_10 : run_root_2 T4_10 suffix671 = some suffix708 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_10 ([0, 2147359411355815942, 1318420553164087974, 1732809610234716166, 0, 0, 2354331573848846342, 2471408138473705478, 0, 5, 5, 2524902596296134662, 2857140881494470662, 0, 1895087463235077146, 662972551969485790, 1976416139100680782, 703874701822259626, 370366510380455438, 1183844177954874490, 287267770900992574, 0, 608261338132641090, 955654424225641418, 4744263580862270, 5074528904115406, 0, 2219259747981086726, 6178275369787630, 0, 2470429180915872014, 248779266194404058, 3297222637363036166, 3296642515111036106, 0, 17, 2603088248790862034] ++ tail) = some tail from by
      intro tail
      rfl) suffix708
  | decide +kernel

noncomputable def run_root_2_11 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_7.v).add T3_2.v).add T4_11.v).add v.v) T1_3 T2_7 T3_2 T4_11 v

theorem ok_root_2_11_0 : run_root_2_11 T5_0 suffix708 = some suffix709 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_11 T5_0 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix709
  | decide +kernel

theorem ok_root_2_11_1 : run_root_2_11 T5_1 suffix709 = some suffix709 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_11 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix709
  | decide +kernel

theorem ok_root_2_11_2 : run_root_2_11 T5_2 suffix709 = some suffix709 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_11 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix709
  | decide +kernel

theorem ok_root_2_11_3 : run_root_2_11 T5_3 suffix709 = some suffix709 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_11 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix709
  | decide +kernel

theorem ok_root_2_11_4 : run_root_2_11 T5_4 suffix709 = some suffix709 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_11 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix709
  | decide +kernel

theorem ok_root_2_11_5 : run_root_2_11 T5_5 suffix709 = some suffix709 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_11 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix709
  | decide +kernel

theorem ok_root_2_11_6 : run_root_2_11 T5_6 suffix709 = some suffix709 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_11 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix709
  | decide +kernel

theorem ok_root_2_11_7 : run_root_2_11 T5_7 suffix709 = some suffix709 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_11 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix709
  | decide +kernel

theorem ok_root_2_11_8 : run_root_2_11 T5_8 suffix709 = some suffix709 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_11 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix709
  | decide +kernel

theorem ok_root_2_11_9 : run_root_2_11 T5_9 suffix709 = some suffix716 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_11 T5_9 ([0, 2408462636106650262, 1, 1814101835299447598, 2318434624291955930, 2021443923790815238, 2381977600360325366] ++ tail) = some tail from by
      intro tail
      rfl) suffix716
  | decide +kernel

theorem ok_root_2_11_10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.l.v).add T3_2.l.v).add T4_11.l.v).add T5_10.l.v) T1_3.l T2_7.l T3_2.l T4_11.l T5_10.l suffix717 = some suffix730 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.l.v).add T3_2.l.v).add T4_11.l.v).add T5_10.l.v) T1_3.l T2_7.l T3_2.l T4_11.l T5_10.l ([0, 2660664214774583438, 2750586673866002950, 2840860976477622390, 2345456221616546702, 2516377503203217862, 2471460254159471674, 2678375148489212718, 2426679344508318262, 2588729834825510918, 2507629788583093030, 2687677016663372198, 3416429552718614534] ++ tail) = some tail from by
      intro tail
      rfl) suffix730
  | decide +kernel

theorem ok_root_2_11_10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.l.v).add T3_2.l.v).add T4_11.l.v).add T5_10.r.v) T1_3.l T2_7.l T3_2.l T4_11.l T5_10.r suffix730 = some suffix800 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.l.v).add T3_2.l.v).add T4_11.l.v).add T5_10.r.v) T1_3.l T2_7.l T3_2.l T4_11.l T5_10.r ([0, 5, 5, 3371182175020691462, 4327965892839919982, 5, 3173349658805833734, 5, 1792957671976989950, 1842211909521110702, 2238443710935074158, 2265316559964366758, 0, 935, 935, 5, 935, 935, 5, 935, 5, 0, 935, 935, 935, 935, 5, 935, 2966874182810841094, 935, 935, 935, 935, 935, 935, 935, 935, 935, 3564837603166515206, 935, 3717950937049759750, 935, 3344442721912008710, 5, 3452537668837183494, 935, 0, 935, 935, 935, 935, 935, 935, 935, 935, 935, 935, 935, 935, 935, 935, 935, 935, 935, 935, 935, 935, 4607496513364058174, 3951101127674527750, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix800
  | decide +kernel

theorem ok_root_2_11_10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.l.v).add T3_2.l.v).add T4_11.r.v).add T5_10.l.v) T1_3.l T2_7.l T3_2.l T4_11.r T5_10.l suffix800 = some suffix804 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.l.v).add T3_2.l.v).add T4_11.r.v).add T5_10.l.v) T1_3.l T2_7.l T3_2.l T4_11.r T5_10.l ([0, 2822375987430908986, 2786606674976047854, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix804
  | decide +kernel

theorem ok_root_2_11_10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.l.v).add T3_2.l.v).add T4_11.r.v).add T5_10.r.v) T1_3.l T2_7.l T3_2.l T4_11.r T5_10.r suffix804 = some suffix845 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.l.v).add T3_2.l.v).add T4_11.r.v).add T5_10.r.v) T1_3.l T2_7.l T3_2.l T4_11.r T5_10.r ([0, 3600812627727757606, 4517116648438448886, 3434601868380549126, 4364943981045837830, 4608093878630564142, 3843435262254785214, 2751704680235255986, 3852504034252285106, 4237893704042596242, 3520011717309542534, 0, 935, 935, 4608380082416238630, 17, 935, 4607647024583708694, 131, 4607708262814048534, 935, 935, 131, 131, 131, 935, 131, 131, 935, 935, 4607646407495295670, 17, 935, 935, 4608033203463463118, 17, 3528939751894196918, 3859589381378623342, 4167361347172704262, 4427045514758079198, 4607189148105565046] ++ tail) = some tail from by
      intro tail
      rfl) suffix845
  | decide +kernel

theorem ok_root_2_11_10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.l.v).add T3_2.r.v).add T4_11.l.v).add T5_10.l.v) T1_3.l T2_7.l T3_2.r T4_11.l T5_10.l suffix845 = some suffix846 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.l.v).add T3_2.r.v).add T4_11.l.v).add T5_10.l.v) T1_3.l T2_7.l T3_2.r T4_11.l T5_10.l ([2696381540924116998] ++ tail) = some tail from by
      intro tail
      rfl) suffix846
  | decide +kernel

theorem ok_root_2_11_10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.l.v).add T3_2.r.v).add T4_11.l.v).add T5_10.r.v) T1_3.l T2_7.l T3_2.r T4_11.l T5_10.r suffix846 = some suffix857 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.l.v).add T3_2.r.v).add T4_11.l.v).add T5_10.r.v) T1_3.l T2_7.l T3_2.r T4_11.l T5_10.r ([0, 5, 5, 5, 5, 3020394620404740102, 3644980175436656646, 2966457282675109894, 5, 3564416081956261894, 4229564566976212998] ++ tail) = some tail from by
      intro tail
      rfl) suffix857
  | decide +kernel

theorem ok_root_2_11_10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.l.v).add T3_2.r.v).add T4_11.r.v).add T5_10.l.v) T1_3.l T2_7.l T3_2.r T4_11.r T5_10.l suffix857 = some suffix858 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.l.v).add T3_2.r.v).add T4_11.r.v).add T5_10.l.v) T1_3.l T2_7.l T3_2.r T4_11.r T5_10.l ([2894745842574627110] ++ tail) = some tail from by
      intro tail
      rfl) suffix858
  | decide +kernel

theorem ok_root_2_11_10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.l.v).add T3_2.r.v).add T4_11.r.v).add T5_10.r.v) T1_3.l T2_7.l T3_2.r T4_11.r T5_10.r suffix858 = some suffix902 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.l.v).add T3_2.r.v).add T4_11.r.v).add T5_10.r.v) T1_3.l T2_7.l T3_2.r T4_11.r T5_10.r ([0, 3263615028111495174, 3789393701268590598, 3475336489333936134, 4104583579142631430, 3717757993529593862, 3236663575946072070, 0, 5, 5, 3726721263934246918, 4311090614070489094, 5, 5, 3492806796328071174, 3906320672367087622, 935, 935, 131, 131, 3362237780090998790, 5, 131, 131, 4113239870551371782, 4607488935502667966, 4275342794398900230, 4607567791563211094, 3780439587742248966, 5, 3906531332459606022, 4427951365614944262, 3407799958457299158, 4575899121469948950, 3101661543607431174, 3510566502874484742, 3290900173910405126, 3762776320383324166, 3681641158723731462, 4427722538758316038, 3843902193139539974, 4607918828476235862, 3870186382679920646, 4014362731492548614] ++ tail) = some tail from by
      intro tail
      rfl) suffix902
  | decide +kernel

theorem ok_root_2_11_10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.r.v).add T3_2.l.v).add T4_11.l.v).add T5_10.l.v) T1_3.l T2_7.r T3_2.l T4_11.l T5_10.l suffix902 = some suffix1024 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.r.v).add T3_2.l.v).add T4_11.l.v).add T5_10.l.v) T1_3.l T2_7.r T3_2.l T4_11.l T5_10.l ([0, 9, 1208197884029179178, 9, 0, 827, 827, 827, 827, 827, 827, 827, 827, 2147438575647294350, 0, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 2300446613743207522, 0, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 9, 827, 827, 827, 827, 827, 827, 827, 827, 9, 834500686638380798, 9, 835389130688279526, 0, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 9, 0, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 4049889542896140390, 9, 3537350057884672006, 3735718916780556294, 9, 9, 9, 1379273840247120726, 9, 1802862455783941214] ++ tail) = some tail from by
      intro tail
      rfl) suffix1024
  | decide +kernel

theorem ok_root_2_11_10_b9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_10.r.l.v) T1_3.l.l T2_7.r.l T3_2.l.l T4_11.l.l T5_10.r.l suffix1025 = some suffix1026 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_10.r.l.v) T1_3.l.l T2_7.r.l T3_2.l.l T4_11.l.l T5_10.r.l ([828739189875721754] ++ tail) = some tail from by
      intro tail
      rfl) suffix1026
  | decide +kernel

theorem ok_root_2_11_10_b9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_10.r.r.v) T1_3.l.l T2_7.r.l T3_2.l.l T4_11.l.l T5_10.r.r suffix1026 = some suffix1027 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_10.r.r.v) T1_3.l.l T2_7.r.l T3_2.l.l T4_11.l.l T5_10.r.r ([1148424934708127750] ++ tail) = some tail from by
      intro tail
      rfl) suffix1027
  | decide +kernel

theorem ok_root_2_11_10_b9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_10.r.l.v) T1_3.l.l T2_7.r.l T3_2.l.l T4_11.l.r T5_10.r.l suffix1027 = some suffix1052 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_10.r.l.v) T1_3.l.l T2_7.r.l T3_2.l.l T4_11.l.r T5_10.r.l ([0, 935, 935, 935, 935, 827, 827, 827, 935, 827, 827, 827, 935, 827, 827, 827, 827, 827, 935, 9, 935, 827, 827, 827, 827] ++ tail) = some tail from by
      intro tail
      rfl) suffix1052
  | decide +kernel

theorem ok_root_2_11_10_b9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_10.r.r.v) T1_3.l.l T2_7.r.l T3_2.l.l T4_11.l.r T5_10.r.r suffix1052 = some suffix1068 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_10.r.r.v) T1_3.l.l T2_7.r.l T3_2.l.l T4_11.l.r T5_10.r.r ([0, 935, 935, 935, 935, 935, 935, 935, 827, 935, 827, 935, 935, 935, 827, 935] ++ tail) = some tail from by
      intro tail
      rfl) suffix1068
  | decide +kernel

theorem ok_root_2_11_10_b9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_10.r.l.v) T1_3.l.l T2_7.r.l T3_2.l.r T4_11.l.l T5_10.r.l suffix1068 = some suffix1093 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_10.r.l.v) T1_3.l.l T2_7.r.l T3_2.l.r T4_11.l.l T5_10.r.l ([0, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827] ++ tail) = some tail from by
      intro tail
      rfl) suffix1093
  | decide +kernel

theorem ok_root_2_11_10_b9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_10.r.r.v) T1_3.l.l T2_7.r.l T3_2.l.r T4_11.l.l T5_10.r.r suffix1093 = some suffix1104 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_10.r.r.v) T1_3.l.l T2_7.r.l T3_2.l.r T4_11.l.l T5_10.r.r ([0, 935, 935, 935, 935, 827, 935, 827, 3296802049084000010, 827, 827] ++ tail) = some tail from by
      intro tail
      rfl) suffix1104
  | decide +kernel

theorem ok_root_2_11_10_b9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_10.r.l.v) T1_3.l.l T2_7.r.l T3_2.l.r T4_11.l.r T5_10.r.l suffix1104 = some suffix1137 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_10.r.l.v) T1_3.l.l T2_7.r.l T3_2.l.r T4_11.l.r T5_10.r.l ([0, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827] ++ tail) = some tail from by
      intro tail
      rfl) suffix1137
  | decide +kernel

theorem ok_root_2_11_10_b9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_10.r.r.v) T1_3.l.l T2_7.r.l T3_2.l.r T4_11.l.r T5_10.r.r suffix1137 = some suffix1170 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_10.r.r.v) T1_3.l.l T2_7.r.l T3_2.l.r T4_11.l.r T5_10.r.r ([0, 935, 935, 935, 935, 827, 935, 935, 935, 827, 935, 827, 935, 827, 827, 827, 827, 935, 935, 935, 935, 935, 935, 935, 935, 827, 935, 827, 935, 827, 827, 827, 827] ++ tail) = some tail from by
      intro tail
      rfl) suffix1170
  | decide +kernel

theorem ok_root_2_11_10_b9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_10.r.l.v) T1_3.l.l T2_7.r.r T3_2.l.l T4_11.l.l T5_10.r.l suffix1170 = some suffix1171 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_10.r.l.v) T1_3.l.l T2_7.r.r T3_2.l.l T4_11.l.l T5_10.r.l ([383195581988604014] ++ tail) = some tail from by
      intro tail
      rfl) suffix1171
  | decide +kernel

theorem ok_root_2_11_10_b9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_10.r.r.v) T1_3.l.l T2_7.r.r T3_2.l.l T4_11.l.l T5_10.r.r suffix1171 = some suffix1172 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_10.r.r.v) T1_3.l.l T2_7.r.r T3_2.l.l T4_11.l.l T5_10.r.r ([549446618344131042] ++ tail) = some tail from by
      intro tail
      rfl) suffix1172
  | decide +kernel

theorem ok_root_2_11_10_b9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_10.r.l.v) T1_3.l.l T2_7.r.r T3_2.l.l T4_11.l.r T5_10.r.l suffix1172 = some suffix1187 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_10.r.l.v) T1_3.l.l T2_7.r.r T3_2.l.l T4_11.l.r T5_10.r.l ([0, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827] ++ tail) = some tail from by
      intro tail
      rfl) suffix1187
  | decide +kernel

theorem ok_root_2_11_10_b9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_10.r.r.v) T1_3.l.l T2_7.r.r T3_2.l.l T4_11.l.r T5_10.r.r suffix1187 = some suffix1194 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_10.r.r.v) T1_3.l.l T2_7.r.r T3_2.l.l T4_11.l.r T5_10.r.r ([0, 827, 827, 935, 827, 827, 827] ++ tail) = some tail from by
      intro tail
      rfl) suffix1194
  | decide +kernel

theorem ok_root_2_11_10_b9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_10.r.l.v) T1_3.l.l T2_7.r.r T3_2.l.r T4_11.l.l T5_10.r.l suffix1194 = some suffix1216 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_10.r.l.v) T1_3.l.l T2_7.r.r T3_2.l.r T4_11.l.l T5_10.r.l ([0, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827] ++ tail) = some tail from by
      intro tail
      rfl) suffix1216
  | decide +kernel

theorem ok_root_2_11_10_b9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_10.r.r.v) T1_3.l.l T2_7.r.r T3_2.l.r T4_11.l.l T5_10.r.r suffix1216 = some suffix1225 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_10.r.r.v) T1_3.l.l T2_7.r.r T3_2.l.r T4_11.l.l T5_10.r.r ([0, 827, 827, 827, 827, 827, 827, 827, 827] ++ tail) = some tail from by
      intro tail
      rfl) suffix1225
  | decide +kernel

theorem ok_root_2_11_10_b9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_10.r.l.v) T1_3.l.l T2_7.r.r T3_2.l.r T4_11.l.r T5_10.r.l suffix1225 = some suffix1258 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_10.r.l.v) T1_3.l.l T2_7.r.r T3_2.l.r T4_11.l.r T5_10.r.l ([0, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827] ++ tail) = some tail from by
      intro tail
      rfl) suffix1258
  | decide +kernel

theorem ok_root_2_11_10_b9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_10.r.r.v) T1_3.l.l T2_7.r.r T3_2.l.r T4_11.l.r T5_10.r.r suffix1258 = some suffix1290 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_10.r.r.v) T1_3.l.l T2_7.r.r T3_2.l.r T4_11.l.r T5_10.r.r ([0, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827] ++ tail) = some tail from by
      intro tail
      rfl) suffix1290
  | decide +kernel

theorem ok_root_2_11_10_b9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_10.r.l.v) T1_3.l.r T2_7.r.l T3_2.l.l T4_11.l.l T5_10.r.l suffix1290 = some suffix1291 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_10.r.l.v) T1_3.l.r T2_7.r.l T3_2.l.l T4_11.l.l T5_10.r.l ([4003707287475569670] ++ tail) = some tail from by
      intro tail
      rfl) suffix1291
  | decide +kernel

theorem ok_root_2_11_10_b9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_10.r.r.v) T1_3.l.r T2_7.r.l T3_2.l.l T4_11.l.l T5_10.r.r suffix1291 = some suffix1291 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_10.r.r.v) T1_3.l.r T2_7.r.l T3_2.l.l T4_11.l.l T5_10.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1291
  | decide +kernel

theorem ok_root_2_11_10_b9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_10.r.l.v) T1_3.l.r T2_7.r.l T3_2.l.l T4_11.l.r T5_10.r.l suffix1291 = some suffix1292 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_10.r.l.v) T1_3.l.r T2_7.r.l T3_2.l.l T4_11.l.r T5_10.r.l ([4201865362248631442] ++ tail) = some tail from by
      intro tail
      rfl) suffix1292
  | decide +kernel

theorem ok_root_2_11_10_b9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_10.r.r.v) T1_3.l.r T2_7.r.l T3_2.l.l T4_11.l.r T5_10.r.r suffix1292 = some suffix1293 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_10.r.r.v) T1_3.l.r T2_7.r.l T3_2.l.l T4_11.l.r T5_10.r.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1293
  | decide +kernel

theorem ok_root_2_11_10_b9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_10.r.l.v) T1_3.l.r T2_7.r.l T3_2.l.r T4_11.l.l T5_10.r.l suffix1293 = some suffix1294 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_10.r.l.v) T1_3.l.r T2_7.r.l T3_2.l.r T4_11.l.l T5_10.r.l ([4346191896476639238] ++ tail) = some tail from by
      intro tail
      rfl) suffix1294
  | decide +kernel

theorem ok_root_2_11_10_b9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_10.r.r.v) T1_3.l.r T2_7.r.l T3_2.l.r T4_11.l.l T5_10.r.r suffix1294 = some suffix1295 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_10.r.r.v) T1_3.l.r T2_7.r.l T3_2.l.r T4_11.l.l T5_10.r.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1295
  | decide +kernel

theorem ok_root_2_11_10_b9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_10.r.l.v) T1_3.l.r T2_7.r.l T3_2.l.r T4_11.l.r T5_10.r.l suffix1295 = some suffix1296 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_10.r.l.v) T1_3.l.r T2_7.r.l T3_2.l.r T4_11.l.r T5_10.r.l ([4607461689768902726] ++ tail) = some tail from by
      intro tail
      rfl) suffix1296
  | decide +kernel

theorem ok_root_2_11_10_b9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_10.r.r.v) T1_3.l.r T2_7.r.l T3_2.l.r T4_11.l.r T5_10.r.r suffix1296 = some suffix1297 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_10.r.r.v) T1_3.l.r T2_7.r.l T3_2.l.r T4_11.l.r T5_10.r.r ([3913635689435981146] ++ tail) = some tail from by
      intro tail
      rfl) suffix1297
  | decide +kernel

theorem ok_root_2_11_10_b9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_10.r.l.v) T1_3.l.r T2_7.r.r T3_2.l.l T4_11.l.l T5_10.r.l suffix1297 = some suffix1298 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_10.r.l.v) T1_3.l.r T2_7.r.r T3_2.l.l T4_11.l.l T5_10.r.l ([3607390838123120418] ++ tail) = some tail from by
      intro tail
      rfl) suffix1298
  | decide +kernel

theorem ok_root_2_11_10_b9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_10.r.r.v) T1_3.l.r T2_7.r.r T3_2.l.l T4_11.l.l T5_10.r.r suffix1298 = some suffix1298 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_10.r.r.v) T1_3.l.r T2_7.r.r T3_2.l.l T4_11.l.l T5_10.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1298
  | decide +kernel

theorem ok_root_2_11_10_b9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_10.r.l.v) T1_3.l.r T2_7.r.r T3_2.l.l T4_11.l.r T5_10.r.l suffix1298 = some suffix1299 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_10.r.l.v) T1_3.l.r T2_7.r.r T3_2.l.l T4_11.l.r T5_10.r.l ([3769520227449919410] ++ tail) = some tail from by
      intro tail
      rfl) suffix1299
  | decide +kernel

theorem ok_root_2_11_10_b9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_10.r.r.v) T1_3.l.r T2_7.r.r T3_2.l.l T4_11.l.r T5_10.r.r suffix1299 = some suffix1300 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_10.r.r.v) T1_3.l.r T2_7.r.r T3_2.l.l T4_11.l.r T5_10.r.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1300
  | decide +kernel

theorem ok_root_2_11_10_b9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_10.r.l.v) T1_3.l.r T2_7.r.r T3_2.l.r T4_11.l.l T5_10.r.l suffix1300 = some suffix1301 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_10.r.l.v) T1_3.l.r T2_7.r.r T3_2.l.r T4_11.l.l T5_10.r.l ([1144080022369506166] ++ tail) = some tail from by
      intro tail
      rfl) suffix1301
  | decide +kernel

theorem ok_root_2_11_10_b9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_10.r.r.v) T1_3.l.r T2_7.r.r T3_2.l.r T4_11.l.l T5_10.r.r suffix1301 = some suffix1302 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_10.r.r.v) T1_3.l.r T2_7.r.r T3_2.l.r T4_11.l.l T5_10.r.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1302
  | decide +kernel

theorem ok_root_2_11_10_b9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_10.r.l.v) T1_3.l.r T2_7.r.r T3_2.l.r T4_11.l.r T5_10.r.l suffix1302 = some suffix1322 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_10.r.l.v) T1_3.l.r T2_7.r.r T3_2.l.r T4_11.l.r T5_10.r.l ([0, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827] ++ tail) = some tail from by
      intro tail
      rfl) suffix1322
  | decide +kernel

theorem ok_root_2_11_10_b9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_10.r.r.v) T1_3.l.r T2_7.r.r T3_2.l.r T4_11.l.r T5_10.r.r suffix1322 = some suffix1333 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_10.r.r.v) T1_3.l.r T2_7.r.r T3_2.l.r T4_11.l.r T5_10.r.r ([0, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827] ++ tail) = some tail from by
      intro tail
      rfl) suffix1333
  | decide +kernel

theorem ok_root_2_11_10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.r.v).add T3_2.l.v).add T4_11.l.v).add T5_10.r.v) T1_3.l T2_7.r T3_2.l T4_11.l T5_10.r suffix1024 = some suffix1333 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_7.r T3_2.l T4_11.l T5_10.r suffix1025 = some suffix1333
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1290)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1170)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1068)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1027)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1026)
            · exact ok_root_2_11_10_b9_b0
            · exact ok_root_2_11_10_b9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1052)
            · exact ok_root_2_11_10_b9_b2
            · exact ok_root_2_11_10_b9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1104)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1093)
            · exact ok_root_2_11_10_b9_b4
            · exact ok_root_2_11_10_b9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1137)
            · exact ok_root_2_11_10_b9_b6
            · exact ok_root_2_11_10_b9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1194)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1172)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1171)
            · exact ok_root_2_11_10_b9_b8
            · exact ok_root_2_11_10_b9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1187)
            · exact ok_root_2_11_10_b9_b10
            · exact ok_root_2_11_10_b9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1225)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1216)
            · exact ok_root_2_11_10_b9_b12
            · exact ok_root_2_11_10_b9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1258)
            · exact ok_root_2_11_10_b9_b14
            · exact ok_root_2_11_10_b9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1297)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1293)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1291)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1291)
            · exact ok_root_2_11_10_b9_b16
            · exact ok_root_2_11_10_b9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1292)
            · exact ok_root_2_11_10_b9_b18
            · exact ok_root_2_11_10_b9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1295)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1294)
            · exact ok_root_2_11_10_b9_b20
            · exact ok_root_2_11_10_b9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1296)
            · exact ok_root_2_11_10_b9_b22
            · exact ok_root_2_11_10_b9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1300)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1298)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1298)
            · exact ok_root_2_11_10_b9_b24
            · exact ok_root_2_11_10_b9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1299)
            · exact ok_root_2_11_10_b9_b26
            · exact ok_root_2_11_10_b9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1302)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1301)
            · exact ok_root_2_11_10_b9_b28
            · exact ok_root_2_11_10_b9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1322)
            · exact ok_root_2_11_10_b9_b30
            · exact ok_root_2_11_10_b9_b31

theorem ok_root_2_11_10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.r.v).add T3_2.l.v).add T4_11.r.v).add T5_10.l.v) T1_3.l T2_7.r T3_2.l T4_11.r T5_10.l suffix1333 = some suffix1355 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.r.v).add T3_2.l.v).add T4_11.r.v).add T5_10.l.v) T1_3.l T2_7.r T3_2.l T4_11.r T5_10.l ([0, 9, 9, 2633409521152083050, 2777419156136551754, 9, 9, 0, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 9, 3898085388344205446, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1355
  | decide +kernel

theorem ok_root_2_11_10_b11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_3.l.l T2_7.r.l T3_2.l.l T4_11.r.l T5_10.r.l suffix1356 = some suffix1372 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_3.l.l T2_7.r.l T3_2.l.l T4_11.r.l T5_10.r.l ([0, 935, 935, 935, 9, 935, 9, 827, 827, 9, 9, 9, 935, 827, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1372
  | decide +kernel

theorem ok_root_2_11_10_b11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_3.l.l T2_7.r.l T3_2.l.l T4_11.r.l T5_10.r.r suffix1372 = some suffix1389 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_3.l.l T2_7.r.l T3_2.l.l T4_11.r.l T5_10.r.r ([0, 935, 935, 935, 131, 935, 935, 935, 935, 935, 935, 935, 17, 935, 935, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1389
  | decide +kernel

theorem ok_root_2_11_10_b11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_3.l.l T2_7.r.l T3_2.l.l T4_11.r.r T5_10.r.l suffix1389 = some suffix1390 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_3.l.l T2_7.r.l T3_2.l.l T4_11.r.r T5_10.r.l ([3626823526092945434] ++ tail) = some tail from by
      intro tail
      rfl) suffix1390
  | decide +kernel

theorem ok_root_2_11_10_b11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_3.l.l T2_7.r.l T3_2.l.l T4_11.r.r T5_10.r.r suffix1390 = some suffix1391 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_3.l.l T2_7.r.l T3_2.l.l T4_11.r.r T5_10.r.r ([3868599041386838506] ++ tail) = some tail from by
      intro tail
      rfl) suffix1391
  | decide +kernel

theorem ok_root_2_11_10_b11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.l.r.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_3.l.l T2_7.r.l T3_2.l.r T4_11.r.l T5_10.r.l suffix1391 = some suffix1424 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.l.r.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_3.l.l T2_7.r.l T3_2.l.r T4_11.r.l T5_10.r.l ([0, 935, 935, 3254563222520300478, 131, 827, 131, 131, 131, 827, 827, 9, 131, 827, 827, 827, 131, 4321124866551136262, 935, 9, 4608234801572872814, 3808198422350733318, 935, 3979352491508031542, 4608731406982610966, 827, 827, 9, 4454796090076345618, 827, 827, 827, 827] ++ tail) = some tail from by
      intro tail
      rfl) suffix1424
  | decide +kernel

theorem ok_root_2_11_10_b11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.l.r.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_3.l.l T2_7.r.l T3_2.l.r T4_11.r.l T5_10.r.r suffix1424 = some suffix1457 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.l.r.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_3.l.l T2_7.r.l T3_2.l.r T4_11.r.l T5_10.r.r ([0, 131, 935, 131, 131, 131, 131, 131, 131, 827, 935, 131, 131, 131, 131, 131, 131, 935, 935, 935, 935, 935, 935, 935, 935, 827, 935, 935, 935, 827, 935, 935, 935] ++ tail) = some tail from by
      intro tail
      rfl) suffix1457
  | decide +kernel

theorem ok_root_2_11_10_b11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.l.r.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_3.l.l T2_7.r.l T3_2.l.r T4_11.r.r T5_10.r.l suffix1457 = some suffix1480 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.l.r.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_3.l.l T2_7.r.l T3_2.l.r T4_11.r.r T5_10.r.l ([0, 131, 131, 131, 131, 131, 131, 131, 9, 131, 131, 131, 131, 131, 131, 9, 9, 4608819101934870782, 4410801369969640022, 9, 9, 4347338022670484438, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1480
  | decide +kernel

theorem ok_root_2_11_10_b11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.l.r.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_3.l.l T2_7.r.l T3_2.l.r T4_11.r.r T5_10.r.r suffix1480 = some suffix1511 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.l.r.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_3.l.l T2_7.r.l T3_2.l.r T4_11.r.r T5_10.r.r ([0, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 4607444046326977826, 17, 131, 131, 131, 131, 4508110025683982130, 17, 9, 131, 131, 131, 131, 131] ++ tail) = some tail from by
      intro tail
      rfl) suffix1511
  | decide +kernel

theorem ok_root_2_11_10_b11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.l.l.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_3.l.l T2_7.r.r T3_2.l.l T4_11.r.l T5_10.r.l suffix1511 = some suffix1521 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.l.l.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_3.l.l T2_7.r.r T3_2.l.l T4_11.r.l T5_10.r.l ([0, 827, 827, 9, 827, 827, 827, 827, 9, 827] ++ tail) = some tail from by
      intro tail
      rfl) suffix1521
  | decide +kernel

theorem ok_root_2_11_10_b11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.l.l.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_3.l.l T2_7.r.r T3_2.l.l T4_11.r.l T5_10.r.r suffix1521 = some suffix1522 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.l.l.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_3.l.l T2_7.r.r T3_2.l.l T4_11.r.l T5_10.r.r ([1297122055155723338] ++ tail) = some tail from by
      intro tail
      rfl) suffix1522
  | decide +kernel

theorem ok_root_2_11_10_b11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.l.l.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_3.l.l T2_7.r.r T3_2.l.l T4_11.r.r T5_10.r.l suffix1522 = some suffix1523 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.l.l.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_3.l.l T2_7.r.r T3_2.l.l T4_11.r.r T5_10.r.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1523
  | decide +kernel

theorem ok_root_2_11_10_b11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.l.l.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_3.l.l T2_7.r.r T3_2.l.l T4_11.r.r T5_10.r.r suffix1523 = some suffix1524 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.l.l.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_3.l.l T2_7.r.r T3_2.l.l T4_11.r.r T5_10.r.r ([3526448967137106802] ++ tail) = some tail from by
      intro tail
      rfl) suffix1524
  | decide +kernel

theorem ok_root_2_11_10_b11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.l.r.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_3.l.l T2_7.r.r T3_2.l.r T4_11.r.l T5_10.r.l suffix1524 = some suffix1556 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.l.r.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_3.l.l T2_7.r.r T3_2.l.r T4_11.r.l T5_10.r.l ([0, 827, 827, 827, 827, 827, 827, 827, 131, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827] ++ tail) = some tail from by
      intro tail
      rfl) suffix1556
  | decide +kernel

theorem ok_root_2_11_10_b11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.l.r.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_3.l.l T2_7.r.r T3_2.l.r T4_11.r.l T5_10.r.r suffix1556 = some suffix1589 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.l.r.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_3.l.l T2_7.r.r T3_2.l.r T4_11.r.l T5_10.r.r ([0, 827, 827, 131, 131, 827, 827, 131, 131, 827, 827, 827, 827, 827, 827, 827, 131, 827, 827, 827, 935, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827] ++ tail) = some tail from by
      intro tail
      rfl) suffix1589
  | decide +kernel

theorem ok_root_2_11_10_b11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.l.r.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_3.l.l T2_7.r.r T3_2.l.r T4_11.r.r T5_10.r.l suffix1589 = some suffix1607 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.l.r.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_3.l.l T2_7.r.r T3_2.l.r T4_11.r.r T5_10.r.l ([0, 131, 131, 9, 131, 9, 71, 9, 827, 71, 71, 9, 9, 827, 9, 827, 827, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1607
  | decide +kernel

theorem ok_root_2_11_10_b11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.l.r.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_3.l.l T2_7.r.r T3_2.l.r T4_11.r.r T5_10.r.r suffix1607 = some suffix1640 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.l.r.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_3.l.l T2_7.r.r T3_2.l.r T4_11.r.r T5_10.r.r ([0, 131, 131, 131, 131, 71, 131, 71, 71, 3054450134604585842, 131, 131, 131, 71, 71, 71, 71, 4120879828641519914, 17, 9, 3931649814101547530, 131, 131, 131, 131, 9, 3679448492448725706, 9, 3607636957187807954, 827, 827, 3725073002832861658, 131] ++ tail) = some tail from by
      intro tail
      rfl) suffix1640
  | decide +kernel

theorem ok_root_2_11_10_b11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_3.l.r T2_7.r.l T3_2.l.l T4_11.r.l T5_10.r.l suffix1640 = some suffix1641 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_3.l.r T2_7.r.l T3_2.l.l T4_11.r.l T5_10.r.l ([4436052199718610258] ++ tail) = some tail from by
      intro tail
      rfl) suffix1641
  | decide +kernel

theorem ok_root_2_11_10_b11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_3.l.r T2_7.r.l T3_2.l.l T4_11.r.l T5_10.r.r suffix1641 = some suffix1642 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_3.l.r T2_7.r.l T3_2.l.l T4_11.r.l T5_10.r.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1642
  | decide +kernel

theorem ok_root_2_11_10_b11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_3.l.r T2_7.r.l T3_2.l.l T4_11.r.r T5_10.r.l suffix1642 = some suffix1642 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_3.l.r T2_7.r.l T3_2.l.l T4_11.r.r T5_10.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1642
  | decide +kernel

theorem ok_root_2_11_10_b11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_3.l.r T2_7.r.l T3_2.l.l T4_11.r.r T5_10.r.r suffix1642 = some suffix1642 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_3.l.r T2_7.r.l T3_2.l.l T4_11.r.r T5_10.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1642
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay03_07
