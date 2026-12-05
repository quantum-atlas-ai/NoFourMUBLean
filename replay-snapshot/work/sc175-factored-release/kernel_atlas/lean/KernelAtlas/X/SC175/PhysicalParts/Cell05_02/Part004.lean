import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell05_02.Part003

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay05_02
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_2_9_2 : run_root_2_9 T5_2 suffix4864 = some suffix4864 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_9 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4864
  | decide +kernel

theorem ok_root_2_9_3 : run_root_2_9 T5_3 suffix4864 = some suffix4864 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_9 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4864
  | decide +kernel

theorem ok_root_2_9_4 : run_root_2_9 T5_4 suffix4864 = some suffix4864 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_9 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4864
  | decide +kernel

theorem ok_root_2_9_5 : run_root_2_9 T5_5 suffix4864 = some suffix4864 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_9 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4864
  | decide +kernel

theorem ok_root_2_9_6 : run_root_2_9 T5_6 suffix4864 = some suffix4864 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_9 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4864
  | decide +kernel

theorem ok_root_2_9_7 : run_root_2_9 T5_7 suffix4864 = some suffix4864 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_9 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4864
  | decide +kernel

theorem ok_root_2_9_8 : run_root_2_9 T5_8 suffix4864 = some suffix4864 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_9 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4864
  | decide +kernel

theorem ok_root_2_9_9 : run_root_2_9 T5_9 suffix4864 = some suffix4864 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_9 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4864
  | decide +kernel

theorem ok_root_2_9_10 : run_root_2_9 T5_10 suffix4864 = some suffix4865 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_9 T5_10 ([4310265909175715690] ++ tail) = some tail from by
      intro tail
      rfl) suffix4865
  | decide +kernel

theorem ok_root_2_9_11 : run_root_2_9 T5_11 suffix4865 = some suffix4886 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_9 T5_11 ([0, 2857560358877743738, 3172486877376875266, 0, 13, 3465396774924666794, 3762396855970752002, 13, 3735929412469392222, 0, 3816061819138320730, 4382534607496317890, 4292814459089475674, 4409029083924400858, 3699443218185193386, 4140065905745275330, 4140435342088709538, 4607706016688810130, 3316795579717036570, 3564651889387930986, 3951222585552824210] ++ tail) = some tail from by
      intro tail
      rfl) suffix4886
  | decide +kernel

theorem ok_root_2_9 : run_root_2 T4_9 suffix111 = some suffix4886 := by
  have h12 : allH [] run_root_2_9 suffix4886 = some suffix4886 := rfl
  have h11 := prepend (f := run_root_2_9) ok_root_2_9_11 h12
  have h10 := prepend (f := run_root_2_9) ok_root_2_9_10 h11
  have h9 := prepend (f := run_root_2_9) ok_root_2_9_9 h10
  have h8 := prepend (f := run_root_2_9) ok_root_2_9_8 h9
  have h7 := prepend (f := run_root_2_9) ok_root_2_9_7 h8
  have h6 := prepend (f := run_root_2_9) ok_root_2_9_6 h7
  have h5 := prepend (f := run_root_2_9) ok_root_2_9_5 h6
  have h4 := prepend (f := run_root_2_9) ok_root_2_9_4 h5
  have h3 := prepend (f := run_root_2_9) ok_root_2_9_3 h4
  have h2 := prepend (f := run_root_2_9) ok_root_2_9_2 h3
  have h1 := prepend (f := run_root_2_9) ok_root_2_9_1 h2
  have h0 := prepend (f := run_root_2_9) ok_root_2_9_0 h1
  exact h0

noncomputable def run_root_2_10 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_2.v).add T3_2.v).add T4_10.v).add v.v) T1_5 T2_2 T3_2 T4_10 v

theorem ok_root_2_10_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_2.l.v).add T4_10.l.v).add T5_0.l.v) T1_5.l T2_2.l T3_2.l T4_10.l T5_0.l suffix4887 = some suffix4890 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_2.l.v).add T4_10.l.v).add T5_0.l.v) T1_5.l T2_2.l T3_2.l T4_10.l T5_0.l ([0, 3626194984612286462, 3896744608869437438] ++ tail) = some tail from by
      intro tail
      rfl) suffix4890
  | decide +kernel

theorem ok_root_2_10_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_2.l.v).add T4_10.l.v).add T5_0.r.v) T1_5.l T2_2.l T3_2.l T4_10.l T5_0.r suffix4890 = some suffix4894 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_2.l.v).add T4_10.l.v).add T5_0.r.v) T1_5.l T2_2.l T3_2.l T4_10.l T5_0.r ([0, 2856577338002804734, 3001026434686443518, 3681191744312872958] ++ tail) = some tail from by
      intro tail
      rfl) suffix4894
  | decide +kernel

theorem ok_root_2_10_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_2.l.v).add T4_10.r.v).add T5_0.l.v) T1_5.l T2_2.l T3_2.l T4_10.r T5_0.l suffix4894 = some suffix4894 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_2.l.v).add T4_10.r.v).add T5_0.l.v) T1_5.l T2_2.l T3_2.l T4_10.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4894
  | decide +kernel

theorem ok_root_2_10_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_2.l.v).add T4_10.r.v).add T5_0.r.v) T1_5.l T2_2.l T3_2.l T4_10.r T5_0.r suffix4894 = some suffix4894 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_2.l.v).add T4_10.r.v).add T5_0.r.v) T1_5.l T2_2.l T3_2.l T4_10.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4894
  | decide +kernel

theorem ok_root_2_10_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_2.r.v).add T4_10.l.v).add T5_0.l.v) T1_5.l T2_2.l T3_2.r T4_10.l T5_0.l suffix4894 = some suffix4909 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_2.r.v).add T4_10.l.v).add T5_0.l.v) T1_5.l T2_2.l T3_2.r T4_10.l T5_0.l ([0, 4165835150084976198, 3796610971802292222, 3796540655093091446, 3535332366046375366, 4535340746113359870, 4219878529571999198, 4607363148819762678, 4247155043328151550, 4228885790293421018, 3967677604434726222, 3670440535507283350, 4455014413294456190, 4607644529039674074, 4607521701195648062] ++ tail) = some tail from by
      intro tail
      rfl) suffix4909
  | decide +kernel

theorem ok_root_2_10_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_2.r.v).add T4_10.l.v).add T5_0.r.v) T1_5.l T2_2.l T3_2.r T4_10.l T5_0.r suffix4909 = some suffix5075 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_2.r.v).add T4_10.l.v).add T5_0.r.v) T1_5.l T2_2.l T3_2.r T4_10.l T5_0.r ([0, 2937092813513797630, 2154087315831529470, 3053456834810261502, 2171569993002676222, 3554172951968837630, 2667540957227806718, 3769563397023772670, 2748038900569124862, 4140582245419204606, 3028959088894549814, 0, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 0, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 3395721670949941094, 2720771730712256510, 0, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 0, 243, 243, 243, 243, 243, 243, 243, 243, 243, 0, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 0, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 4039735549372649294, 3297187853176795134] ++ tail) = some tail from by
      intro tail
      rfl) suffix5075
  | decide +kernel

theorem ok_root_2_10_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_2.r.v).add T4_10.r.v).add T5_0.l.v) T1_5.l T2_2.l T3_2.r T4_10.r T5_0.l suffix5075 = some suffix5075 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_2.r.v).add T4_10.r.v).add T5_0.l.v) T1_5.l T2_2.l T3_2.r T4_10.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5075
  | decide +kernel

theorem ok_root_2_10_0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_2.r.v).add T4_10.r.v).add T5_0.r.v) T1_5.l T2_2.l T3_2.r T4_10.r T5_0.r suffix5075 = some suffix5075 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_2.r.v).add T4_10.r.v).add T5_0.r.v) T1_5.l T2_2.l T3_2.r T4_10.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5075
  | decide +kernel

theorem ok_root_2_10_0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_2.l.v).add T4_10.l.v).add T5_0.l.v) T1_5.l T2_2.r T3_2.l T4_10.l T5_0.l suffix5075 = some suffix5075 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_2.l.v).add T4_10.l.v).add T5_0.l.v) T1_5.l T2_2.r T3_2.l T4_10.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5075
  | decide +kernel

theorem ok_root_2_10_0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_2.l.v).add T4_10.l.v).add T5_0.r.v) T1_5.l T2_2.r T3_2.l T4_10.l T5_0.r suffix5075 = some suffix5076 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_2.l.v).add T4_10.l.v).add T5_0.r.v) T1_5.l T2_2.r T3_2.l T4_10.l T5_0.r ([3452660338802503374] ++ tail) = some tail from by
      intro tail
      rfl) suffix5076
  | decide +kernel

theorem ok_root_2_10_0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_2.l.v).add T4_10.r.v).add T5_0.l.v) T1_5.l T2_2.r T3_2.l T4_10.r T5_0.l suffix5076 = some suffix5076 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_2.l.v).add T4_10.r.v).add T5_0.l.v) T1_5.l T2_2.r T3_2.l T4_10.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5076
  | decide +kernel

theorem ok_root_2_10_0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_2.l.v).add T4_10.r.v).add T5_0.r.v) T1_5.l T2_2.r T3_2.l T4_10.r T5_0.r suffix5076 = some suffix5076 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_2.l.v).add T4_10.r.v).add T5_0.r.v) T1_5.l T2_2.r T3_2.l T4_10.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5076
  | decide +kernel

theorem ok_root_2_10_0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_2.r.v).add T4_10.l.v).add T5_0.l.v) T1_5.l T2_2.r T3_2.r T4_10.l T5_0.l suffix5076 = some suffix5078 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_2.r.v).add T4_10.l.v).add T5_0.l.v) T1_5.l T2_2.r T3_2.r T4_10.l T5_0.l ([0, 4437189130634705554] ++ tail) = some tail from by
      intro tail
      rfl) suffix5078
  | decide +kernel

theorem ok_root_2_10_0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_2.r.v).add T4_10.l.v).add T5_0.r.v) T1_5.l T2_2.r T3_2.r T4_10.l T5_0.r suffix5078 = some suffix5128 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_2.r.v).add T4_10.l.v).add T5_0.r.v) T1_5.l T2_2.r T3_2.r T4_10.l T5_0.r ([0, 3797828340483849814, 9, 3923450185362234798, 3063813374420438398, 4122438533387435326, 4331228244596538530, 0, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 0, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 3626371918881754694, 4230560108741548706, 3735385004968328074] ++ tail) = some tail from by
      intro tail
      rfl) suffix5128
  | decide +kernel

theorem ok_root_2_10_0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_2.r.v).add T4_10.r.v).add T5_0.l.v) T1_5.l T2_2.r T3_2.r T4_10.r T5_0.l suffix5128 = some suffix5128 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_2.r.v).add T4_10.r.v).add T5_0.l.v) T1_5.l T2_2.r T3_2.r T4_10.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5128
  | decide +kernel

theorem ok_root_2_10_0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_2.r.v).add T4_10.r.v).add T5_0.r.v) T1_5.l T2_2.r T3_2.r T4_10.r T5_0.r suffix5128 = some suffix5128 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_2.r.v).add T4_10.r.v).add T5_0.r.v) T1_5.l T2_2.r T3_2.r T4_10.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5128
  | decide +kernel

theorem ok_root_2_10_0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_2.l.v).add T4_10.l.v).add T5_0.l.v) T1_5.r T2_2.l T3_2.l T4_10.l T5_0.l suffix5128 = some suffix5129 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_2.l.v).add T4_10.l.v).add T5_0.l.v) T1_5.r T2_2.l T3_2.l T4_10.l T5_0.l ([3717607150433770710] ++ tail) = some tail from by
      intro tail
      rfl) suffix5129
  | decide +kernel

theorem ok_root_2_10_0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_2.l.v).add T4_10.l.v).add T5_0.r.v) T1_5.r T2_2.l T3_2.l T4_10.l T5_0.r suffix5129 = some suffix5130 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_2.l.v).add T4_10.l.v).add T5_0.r.v) T1_5.r T2_2.l T3_2.l T4_10.l T5_0.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix5130
  | decide +kernel

theorem ok_root_2_10_0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_2.l.v).add T4_10.r.v).add T5_0.l.v) T1_5.r T2_2.l T3_2.l T4_10.r T5_0.l suffix5130 = some suffix5130 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_2.l.v).add T4_10.r.v).add T5_0.l.v) T1_5.r T2_2.l T3_2.l T4_10.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5130
  | decide +kernel

theorem ok_root_2_10_0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_2.l.v).add T4_10.r.v).add T5_0.r.v) T1_5.r T2_2.l T3_2.l T4_10.r T5_0.r suffix5130 = some suffix5130 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_2.l.v).add T4_10.r.v).add T5_0.r.v) T1_5.r T2_2.l T3_2.l T4_10.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5130
  | decide +kernel

theorem ok_root_2_10_0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_2.r.v).add T4_10.l.v).add T5_0.l.v) T1_5.r T2_2.l T3_2.r T4_10.l T5_0.l suffix5130 = some suffix5144 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_2.r.v).add T4_10.l.v).add T5_0.l.v) T1_5.r T2_2.l T3_2.r T4_10.l T5_0.l ([0, 4608084068391226382, 4608066905860120182, 4607539535291345426, 4607416952796519338, 4066757122896973174, 4122482515466365658, 21, 4608295380346734930, 21, 4275746079783263074, 4608269353988933570, 4608406213615482970, 4572965624428144306] ++ tail) = some tail from by
      intro tail
      rfl) suffix5144
  | decide +kernel

theorem ok_root_2_10_0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_2.r.v).add T4_10.l.v).add T5_0.r.v) T1_5.r T2_2.l T3_2.r T4_10.l T5_0.r suffix5144 = some suffix5295 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_2.r.v).add T4_10.l.v).add T5_0.r.v) T1_5.r T2_2.l T3_2.r T4_10.l T5_0.r ([0, 3163253028333559134, 5, 0, 243, 243, 243, 243, 243, 243, 503, 243, 243, 243, 243, 243, 243, 243, 243, 243, 503, 503, 503, 503, 503, 243, 243, 243, 243, 243, 243, 243, 243, 0, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 3679615591183818550, 2685441897509428598, 0, 243, 243, 243, 243, 243, 243, 0, 243, 243, 243, 243, 243, 0, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 0, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 4607320632249757374, 3716189745047551998, 5, 3145520431893584074, 5, 5, 4159338146184125002, 0, 243, 243, 503, 243, 21, 243, 243, 243, 243, 243, 5, 0, 243, 243, 243, 243, 243, 243, 243, 4608182289762253770, 3343432816015711074] ++ tail) = some tail from by
      intro tail
      rfl) suffix5295
  | decide +kernel

theorem ok_root_2_10_0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_2.r.v).add T4_10.r.v).add T5_0.l.v) T1_5.r T2_2.l T3_2.r T4_10.r T5_0.l suffix5295 = some suffix5295 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_2.r.v).add T4_10.r.v).add T5_0.l.v) T1_5.r T2_2.l T3_2.r T4_10.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5295
  | decide +kernel

theorem ok_root_2_10_0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_2.r.v).add T4_10.r.v).add T5_0.r.v) T1_5.r T2_2.l T3_2.r T4_10.r T5_0.r suffix5295 = some suffix5296 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_2.r.v).add T4_10.r.v).add T5_0.r.v) T1_5.r T2_2.l T3_2.r T4_10.r T5_0.r ([3825010155536260034] ++ tail) = some tail from by
      intro tail
      rfl) suffix5296
  | decide +kernel

theorem ok_root_2_10_0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_2.l.v).add T4_10.l.v).add T5_0.l.v) T1_5.r T2_2.r T3_2.l T4_10.l T5_0.l suffix5296 = some suffix5296 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_2.l.v).add T4_10.l.v).add T5_0.l.v) T1_5.r T2_2.r T3_2.l T4_10.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5296
  | decide +kernel

theorem ok_root_2_10_0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_2.l.v).add T4_10.l.v).add T5_0.r.v) T1_5.r T2_2.r T3_2.l T4_10.l T5_0.r suffix5296 = some suffix5296 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_2.l.v).add T4_10.l.v).add T5_0.r.v) T1_5.r T2_2.r T3_2.l T4_10.l T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5296
  | decide +kernel

theorem ok_root_2_10_0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_2.l.v).add T4_10.r.v).add T5_0.l.v) T1_5.r T2_2.r T3_2.l T4_10.r T5_0.l suffix5296 = some suffix5296 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_2.l.v).add T4_10.r.v).add T5_0.l.v) T1_5.r T2_2.r T3_2.l T4_10.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5296
  | decide +kernel

theorem ok_root_2_10_0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_2.l.v).add T4_10.r.v).add T5_0.r.v) T1_5.r T2_2.r T3_2.l T4_10.r T5_0.r suffix5296 = some suffix5296 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_2.l.v).add T4_10.r.v).add T5_0.r.v) T1_5.r T2_2.r T3_2.l T4_10.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5296
  | decide +kernel

theorem ok_root_2_10_0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_2.r.v).add T4_10.l.v).add T5_0.l.v) T1_5.r T2_2.r T3_2.r T4_10.l T5_0.l suffix5296 = some suffix5298 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_2.r.v).add T4_10.l.v).add T5_0.l.v) T1_5.r T2_2.r T3_2.r T4_10.l T5_0.l ([0, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix5298
  | decide +kernel

theorem ok_root_2_10_0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_2.r.v).add T4_10.l.v).add T5_0.r.v) T1_5.r T2_2.r T3_2.r T4_10.l T5_0.r suffix5298 = some suffix5350 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_2.r.v).add T4_10.l.v).add T5_0.r.v) T1_5.r T2_2.r T3_2.r T4_10.l T5_0.r ([0, 3843751919242201706, 4611071280333511234, 0, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 0, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 21, 4608076906017623822, 0, 243, 243, 4168230995660891682, 0, 243, 243, 243, 243, 243, 4608925266751691570] ++ tail) = some tail from by
      intro tail
      rfl) suffix5350
  | decide +kernel

theorem ok_root_2_10_0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_2.r.v).add T4_10.r.v).add T5_0.l.v) T1_5.r T2_2.r T3_2.r T4_10.r T5_0.l suffix5350 = some suffix5350 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_2.r.v).add T4_10.r.v).add T5_0.l.v) T1_5.r T2_2.r T3_2.r T4_10.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5350
  | decide +kernel

theorem ok_root_2_10_0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_2.r.v).add T4_10.r.v).add T5_0.r.v) T1_5.r T2_2.r T3_2.r T4_10.r T5_0.r suffix5350 = some suffix5350 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_2.r.v).add T4_10.r.v).add T5_0.r.v) T1_5.r T2_2.r T3_2.r T4_10.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5350
  | decide +kernel

theorem ok_root_2_10_0 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_2.v).add T3_2.v).add T4_10.v).add T5_0.v) T1_5 T2_2 T3_2 T4_10 T5_0 suffix4886 = some suffix5350 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_5 T2_2 T3_2 T4_10 T5_0 suffix4887 = some suffix5350
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5128)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5075)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4894)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4894)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4890)
            · exact ok_root_2_10_0_b0
            · exact ok_root_2_10_0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4894)
            · exact ok_root_2_10_0_b2
            · exact ok_root_2_10_0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5075)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4909)
            · exact ok_root_2_10_0_b4
            · exact ok_root_2_10_0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5075)
            · exact ok_root_2_10_0_b6
            · exact ok_root_2_10_0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5076)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5076)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5075)
            · exact ok_root_2_10_0_b8
            · exact ok_root_2_10_0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5076)
            · exact ok_root_2_10_0_b10
            · exact ok_root_2_10_0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5128)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5078)
            · exact ok_root_2_10_0_b12
            · exact ok_root_2_10_0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5128)
            · exact ok_root_2_10_0_b14
            · exact ok_root_2_10_0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5296)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5130)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5130)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5129)
            · exact ok_root_2_10_0_b16
            · exact ok_root_2_10_0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5130)
            · exact ok_root_2_10_0_b18
            · exact ok_root_2_10_0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5295)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5144)
            · exact ok_root_2_10_0_b20
            · exact ok_root_2_10_0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5295)
            · exact ok_root_2_10_0_b22
            · exact ok_root_2_10_0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5296)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5296)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5296)
            · exact ok_root_2_10_0_b24
            · exact ok_root_2_10_0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5296)
            · exact ok_root_2_10_0_b26
            · exact ok_root_2_10_0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5350)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5298)
            · exact ok_root_2_10_0_b28
            · exact ok_root_2_10_0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5350)
            · exact ok_root_2_10_0_b30
            · exact ok_root_2_10_0_b31

theorem ok_root_2_10_1 : run_root_2_10 T5_1 suffix5350 = some suffix5429 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_1 ([0, 0, 1397659415062749182, 1875031757675859966, 1443152714518240854, 1848810167043915774, 0, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 1042877979484725006, 2496247074627870718, 0, 9, 2470376351561723638, 0, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 1623850533881400934, 9, 0, 5, 5, 0, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 2541766719563636270, 5, 0, 0, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 1543551259301125278, 3406334198775848886, 4368238110930102302, 3976675839319226222] ++ tail) = some tail from by
      intro tail
      rfl) suffix5429
  | decide +kernel

theorem ok_root_2_10_2 : run_root_2_10 T5_2 suffix5429 = some suffix5429 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5429
  | decide +kernel

theorem ok_root_2_10_3 : run_root_2_10 T5_3 suffix5429 = some suffix5429 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5429
  | decide +kernel

theorem ok_root_2_10_4 : run_root_2_10 T5_4 suffix5429 = some suffix5429 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5429
  | decide +kernel

theorem ok_root_2_10_5 : run_root_2_10 T5_5 suffix5429 = some suffix5429 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5429
  | decide +kernel

theorem ok_root_2_10_6 : run_root_2_10 T5_6 suffix5429 = some suffix5429 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5429
  | decide +kernel

theorem ok_root_2_10_7 : run_root_2_10 T5_7 suffix5429 = some suffix5429 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5429
  | decide +kernel

theorem ok_root_2_10_8 : run_root_2_10 T5_8 suffix5429 = some suffix5429 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5429
  | decide +kernel

theorem ok_root_2_10_9 : run_root_2_10 T5_9 suffix5429 = some suffix5429 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5429
  | decide +kernel

theorem ok_root_2_10_10 : run_root_2_10 T5_10 suffix5429 = some suffix5430 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_10 ([3940655093860411226] ++ tail) = some tail from by
      intro tail
      rfl) suffix5430
  | decide +kernel

theorem ok_root_2_10_11 : run_root_2_10 T5_11 suffix5430 = some suffix5433 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_11 ([0, 4156827496939277170, 4607670678565112282] ++ tail) = some tail from by
      intro tail
      rfl) suffix5433
  | decide +kernel

theorem ok_root_2_10 : run_root_2 T4_10 suffix4886 = some suffix5433 := by
  have h12 : allH [] run_root_2_10 suffix5433 = some suffix5433 := rfl
  have h11 := prepend (f := run_root_2_10) ok_root_2_10_11 h12
  have h10 := prepend (f := run_root_2_10) ok_root_2_10_10 h11
  have h9 := prepend (f := run_root_2_10) ok_root_2_10_9 h10
  have h8 := prepend (f := run_root_2_10) ok_root_2_10_8 h9
  have h7 := prepend (f := run_root_2_10) ok_root_2_10_7 h8
  have h6 := prepend (f := run_root_2_10) ok_root_2_10_6 h7
  have h5 := prepend (f := run_root_2_10) ok_root_2_10_5 h6
  have h4 := prepend (f := run_root_2_10) ok_root_2_10_4 h5
  have h3 := prepend (f := run_root_2_10) ok_root_2_10_3 h4
  have h2 := prepend (f := run_root_2_10) ok_root_2_10_2 h3
  have h1 := prepend (f := run_root_2_10) ok_root_2_10_1 h2
  have h0 := prepend (f := run_root_2_10) ok_root_2_10_0 h1
  exact h0

theorem ok_root_2_11 : run_root_2 T4_11 suffix5433 = some suffix5433 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5433
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix67 = some suffix5433 := by
  have h12 : allH [] run_root_2 suffix5433 = some suffix5433 := rfl
  have h11 := prepend (f := run_root_2) ok_root_2_11 h12
  have h10 := prepend (f := run_root_2) ok_root_2_10 h11
  have h9 := prepend (f := run_root_2) ok_root_2_9 h10
  have h8 := prepend (f := run_root_2) ok_root_2_8 h9
  have h7 := prepend (f := run_root_2) ok_root_2_7 h8
  have h6 := prepend (f := run_root_2) ok_root_2_6 h7
  have h5 := prepend (f := run_root_2) ok_root_2_5 h6
  have h4 := prepend (f := run_root_2) ok_root_2_4 h5
  have h3 := prepend (f := run_root_2) ok_root_2_3 h4
  have h2 := prepend (f := run_root_2) ok_root_2_2 h3
  have h1 := prepend (f := run_root_2) ok_root_2_1 h2
  have h0 := prepend (f := run_root_2) ok_root_2_0 h1
  exact h0

noncomputable def run_root_3 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_5.v).add T2_2.v).add T3_3.v).add v.v) T1_5 T2_2 T3_3 v L5

theorem ok_root_3_0 : run_root_3 T4_0 suffix5433 = some suffix5433 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5433
  | decide +kernel

theorem ok_root_3_1 : run_root_3 T4_1 suffix5433 = some suffix5433 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5433
  | decide +kernel

theorem ok_root_3_2 : run_root_3 T4_2 suffix5433 = some suffix5434 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_2 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix5434
  | decide +kernel

theorem ok_root_3_3 : run_root_3 T4_3 suffix5434 = some suffix5464 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_3 ([17, 0, 17, 0, 2422943474553727770, 0, 2368900004495084694, 2531029342056041790, 17, 0, 17, 17, 1810453230038232270, 17, 17, 0, 2143719662500580614, 2287834386862509550, 1846481546180283814, 13, 2323864025401314414, 2495000536455597342, 2107690839737101494, 2260812651718200766, 2531029736904354322, 0, 2467978801294535902, 0, 3279939950209895426, 4210896446352870790] ++ tail) = some tail from by
      intro tail
      rfl) suffix5464
  | decide +kernel

theorem ok_root_3_4 : run_root_3 T4_4 suffix5464 = some suffix5475 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_4 ([0, 0, 2792238721123755826, 0, 0, 2215776998891547314, 2666768704199158698, 2540036558416259378, 3053445563483253330, 0, 3253446117872118186] ++ tail) = some tail from by
      intro tail
      rfl) suffix5475
  | decide +kernel

theorem ok_root_3_5 : run_root_3 T4_5 suffix5475 = some suffix5476 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_5 ([510179789118633890] ++ tail) = some tail from by
      intro tail
      rfl) suffix5476
  | decide +kernel

theorem ok_root_3_6 : run_root_3 T4_6 suffix5476 = some suffix5479 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_6 ([44336713995459210, 21, 7768816883930930] ++ tail) = some tail from by
      intro tail
      rfl) suffix5479
  | decide +kernel

theorem ok_root_3_7 : run_root_3 T4_7 suffix5479 = some suffix5483 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_7 ([8907326756443126, 8045842081634026, 8090818283582254, 647830492275200006] ++ tail) = some tail from by
      intro tail
      rfl) suffix5483
  | decide +kernel

theorem ok_root_3_8 : run_root_3 T4_8 suffix5483 = some suffix5493 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_8 ([0, 1705867666149879814, 305926331377463302, 1346134184031440902, 0, 8284418840626250, 288176166982201350, 918196613123407878, 1498870469933789190, 2011880305470701574] ++ tail) = some tail from by
      intro tail
      rfl) suffix5493
  | decide +kernel

noncomputable def run_root_3_9 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_2.v).add T3_3.v).add T4_9.v).add v.v) T1_5 T2_2 T3_3 T4_9 v

theorem ok_root_3_9_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_3.l.v).add T4_9.l.v).add T5_0.l.v) T1_5.l T2_2.l T3_3.l T4_9.l T5_0.l suffix5494 = some suffix5611 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_3.l.v).add T4_9.l.v).add T5_0.l.v) T1_5.l T2_2.l T3_3.l T4_9.l T5_0.l ([0, 0, 387, 123, 123, 123, 123, 123, 0, 387, 387, 387, 387, 387, 387, 0, 123, 123, 387, 123, 123, 387, 123, 123, 123, 123, 123, 123, 123, 123, 387, 123, 387, 123, 387, 123, 387, 123, 123, 123, 123, 123, 123, 123, 123, 123, 0, 123, 123, 123, 123, 2831766065467781126, 3780719117509972974, 0, 123, 123, 123, 123, 123, 123, 123, 123, 387, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 387, 123, 123, 123, 0, 123, 123, 2282284309478227974, 3371393754214400006, 0, 387, 123, 387, 123, 123, 387, 123, 387, 123, 387, 123, 123, 387, 123, 387, 387, 387, 2561542421722931206, 387, 387, 387, 123, 123, 387, 123, 0, 123, 123, 2138310133919211526, 123, 2750622871958831110, 3799349243101237334, 3209703748635934726, 2939268783252725766] ++ tail) = some tail from by
      intro tail
      rfl) suffix5611
  | decide +kernel

theorem ok_root_3_9_0_b1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_9.l.l.v).add T5_0.r.l.v) T1_5.l.l T2_2.l.l T3_3.l.l T4_9.l.l T5_0.r.l suffix5612 = some suffix5630 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_9.l.l.v).add T5_0.r.l.v) T1_5.l.l T2_2.l.l T3_3.l.l T4_9.l.l T5_0.r.l ([0, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123] ++ tail) = some tail from by
      intro tail
      rfl) suffix5630
  | decide +kernel

theorem ok_root_3_9_0_b1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_9.l.l.v).add T5_0.r.r.v) T1_5.l.l T2_2.l.l T3_3.l.l T4_9.l.l T5_0.r.r suffix5630 = some suffix5631 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_9.l.l.v).add T5_0.r.r.v) T1_5.l.l T2_2.l.l T3_3.l.l T4_9.l.l T5_0.r.r ([8381399654376562] ++ tail) = some tail from by
      intro tail
      rfl) suffix5631
  | decide +kernel

theorem ok_root_3_9_0_b1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_9.l.r.v).add T5_0.r.l.v) T1_5.l.l T2_2.l.l T3_3.l.l T4_9.l.r T5_0.r.l suffix5631 = some suffix5664 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_9.l.r.v).add T5_0.r.l.v) T1_5.l.l T2_2.l.l T3_3.l.l T4_9.l.r T5_0.r.l ([0, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123] ++ tail) = some tail from by
      intro tail
      rfl) suffix5664
  | decide +kernel

theorem ok_root_3_9_0_b1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_9.l.r.v).add T5_0.r.r.v) T1_5.l.l T2_2.l.l T3_3.l.l T4_9.l.r T5_0.r.r suffix5664 = some suffix5694 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_9.l.r.v).add T5_0.r.r.v) T1_5.l.l T2_2.l.l T3_3.l.l T4_9.l.r T5_0.r.r ([0, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123] ++ tail) = some tail from by
      intro tail
      rfl) suffix5694
  | decide +kernel

theorem ok_root_3_9_0_b1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_9.l.l.v).add T5_0.r.l.v) T1_5.l.l T2_2.l.l T3_3.l.r T4_9.l.l T5_0.r.l suffix5694 = some suffix5695 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_9.l.l.v).add T5_0.r.l.v) T1_5.l.l T2_2.l.l T3_3.l.r T4_9.l.l T5_0.r.l ([701856371433832454] ++ tail) = some tail from by
      intro tail
      rfl) suffix5695
  | decide +kernel

theorem ok_root_3_9_0_b1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_9.l.l.v).add T5_0.r.r.v) T1_5.l.l T2_2.l.l T3_3.l.r T4_9.l.l T5_0.r.r suffix5695 = some suffix5696 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_9.l.l.v).add T5_0.r.r.v) T1_5.l.l T2_2.l.l T3_3.l.r T4_9.l.l T5_0.r.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix5696
  | decide +kernel

theorem ok_root_3_9_0_b1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_9.l.r.v).add T5_0.r.l.v) T1_5.l.l T2_2.l.l T3_3.l.r T4_9.l.r T5_0.r.l suffix5696 = some suffix5715 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_9.l.r.v).add T5_0.r.l.v) T1_5.l.l T2_2.l.l T3_3.l.r T4_9.l.r T5_0.r.l ([0, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123] ++ tail) = some tail from by
      intro tail
      rfl) suffix5715
  | decide +kernel

theorem ok_root_3_9_0_b1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_9.l.r.v).add T5_0.r.r.v) T1_5.l.l T2_2.l.l T3_3.l.r T4_9.l.r T5_0.r.r suffix5715 = some suffix5729 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_9.l.r.v).add T5_0.r.r.v) T1_5.l.l T2_2.l.l T3_3.l.r T4_9.l.r T5_0.r.r ([0, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123] ++ tail) = some tail from by
      intro tail
      rfl) suffix5729
  | decide +kernel

theorem ok_root_3_9_0_b1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_9.l.l.v).add T5_0.r.l.v) T1_5.l.l T2_2.l.r T3_3.l.l T4_9.l.l T5_0.r.l suffix5729 = some suffix5746 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_9.l.l.v).add T5_0.r.l.v) T1_5.l.l T2_2.l.r T3_3.l.l T4_9.l.l T5_0.r.l ([0, 123, 123, 123, 123, 123, 2471874340571627526, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123] ++ tail) = some tail from by
      intro tail
      rfl) suffix5746
  | decide +kernel

theorem ok_root_3_9_0_b1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_9.l.l.v).add T5_0.r.r.v) T1_5.l.l T2_2.l.r T3_3.l.l T4_9.l.l T5_0.r.r suffix5746 = some suffix5747 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_9.l.l.v).add T5_0.r.r.v) T1_5.l.l T2_2.l.r T3_3.l.l T4_9.l.l T5_0.r.r ([162127742453318022] ++ tail) = some tail from by
      intro tail
      rfl) suffix5747
  | decide +kernel

theorem ok_root_3_9_0_b1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_9.l.r.v).add T5_0.r.l.v) T1_5.l.l T2_2.l.r T3_3.l.l T4_9.l.r T5_0.r.l suffix5747 = some suffix5780 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_9.l.r.v).add T5_0.r.l.v) T1_5.l.l T2_2.l.r T3_3.l.l T4_9.l.r T5_0.r.l ([0, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123] ++ tail) = some tail from by
      intro tail
      rfl) suffix5780
  | decide +kernel

theorem ok_root_3_9_0_b1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_9.l.r.v).add T5_0.r.r.v) T1_5.l.l T2_2.l.r T3_3.l.l T4_9.l.r T5_0.r.r suffix5780 = some suffix5813 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_9.l.r.v).add T5_0.r.r.v) T1_5.l.l T2_2.l.r T3_3.l.l T4_9.l.r T5_0.r.r ([0, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123] ++ tail) = some tail from by
      intro tail
      rfl) suffix5813
  | decide +kernel

theorem ok_root_3_9_0_b1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_9.l.l.v).add T5_0.r.l.v) T1_5.l.l T2_2.l.r T3_3.l.r T4_9.l.l T5_0.r.l suffix5813 = some suffix5814 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_9.l.l.v).add T5_0.r.l.v) T1_5.l.l T2_2.l.r T3_3.l.r T4_9.l.l T5_0.r.l ([1678960760839938054] ++ tail) = some tail from by
      intro tail
      rfl) suffix5814
  | decide +kernel

theorem ok_root_3_9_0_b1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_9.l.l.v).add T5_0.r.r.v) T1_5.l.l T2_2.l.r T3_3.l.r T4_9.l.l T5_0.r.r suffix5814 = some suffix5815 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_9.l.l.v).add T5_0.r.r.v) T1_5.l.l T2_2.l.r T3_3.l.r T4_9.l.l T5_0.r.r ([260987572953317382] ++ tail) = some tail from by
      intro tail
      rfl) suffix5815
  | decide +kernel

theorem ok_root_3_9_0_b1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_9.l.r.v).add T5_0.r.l.v) T1_5.l.l T2_2.l.r T3_3.l.r T4_9.l.r T5_0.r.l suffix5815 = some suffix5834 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_9.l.r.v).add T5_0.r.l.v) T1_5.l.l T2_2.l.r T3_3.l.r T4_9.l.r T5_0.r.l ([0, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123] ++ tail) = some tail from by
      intro tail
      rfl) suffix5834
  | decide +kernel

theorem ok_root_3_9_0_b1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_9.l.r.v).add T5_0.r.r.v) T1_5.l.l T2_2.l.r T3_3.l.r T4_9.l.r T5_0.r.r suffix5834 = some suffix5862 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_9.l.r.v).add T5_0.r.r.v) T1_5.l.l T2_2.l.r T3_3.l.r T4_9.l.r T5_0.r.r ([0, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123] ++ tail) = some tail from by
      intro tail
      rfl) suffix5862
  | decide +kernel

theorem ok_root_3_9_0_b1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_9.l.l.v).add T5_0.r.l.v) T1_5.l.r T2_2.l.l T3_3.l.l T4_9.l.l T5_0.r.l suffix5862 = some suffix5863 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_9.l.l.v).add T5_0.r.l.v) T1_5.l.r T2_2.l.l T3_3.l.l T4_9.l.l T5_0.r.l ([1508043981188055046] ++ tail) = some tail from by
      intro tail
      rfl) suffix5863
  | decide +kernel

theorem ok_root_3_9_0_b1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_9.l.l.v).add T5_0.r.r.v) T1_5.l.r T2_2.l.l T3_3.l.l T4_9.l.l T5_0.r.r suffix5863 = some suffix5864 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_9.l.l.v).add T5_0.r.r.v) T1_5.l.r T2_2.l.l T3_3.l.l T4_9.l.l T5_0.r.r ([324213787586109446] ++ tail) = some tail from by
      intro tail
      rfl) suffix5864
  | decide +kernel

theorem ok_root_3_9_0_b1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_9.l.r.v).add T5_0.r.l.v) T1_5.l.r T2_2.l.l T3_3.l.l T4_9.l.r T5_0.r.l suffix5864 = some suffix5897 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_9.l.r.v).add T5_0.r.l.v) T1_5.l.r T2_2.l.l T3_3.l.l T4_9.l.r T5_0.r.l ([0, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 387, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123] ++ tail) = some tail from by
      intro tail
      rfl) suffix5897
  | decide +kernel

theorem ok_root_3_9_0_b1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_9.l.r.v).add T5_0.r.r.v) T1_5.l.r T2_2.l.l T3_3.l.l T4_9.l.r T5_0.r.r suffix5897 = some suffix5926 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_9.l.r.v).add T5_0.r.r.v) T1_5.l.r T2_2.l.l T3_3.l.l T4_9.l.r T5_0.r.r ([0, 123, 21, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 576459399267921990, 123, 8830650065097446, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123] ++ tail) = some tail from by
      intro tail
      rfl) suffix5926
  | decide +kernel

theorem ok_root_3_9_0_b1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_9.l.l.v).add T5_0.r.l.v) T1_5.l.r T2_2.l.l T3_3.l.r T4_9.l.l T5_0.r.l suffix5926 = some suffix5927 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_9.l.l.v).add T5_0.r.l.v) T1_5.l.r T2_2.l.l T3_3.l.r T4_9.l.l T5_0.r.l ([1561832441933668358] ++ tail) = some tail from by
      intro tail
      rfl) suffix5927
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay05_02
