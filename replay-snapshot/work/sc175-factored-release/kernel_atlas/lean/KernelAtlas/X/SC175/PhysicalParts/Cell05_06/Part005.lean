import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell05_06.Part004

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay05_06
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_1_0_4 : run_root_1_0 T5_4 suffix6875 = some suffix6928 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_0 T5_4 ([0, 977279060928905606, 0, 774615960968741774, 1679838588141110378, 1238257921250140166, 0, 3426623192515530758, 3799141898099102826, 0, 1157185603800929486, 1570478268069758798, 5, 5, 931399250527986386, 0, 847, 847, 3744606078847947994, 3600129976315156154, 3854693245607022598, 2017464555386442902, 3916340861088044146, 5, 1477178972076503138, 1778044283615126222, 4069410849951846966, 3825802658875184330, 0, 940504558299533318, 0, 3099703340804608574, 3870566474733064934, 3680948762705925490, 2921308977576329222, 3119080479719964678, 4060324709383016454, 3978749528307143318, 4041624327916040198, 2796151943236345862, 0, 4062244950237368414, 4051712466336355402, 3165079187486261254, 3399345352859664390, 4151020940480139270, 4240820117023232438, 4142264060434051078, 0, 3047567757456089094, 4042494728112386054, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix6928
  | decide +kernel

theorem ok_root_1_0_5 : run_root_1_0 T5_5 suffix6928 = some suffix6929 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_0 T5_5 ([2597590571795763206] ++ tail) = some tail from by
      intro tail
      rfl) suffix6929
  | decide +kernel

theorem ok_root_1_0_6 : run_root_1_0 T5_6 suffix6929 = some suffix6929 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_0 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6929
  | decide +kernel

theorem ok_root_1_0_7 : run_root_1_0 T5_7 suffix6929 = some suffix6929 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_0 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6929
  | decide +kernel

theorem ok_root_1_0_8 : run_root_1_0 T5_8 suffix6929 = some suffix6929 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_0 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6929
  | decide +kernel

theorem ok_root_1_0_9 : run_root_1_0 T5_9 suffix6929 = some suffix6929 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_0 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6929
  | decide +kernel

theorem ok_root_1_0_10 : run_root_1_0 T5_10 suffix6929 = some suffix6929 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_0 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6929
  | decide +kernel

theorem ok_root_1_0_11 : run_root_1_0 T5_11 suffix6929 = some suffix6929 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_0 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6929
  | decide +kernel

theorem ok_root_1_0 : run_root_1 T4_0 suffix31 = some suffix6929 := by
  have h12 : allH [] run_root_1_0 suffix6929 = some suffix6929 := rfl
  have h11 := prepend (f := run_root_1_0) ok_root_1_0_11 h12
  have h10 := prepend (f := run_root_1_0) ok_root_1_0_10 h11
  have h9 := prepend (f := run_root_1_0) ok_root_1_0_9 h10
  have h8 := prepend (f := run_root_1_0) ok_root_1_0_8 h9
  have h7 := prepend (f := run_root_1_0) ok_root_1_0_7 h8
  have h6 := prepend (f := run_root_1_0) ok_root_1_0_6 h7
  have h5 := prepend (f := run_root_1_0) ok_root_1_0_5 h6
  have h4 := prepend (f := run_root_1_0) ok_root_1_0_4 h5
  have h3 := prepend (f := run_root_1_0) ok_root_1_0_3 h4
  have h2 := prepend (f := run_root_1_0) ok_root_1_0_2 h3
  have h1 := prepend (f := run_root_1_0) ok_root_1_0_1 h2
  have h0 := prepend (f := run_root_1_0) ok_root_1_0_0 h1
  exact h0

noncomputable def run_root_1_1 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_6.v).add T3_1.v).add T4_1.v).add v.v) T1_5 T2_6 T3_1 T4_1 v

theorem ok_root_1_1_0 : run_root_1_1 T5_0 suffix6929 = some suffix6929 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_1 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6929
  | decide +kernel

theorem ok_root_1_1_1 : run_root_1_1 T5_1 suffix6929 = some suffix6929 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_1 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6929
  | decide +kernel

theorem ok_root_1_1_2 : run_root_1_1 T5_2 suffix6929 = some suffix6958 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_1 T5_2 ([0, 0, 13, 13, 1550307004553526670, 1902700480634960570, 0, 2567733878498455550, 2576064650837913054, 3553347444660673458, 0, 0, 1459171054726036742, 17, 1811854432489380202, 1919110426512062138, 2549261697155529722, 0, 2558050982527388450, 17, 17, 0, 423, 423, 4608107638077634562, 3017418514004190794, 2936352844315953754, 3334449338481783614, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix6958
  | decide +kernel

theorem ok_root_1_1_3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_1.l.v).add T4_1.l.v).add T5_3.l.v) T1_5.l T2_6.l T3_1.l T4_1.l T5_3.l suffix6959 = some suffix7072 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_1.l.v).add T4_1.l.v).add T5_3.l.v) T1_5.l T2_6.l T3_1.l T4_1.l T5_3.l ([0, 13, 3248784188561562566, 0, 423, 847, 423, 847, 423, 847, 423, 847, 847, 423, 423, 13, 1105378629090057178, 853273807123200954, 0, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 0, 423, 847, 423, 423, 423, 806307653498015742, 423, 77559558427164286, 423, 423, 423, 833171153557950382, 423, 847, 423, 423, 423, 581663649579736950, 423, 847, 13, 423, 423, 423, 423, 1459997517800472158, 1270793557177851574, 13, 0, 847, 423, 423, 847, 13, 1254753880541534618, 0, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 0, 423, 847, 423, 423, 423, 423, 423, 847, 13, 13, 423, 423, 423, 423, 847, 423, 423, 13, 423, 847, 423, 423, 423, 423, 13, 1686342981079079810] ++ tail) = some tail from by
      intro tail
      rfl) suffix7072
  | decide +kernel

theorem ok_root_1_1_3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_1.l.v).add T4_1.l.v).add T5_3.r.v) T1_5.l T2_6.l T3_1.l T4_1.l T5_3.r suffix7072 = some suffix7137 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_1.l.v).add T4_1.l.v).add T5_3.r.v) T1_5.l T2_6.l T3_1.l T4_1.l T5_3.r ([0, 0, 847, 847, 847, 847, 847, 847, 1227028596387007798, 0, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 807508243112381462, 0, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 2137996417427433170, 1043216639593109802, 0, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 0, 847, 847, 847, 847, 1551322953418754882] ++ tail) = some tail from by
      intro tail
      rfl) suffix7137
  | decide +kernel

theorem ok_root_1_1_3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_1.l.v).add T4_1.r.v).add T5_3.l.v) T1_5.l T2_6.l T3_1.l T4_1.r T5_3.l suffix7137 = some suffix7138 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_1.l.v).add T4_1.r.v).add T5_3.l.v) T1_5.l T2_6.l T3_1.l T4_1.r T5_3.l ([2388781377478413210] ++ tail) = some tail from by
      intro tail
      rfl) suffix7138
  | decide +kernel

theorem ok_root_1_1_3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_1.l.v).add T4_1.r.v).add T5_3.r.v) T1_5.l T2_6.l T3_1.l T4_1.r T5_3.r suffix7138 = some suffix7138 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_1.l.v).add T4_1.r.v).add T5_3.r.v) T1_5.l T2_6.l T3_1.l T4_1.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7138
  | decide +kernel

theorem ok_root_1_1_3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_1.r.v).add T4_1.l.v).add T5_3.l.v) T1_5.l T2_6.l T3_1.r T4_1.l T5_3.l suffix7138 = some suffix7383 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_1.r.v).add T4_1.l.v).add T5_3.l.v) T1_5.l T2_6.l T3_1.r T4_1.l T5_3.l ([0, 0, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 0, 423, 847, 423, 3071462147608468966, 423, 423, 423, 423, 2702166789236374958, 423, 847, 423, 847, 423, 423, 423, 1702498110537535486, 423, 423, 423, 423, 2549543988349923326, 3770188678060579902, 3617462209447205602, 0, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 0, 423, 423, 423, 1828467585664626334, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 2377906293292592702, 2440956937384758814, 3814556558197611354, 3697946791640046146, 3440757505981070366, 0, 423, 423, 423, 423, 0, 423, 847, 423, 847, 423, 423, 423, 423, 423, 423, 423, 423, 423, 847, 847, 423, 423, 13, 423, 423, 423, 2875099768606436998, 4176537259698297530, 0, 3735000470054246714, 423, 423, 423, 423, 423, 3960743486805776354, 423, 423, 423, 423, 0, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 0, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 2810646397477703414, 4243754251288119754, 0, 423, 423, 423, 423, 423, 423, 0, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 0, 423, 423, 423, 423, 423, 423, 423, 423] ++ tail) = some tail from by
      intro tail
      rfl) suffix7383
  | decide +kernel

theorem ok_root_1_1_3_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_1.l.l.v).add T5_3.r.l.v) T1_5.l.l T2_6.l.l T3_1.r.l T4_1.l.l T5_3.r.l suffix7384 = some suffix7404 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_1.l.l.v).add T5_3.r.l.v) T1_5.l.l T2_6.l.l T3_1.r.l T4_1.l.l T5_3.r.l ([0, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847] ++ tail) = some tail from by
      intro tail
      rfl) suffix7404
  | decide +kernel

theorem ok_root_1_1_3_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_1.l.l.v).add T5_3.r.r.v) T1_5.l.l T2_6.l.l T3_1.r.l T4_1.l.l T5_3.r.r suffix7404 = some suffix7409 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_1.l.l.v).add T5_3.r.r.v) T1_5.l.l T2_6.l.l T3_1.r.l T4_1.l.l T5_3.r.r ([0, 847, 847, 847, 847] ++ tail) = some tail from by
      intro tail
      rfl) suffix7409
  | decide +kernel

theorem ok_root_1_1_3_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_1.l.r.v).add T5_3.r.l.v) T1_5.l.l T2_6.l.l T3_1.r.l T4_1.l.r T5_3.r.l suffix7409 = some suffix7409 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_1.l.r.v).add T5_3.r.l.v) T1_5.l.l T2_6.l.l T3_1.r.l T4_1.l.r T5_3.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7409
  | decide +kernel

theorem ok_root_1_1_3_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_1.l.r.v).add T5_3.r.r.v) T1_5.l.l T2_6.l.l T3_1.r.l T4_1.l.r T5_3.r.r suffix7409 = some suffix7409 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_1.l.r.v).add T5_3.r.r.v) T1_5.l.l T2_6.l.l T3_1.r.l T4_1.l.r T5_3.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7409
  | decide +kernel

theorem ok_root_1_1_3_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_1.l.l.v).add T5_3.r.l.v) T1_5.l.l T2_6.l.l T3_1.r.r T4_1.l.l T5_3.r.l suffix7409 = some suffix7410 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_1.l.l.v).add T5_3.r.l.v) T1_5.l.l T2_6.l.l T3_1.r.r T4_1.l.l T5_3.r.l ([3527658540720200186] ++ tail) = some tail from by
      intro tail
      rfl) suffix7410
  | decide +kernel

theorem ok_root_1_1_3_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_1.l.l.v).add T5_3.r.r.v) T1_5.l.l T2_6.l.l T3_1.r.r T4_1.l.l T5_3.r.r suffix7410 = some suffix7411 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_1.l.l.v).add T5_3.r.r.v) T1_5.l.l T2_6.l.l T3_1.r.r T4_1.l.l T5_3.r.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix7411
  | decide +kernel

theorem ok_root_1_1_3_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_1.l.r.v).add T5_3.r.l.v) T1_5.l.l T2_6.l.l T3_1.r.r T4_1.l.r T5_3.r.l suffix7411 = some suffix7411 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_1.l.r.v).add T5_3.r.l.v) T1_5.l.l T2_6.l.l T3_1.r.r T4_1.l.r T5_3.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7411
  | decide +kernel

theorem ok_root_1_1_3_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_1.l.r.v).add T5_3.r.r.v) T1_5.l.l T2_6.l.l T3_1.r.r T4_1.l.r T5_3.r.r suffix7411 = some suffix7411 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_1.l.r.v).add T5_3.r.r.v) T1_5.l.l T2_6.l.l T3_1.r.r T4_1.l.r T5_3.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7411
  | decide +kernel

theorem ok_root_1_1_3_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_1.l.l.v).add T5_3.r.l.v) T1_5.l.l T2_6.l.r T3_1.r.l T4_1.l.l T5_3.r.l suffix7411 = some suffix7442 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_1.l.l.v).add T5_3.r.l.v) T1_5.l.l T2_6.l.r T3_1.r.l T4_1.l.l T5_3.r.l ([0, 847, 847, 847, 739, 739, 2693159667307846974, 847, 847, 847, 1855489372398964246, 739, 739, 2621102056106974454, 847, 423, 847, 847, 847, 423, 847, 847, 847, 423, 847, 847, 847, 423, 847, 423, 847] ++ tail) = some tail from by
      intro tail
      rfl) suffix7442
  | decide +kernel

theorem ok_root_1_1_3_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_1.l.l.v).add T5_3.r.r.v) T1_5.l.l T2_6.l.r T3_1.r.l T4_1.l.l T5_3.r.r suffix7442 = some suffix7453 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_1.l.l.v).add T5_3.r.r.v) T1_5.l.l T2_6.l.r T3_1.r.l T4_1.l.l T5_3.r.r ([0, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847] ++ tail) = some tail from by
      intro tail
      rfl) suffix7453
  | decide +kernel

theorem ok_root_1_1_3_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_1.l.r.v).add T5_3.r.l.v) T1_5.l.l T2_6.l.r T3_1.r.l T4_1.l.r T5_3.r.l suffix7453 = some suffix7454 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_1.l.r.v).add T5_3.r.l.v) T1_5.l.l T2_6.l.r T3_1.r.l T4_1.l.r T5_3.r.l ([2522022005798088166] ++ tail) = some tail from by
      intro tail
      rfl) suffix7454
  | decide +kernel

theorem ok_root_1_1_3_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_1.l.r.v).add T5_3.r.r.v) T1_5.l.l T2_6.l.r T3_1.r.l T4_1.l.r T5_3.r.r suffix7454 = some suffix7454 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_1.l.r.v).add T5_3.r.r.v) T1_5.l.l T2_6.l.r T3_1.r.l T4_1.l.r T5_3.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7454
  | decide +kernel

theorem ok_root_1_1_3_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_1.l.l.v).add T5_3.r.l.v) T1_5.l.l T2_6.l.r T3_1.r.r T4_1.l.l T5_3.r.l suffix7454 = some suffix7455 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_1.l.l.v).add T5_3.r.l.v) T1_5.l.l T2_6.l.r T3_1.r.r T4_1.l.l T5_3.r.l ([3581240216511322474] ++ tail) = some tail from by
      intro tail
      rfl) suffix7455
  | decide +kernel

theorem ok_root_1_1_3_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_1.l.l.v).add T5_3.r.r.v) T1_5.l.l T2_6.l.r T3_1.r.r T4_1.l.l T5_3.r.r suffix7455 = some suffix7456 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_1.l.l.v).add T5_3.r.r.v) T1_5.l.l T2_6.l.r T3_1.r.r T4_1.l.l T5_3.r.r ([3509486070469236938] ++ tail) = some tail from by
      intro tail
      rfl) suffix7456
  | decide +kernel

theorem ok_root_1_1_3_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_1.l.r.v).add T5_3.r.l.v) T1_5.l.l T2_6.l.r T3_1.r.r T4_1.l.r T5_3.r.l suffix7456 = some suffix7457 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_1.l.r.v).add T5_3.r.l.v) T1_5.l.l T2_6.l.r T3_1.r.r T4_1.l.r T5_3.r.l ([3441135832419801930] ++ tail) = some tail from by
      intro tail
      rfl) suffix7457
  | decide +kernel

theorem ok_root_1_1_3_b5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_1.l.r.v).add T5_3.r.r.v) T1_5.l.l T2_6.l.r T3_1.r.r T4_1.l.r T5_3.r.r suffix7457 = some suffix7458 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_1.l.r.v).add T5_3.r.r.v) T1_5.l.l T2_6.l.r T3_1.r.r T4_1.l.r T5_3.r.r ([3387514857833110114] ++ tail) = some tail from by
      intro tail
      rfl) suffix7458
  | decide +kernel

theorem ok_root_1_1_3_b5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_1.l.l.v).add T5_3.r.l.v) T1_5.l.r T2_6.l.l T3_1.r.l T4_1.l.l T5_3.r.l suffix7458 = some suffix7483 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_1.l.l.v).add T5_3.r.l.v) T1_5.l.r T2_6.l.l T3_1.r.l T4_1.l.l T5_3.r.l ([0, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847] ++ tail) = some tail from by
      intro tail
      rfl) suffix7483
  | decide +kernel

theorem ok_root_1_1_3_b5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_1.l.l.v).add T5_3.r.r.v) T1_5.l.r T2_6.l.l T3_1.r.l T4_1.l.l T5_3.r.r suffix7483 = some suffix7499 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_1.l.l.v).add T5_3.r.r.v) T1_5.l.r T2_6.l.l T3_1.r.l T4_1.l.l T5_3.r.r ([0, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847] ++ tail) = some tail from by
      intro tail
      rfl) suffix7499
  | decide +kernel

theorem ok_root_1_1_3_b5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_1.l.r.v).add T5_3.r.l.v) T1_5.l.r T2_6.l.l T3_1.r.l T4_1.l.r T5_3.r.l suffix7499 = some suffix7500 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_1.l.r.v).add T5_3.r.l.v) T1_5.l.r T2_6.l.l T3_1.r.l T4_1.l.r T5_3.r.l ([3244412530768494374] ++ tail) = some tail from by
      intro tail
      rfl) suffix7500
  | decide +kernel

theorem ok_root_1_1_3_b5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_1.l.r.v).add T5_3.r.r.v) T1_5.l.r T2_6.l.l T3_1.r.l T4_1.l.r T5_3.r.r suffix7500 = some suffix7501 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_1.l.r.v).add T5_3.r.r.v) T1_5.l.r T2_6.l.l T3_1.r.l T4_1.l.r T5_3.r.r ([3343712544018668734] ++ tail) = some tail from by
      intro tail
      rfl) suffix7501
  | decide +kernel

theorem ok_root_1_1_3_b5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_1.l.l.v).add T5_3.r.l.v) T1_5.l.r T2_6.l.l T3_1.r.r T4_1.l.l T5_3.r.l suffix7501 = some suffix7525 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_1.l.l.v).add T5_3.r.l.v) T1_5.l.r T2_6.l.l T3_1.r.r T4_1.l.l T5_3.r.l ([0, 847, 847, 5, 5, 847, 847, 847, 847, 847, 847, 5, 5, 847, 847, 5, 847, 847, 847, 847, 847, 847, 5, 847] ++ tail) = some tail from by
      intro tail
      rfl) suffix7525
  | decide +kernel

theorem ok_root_1_1_3_b5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_1.l.l.v).add T5_3.r.r.v) T1_5.l.r T2_6.l.l T3_1.r.r T4_1.l.l T5_3.r.r suffix7525 = some suffix7526 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_1.l.l.v).add T5_3.r.r.v) T1_5.l.r T2_6.l.l T3_1.r.r T4_1.l.l T5_3.r.r ([3654498167438710826] ++ tail) = some tail from by
      intro tail
      rfl) suffix7526
  | decide +kernel

theorem ok_root_1_1_3_b5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_1.l.r.v).add T5_3.r.l.v) T1_5.l.r T2_6.l.l T3_1.r.r T4_1.l.r T5_3.r.l suffix7526 = some suffix7527 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_1.l.r.v).add T5_3.r.l.v) T1_5.l.r T2_6.l.l T3_1.r.r T4_1.l.r T5_3.r.l ([3600058787131562586] ++ tail) = some tail from by
      intro tail
      rfl) suffix7527
  | decide +kernel

theorem ok_root_1_1_3_b5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_1.l.r.v).add T5_3.r.r.v) T1_5.l.r T2_6.l.l T3_1.r.r T4_1.l.r T5_3.r.r suffix7527 = some suffix7528 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_1.l.r.v).add T5_3.r.r.v) T1_5.l.r T2_6.l.l T3_1.r.r T4_1.l.r T5_3.r.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix7528
  | decide +kernel

theorem ok_root_1_1_3_b5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_1.l.l.v).add T5_3.r.l.v) T1_5.l.r T2_6.l.r T3_1.r.l T4_1.l.l T5_3.r.l suffix7528 = some suffix7561 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_1.l.l.v).add T5_3.r.l.v) T1_5.l.r T2_6.l.r T3_1.r.l T4_1.l.l T5_3.r.l ([0, 423, 847, 847, 847, 423, 847, 423, 847, 423, 847, 423, 847, 423, 847, 423, 847, 423, 847, 847, 847, 423, 847, 423, 847, 423, 847, 423, 847, 423, 847, 423, 847] ++ tail) = some tail from by
      intro tail
      rfl) suffix7561
  | decide +kernel

theorem ok_root_1_1_3_b5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_1.l.l.v).add T5_3.r.r.v) T1_5.l.r T2_6.l.r T3_1.r.l T4_1.l.l T5_3.r.r suffix7561 = some suffix7591 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_1.l.l.v).add T5_3.r.r.v) T1_5.l.r T2_6.l.r T3_1.r.l T4_1.l.l T5_3.r.r ([0, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847] ++ tail) = some tail from by
      intro tail
      rfl) suffix7591
  | decide +kernel

theorem ok_root_1_1_3_b5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_1.l.r.v).add T5_3.r.l.v) T1_5.l.r T2_6.l.r T3_1.r.l T4_1.l.r T5_3.r.l suffix7591 = some suffix7607 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_1.l.r.v).add T5_3.r.l.v) T1_5.l.r T2_6.l.r T3_1.r.l T4_1.l.r T5_3.r.l ([0, 1531369893308420094, 2864296384436551158, 847, 1522222278704697118, 847, 2720181222147554630, 847, 13, 847, 4307433566851811626, 847, 3667808105486800586, 847, 423, 847] ++ tail) = some tail from by
      intro tail
      rfl) suffix7607
  | decide +kernel

theorem ok_root_1_1_3_b5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_1.l.r.v).add T5_3.r.r.v) T1_5.l.r T2_6.l.r T3_1.r.l T4_1.l.r T5_3.r.r suffix7607 = some suffix7613 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_1.l.r.v).add T5_3.r.r.v) T1_5.l.r T2_6.l.r T3_1.r.l T4_1.l.r T5_3.r.r ([0, 847, 847, 847, 847, 847] ++ tail) = some tail from by
      intro tail
      rfl) suffix7613
  | decide +kernel

theorem ok_root_1_1_3_b5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_1.l.l.v).add T5_3.r.l.v) T1_5.l.r T2_6.l.r T3_1.r.r T4_1.l.l T5_3.r.l suffix7613 = some suffix7646 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_1.l.l.v).add T5_3.r.l.v) T1_5.l.r T2_6.l.r T3_1.r.r T4_1.l.l T5_3.r.l ([0, 423, 847, 423, 847, 423, 847, 3626553576924387658, 847, 423, 847, 423, 847, 423, 847, 423, 847, 423, 847, 423, 847, 423, 847, 423, 847, 423, 423, 423, 847, 423, 847, 423, 847] ++ tail) = some tail from by
      intro tail
      rfl) suffix7646
  | decide +kernel

theorem ok_root_1_1_3_b5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_1.l.l.v).add T5_3.r.r.v) T1_5.l.r T2_6.l.r T3_1.r.r T4_1.l.l T5_3.r.r suffix7646 = some suffix7678 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_1.l.l.v).add T5_3.r.r.v) T1_5.l.r T2_6.l.r T3_1.r.r T4_1.l.l T5_3.r.r ([0, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847] ++ tail) = some tail from by
      intro tail
      rfl) suffix7678
  | decide +kernel

theorem ok_root_1_1_3_b5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_1.l.r.v).add T5_3.r.l.v) T1_5.l.r T2_6.l.r T3_1.r.r T4_1.l.r T5_3.r.l suffix7678 = some suffix7679 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_1.l.r.v).add T5_3.r.l.v) T1_5.l.r T2_6.l.r T3_1.r.r T4_1.l.r T5_3.r.l ([4608414498452159222] ++ tail) = some tail from by
      intro tail
      rfl) suffix7679
  | decide +kernel

theorem ok_root_1_1_3_b5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_1.l.r.v).add T5_3.r.r.v) T1_5.l.r T2_6.l.r T3_1.r.r T4_1.l.r T5_3.r.r suffix7679 = some suffix7680 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_1.l.r.v).add T5_3.r.r.v) T1_5.l.r T2_6.l.r T3_1.r.r T4_1.l.r T5_3.r.r ([3554741702730193162] ++ tail) = some tail from by
      intro tail
      rfl) suffix7680
  | decide +kernel

theorem ok_root_1_1_3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_1.r.v).add T4_1.l.v).add T5_3.r.v) T1_5.l T2_6.l T3_1.r T4_1.l T5_3.r suffix7383 = some suffix7680 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_6.l T3_1.r T4_1.l T5_3.r suffix7384 = some suffix7680
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7458)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7411)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7409)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7409)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7404)
            · exact ok_root_1_1_3_b5_b0
            · exact ok_root_1_1_3_b5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7409)
            · exact ok_root_1_1_3_b5_b2
            · exact ok_root_1_1_3_b5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7411)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7410)
            · exact ok_root_1_1_3_b5_b4
            · exact ok_root_1_1_3_b5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7411)
            · exact ok_root_1_1_3_b5_b6
            · exact ok_root_1_1_3_b5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7454)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7453)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7442)
            · exact ok_root_1_1_3_b5_b8
            · exact ok_root_1_1_3_b5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7454)
            · exact ok_root_1_1_3_b5_b10
            · exact ok_root_1_1_3_b5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7456)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7455)
            · exact ok_root_1_1_3_b5_b12
            · exact ok_root_1_1_3_b5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7457)
            · exact ok_root_1_1_3_b5_b14
            · exact ok_root_1_1_3_b5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7528)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7501)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7499)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7483)
            · exact ok_root_1_1_3_b5_b16
            · exact ok_root_1_1_3_b5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7500)
            · exact ok_root_1_1_3_b5_b18
            · exact ok_root_1_1_3_b5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7526)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7525)
            · exact ok_root_1_1_3_b5_b20
            · exact ok_root_1_1_3_b5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7527)
            · exact ok_root_1_1_3_b5_b22
            · exact ok_root_1_1_3_b5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7613)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7591)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7561)
            · exact ok_root_1_1_3_b5_b24
            · exact ok_root_1_1_3_b5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7607)
            · exact ok_root_1_1_3_b5_b26
            · exact ok_root_1_1_3_b5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7678)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7646)
            · exact ok_root_1_1_3_b5_b28
            · exact ok_root_1_1_3_b5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7679)
            · exact ok_root_1_1_3_b5_b30
            · exact ok_root_1_1_3_b5_b31

theorem ok_root_1_1_3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_1.r.v).add T4_1.r.v).add T5_3.l.v) T1_5.l T2_6.l T3_1.r T4_1.r T5_3.l suffix7680 = some suffix7681 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_1.r.v).add T4_1.r.v).add T5_3.l.v) T1_5.l T2_6.l T3_1.r T4_1.r T5_3.l ([3805994691994136014] ++ tail) = some tail from by
      intro tail
      rfl) suffix7681
  | decide +kernel

theorem ok_root_1_1_3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_1.r.v).add T4_1.r.v).add T5_3.r.v) T1_5.l T2_6.l T3_1.r T4_1.r T5_3.r suffix7681 = some suffix7682 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_1.r.v).add T4_1.r.v).add T5_3.r.v) T1_5.l T2_6.l T3_1.r T4_1.r T5_3.r ([3933130152107580090] ++ tail) = some tail from by
      intro tail
      rfl) suffix7682
  | decide +kernel

theorem ok_root_1_1_3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_1.l.v).add T4_1.l.v).add T5_3.l.v) T1_5.l T2_6.r T3_1.l T4_1.l T5_3.l suffix7682 = some suffix7767 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_1.l.v).add T4_1.l.v).add T5_3.l.v) T1_5.l T2_6.r T3_1.l T4_1.l T5_3.l ([0, 726486922641234882, 393370144094550882, 1179947921097456862, 0, 5176517721996998, 9, 423, 671041610048261910, 995300954782568166, 9, 4948042750713494, 887214623947607622, 779128245851106902, 1103387581995462206, 423, 159191750957595718, 423, 423, 423, 481969178278133582, 212979980139756590, 104937629711072278, 423, 356088437066423702, 707070295348026998, 607991146562616966, 1405128031104925118, 1197962542978293190, 1540236951959050762, 1233992289294162306, 1200314861045577962, 916755210448140370, 0, 423, 423, 423, 423, 423, 763166801977670122, 682163641490864570, 423, 423, 423, 423, 423, 423, 423, 998119388278159234, 423, 423, 423, 0, 423, 538303471342844354, 591915495293139754, 456816302632196906, 423, 423, 423, 423, 592144477066361234, 502116525138770282, 423, 423, 423, 185223814714473758, 423, 872220848696588178, 423, 423, 423, 423, 926114630944683858, 845085082187200282, 423, 423, 423, 763166888082536666, 1631389390355389258, 1397268180714953458, 1703166480457135466, 1397159385301513166, 1585272033682250106, 1378370548496283826] ++ tail) = some tail from by
      intro tail
      rfl) suffix7767
  | decide +kernel

theorem ok_root_1_1_3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_1.l.v).add T4_1.l.v).add T5_3.r.v) T1_5.l T2_6.r T3_1.l T4_1.l T5_3.r suffix7767 = some suffix7801 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_1.l.v).add T4_1.l.v).add T5_3.r.v) T1_5.l T2_6.r T3_1.l T4_1.l T5_3.r ([0, 0, 847, 847, 847, 9, 293134902385638734, 1040654379498109082, 0, 847, 847, 847, 847, 412079777118157122, 847, 847, 140267129306750166, 847, 847, 847, 847, 847, 773062741266003690, 847, 847, 646108542348032162, 847, 0, 847, 847, 1113611773337385578, 1163346373781508718, 1069158179066548574, 1234642714930616258] ++ tail) = some tail from by
      intro tail
      rfl) suffix7801
  | decide +kernel

theorem ok_root_1_1_3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_1.l.v).add T4_1.r.v).add T5_3.l.v) T1_5.l T2_6.r T3_1.l T4_1.r T5_3.l suffix7801 = some suffix7802 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_1.l.v).add T4_1.r.v).add T5_3.l.v) T1_5.l T2_6.r T3_1.l T4_1.r T5_3.l ([2459260073737968474] ++ tail) = some tail from by
      intro tail
      rfl) suffix7802
  | decide +kernel

theorem ok_root_1_1_3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_1.l.v).add T4_1.r.v).add T5_3.r.v) T1_5.l T2_6.r T3_1.l T4_1.r T5_3.r suffix7802 = some suffix7803 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_1.l.v).add T4_1.r.v).add T5_3.r.v) T1_5.l T2_6.r T3_1.l T4_1.r T5_3.r ([2315532111834786258] ++ tail) = some tail from by
      intro tail
      rfl) suffix7803
  | decide +kernel

theorem ok_root_1_1_3_b12_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_1.r.l.v).add T4_1.l.l.v).add T5_3.l.l.v) T1_5.l.l T2_6.r.l T3_1.r.l T4_1.l.l T5_3.l.l suffix7804 = some suffix7833 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_1.r.l.v).add T4_1.l.l.v).add T5_3.l.l.v) T1_5.l.l T2_6.r.l T3_1.r.l T4_1.l.l T5_3.l.l ([0, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423] ++ tail) = some tail from by
      intro tail
      rfl) suffix7833
  | decide +kernel

theorem ok_root_1_1_3_b12_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_1.r.l.v).add T4_1.l.l.v).add T5_3.l.r.v) T1_5.l.l T2_6.r.l T3_1.r.l T4_1.l.l T5_3.l.r suffix7833 = some suffix7866 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_1.r.l.v).add T4_1.l.l.v).add T5_3.l.r.v) T1_5.l.l T2_6.r.l T3_1.r.l T4_1.l.l T5_3.l.r ([0, 423, 423, 423, 1846482207462157734, 423, 423, 423, 423, 423, 1846482293420248318, 17, 1837475076910165310, 423, 423, 423, 17, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423] ++ tail) = some tail from by
      intro tail
      rfl) suffix7866
  | decide +kernel

theorem ok_root_1_1_3_b12_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_1.r.l.v).add T4_1.l.r.v).add T5_3.l.l.v) T1_5.l.l T2_6.r.l T3_1.r.l T4_1.l.r T5_3.l.l suffix7866 = some suffix7867 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_1.r.l.v).add T4_1.l.r.v).add T5_3.l.l.v) T1_5.l.l T2_6.r.l T3_1.r.l T4_1.l.r T5_3.l.l ([2368899729625975794] ++ tail) = some tail from by
      intro tail
      rfl) suffix7867
  | decide +kernel

theorem ok_root_1_1_3_b12_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_1.r.l.v).add T4_1.l.r.v).add T5_3.l.r.v) T1_5.l.l T2_6.r.l T3_1.r.l T4_1.l.r T5_3.l.r suffix7867 = some suffix7868 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_1.r.l.v).add T4_1.l.r.v).add T5_3.l.r.v) T1_5.l.l T2_6.r.l T3_1.r.l T4_1.l.r T5_3.l.r ([2377907100830116818] ++ tail) = some tail from by
      intro tail
      rfl) suffix7868
  | decide +kernel

theorem ok_root_1_1_3_b12_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_1.r.r.v).add T4_1.l.l.v).add T5_3.l.l.v) T1_5.l.l T2_6.r.l T3_1.r.r T4_1.l.l T5_3.l.l suffix7868 = some suffix7869 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_1.r.r.v).add T4_1.l.l.v).add T5_3.l.l.v) T1_5.l.l T2_6.r.l T3_1.r.r T4_1.l.l T5_3.l.l ([3499304601587956146] ++ tail) = some tail from by
      intro tail
      rfl) suffix7869
  | decide +kernel

theorem ok_root_1_1_3_b12_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_1.r.r.v).add T4_1.l.l.v).add T5_3.l.r.v) T1_5.l.l T2_6.r.l T3_1.r.r T4_1.l.l T5_3.l.r suffix7869 = some suffix7870 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_1.r.r.v).add T4_1.l.l.v).add T5_3.l.r.v) T1_5.l.l T2_6.r.l T3_1.r.r T4_1.l.l T5_3.l.r ([3688456048085244218] ++ tail) = some tail from by
      intro tail
      rfl) suffix7870
  | decide +kernel

theorem ok_root_1_1_3_b12_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_1.r.r.v).add T4_1.l.r.v).add T5_3.l.l.v) T1_5.l.l T2_6.r.l T3_1.r.r T4_1.l.r T5_3.l.l suffix7870 = some suffix7871 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_1.r.r.v).add T4_1.l.r.v).add T5_3.l.l.v) T1_5.l.l T2_6.r.l T3_1.r.r T4_1.l.r T5_3.l.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix7871
  | decide +kernel

theorem ok_root_1_1_3_b12_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_1.r.r.v).add T4_1.l.r.v).add T5_3.l.r.v) T1_5.l.l T2_6.r.l T3_1.r.r T4_1.l.r T5_3.l.r suffix7871 = some suffix7872 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_1.r.r.v).add T4_1.l.r.v).add T5_3.l.r.v) T1_5.l.l T2_6.r.l T3_1.r.r T4_1.l.r T5_3.l.r ([3179548770543827642] ++ tail) = some tail from by
      intro tail
      rfl) suffix7872
  | decide +kernel

theorem ok_root_1_1_3_b12_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.r.v).add T3_1.r.l.v).add T4_1.l.l.v).add T5_3.l.l.v) T1_5.l.l T2_6.r.r T3_1.r.l T4_1.l.l T5_3.l.l suffix7872 = some suffix7873 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.r.v).add T3_1.r.l.v).add T4_1.l.l.v).add T5_3.l.l.v) T1_5.l.l T2_6.r.r T3_1.r.l T4_1.l.l T5_3.l.l ([2558051506697783594] ++ tail) = some tail from by
      intro tail
      rfl) suffix7873
  | decide +kernel

theorem ok_root_1_1_3_b12_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.r.v).add T3_1.r.l.v).add T4_1.l.l.v).add T5_3.l.r.v) T1_5.l.l T2_6.r.r T3_1.r.l T4_1.l.l T5_3.l.r suffix7873 = some suffix7874 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.r.v).add T3_1.r.l.v).add T4_1.l.l.v).add T5_3.l.r.v) T1_5.l.l T2_6.r.r T3_1.r.l T4_1.l.l T5_3.l.r ([2549044513802561690] ++ tail) = some tail from by
      intro tail
      rfl) suffix7874
  | decide +kernel

theorem ok_root_1_1_3_b12_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.r.v).add T3_1.r.l.v).add T4_1.l.r.v).add T5_3.l.l.v) T1_5.l.l T2_6.r.r T3_1.r.l T4_1.l.r T5_3.l.l suffix7874 = some suffix7875 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.r.v).add T3_1.r.l.v).add T4_1.l.r.v).add T5_3.l.l.v) T1_5.l.l T2_6.r.r T3_1.r.l T4_1.l.r T5_3.l.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix7875
  | decide +kernel

theorem ok_root_1_1_3_b12_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.r.v).add T3_1.r.l.v).add T4_1.l.r.v).add T5_3.l.r.v) T1_5.l.l T2_6.r.r T3_1.r.l T4_1.l.r T5_3.l.r suffix7875 = some suffix7876 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.r.v).add T3_1.r.l.v).add T4_1.l.r.v).add T5_3.l.r.v) T1_5.l.l T2_6.r.r T3_1.r.l T4_1.l.r T5_3.l.r ([2359893002909796954] ++ tail) = some tail from by
      intro tail
      rfl) suffix7876
  | decide +kernel

theorem ok_root_1_1_3_b12_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.r.v).add T3_1.r.r.v).add T4_1.l.l.v).add T5_3.l.l.v) T1_5.l.l T2_6.r.r T3_1.r.r T4_1.l.l T5_3.l.l suffix7876 = some suffix7877 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.r.v).add T3_1.r.r.v).add T4_1.l.l.v).add T5_3.l.l.v) T1_5.l.l T2_6.r.r T3_1.r.r T4_1.l.l T5_3.l.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix7877
  | decide +kernel

theorem ok_root_1_1_3_b12_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.r.v).add T3_1.r.r.v).add T4_1.l.l.v).add T5_3.l.r.v) T1_5.l.l T2_6.r.r T3_1.r.r T4_1.l.l T5_3.l.r suffix7877 = some suffix7878 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.r.v).add T3_1.r.r.v).add T4_1.l.l.v).add T5_3.l.r.v) T1_5.l.l T2_6.r.r T3_1.r.r T4_1.l.l T5_3.l.r ([3431750783493437474] ++ tail) = some tail from by
      intro tail
      rfl) suffix7878
  | decide +kernel

theorem ok_root_1_1_3_b12_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.r.v).add T3_1.r.r.v).add T4_1.l.r.v).add T5_3.l.l.v) T1_5.l.l T2_6.r.r T3_1.r.r T4_1.l.r T5_3.l.l suffix7878 = some suffix7878 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.r.v).add T3_1.r.r.v).add T4_1.l.r.v).add T5_3.l.l.v) T1_5.l.l T2_6.r.r T3_1.r.r T4_1.l.r T5_3.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7878
  | decide +kernel

theorem ok_root_1_1_3_b12_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.r.v).add T3_1.r.r.v).add T4_1.l.r.v).add T5_3.l.r.v) T1_5.l.l T2_6.r.r T3_1.r.r T4_1.l.r T5_3.l.r suffix7878 = some suffix7879 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.r.v).add T3_1.r.r.v).add T4_1.l.r.v).add T5_3.l.r.v) T1_5.l.l T2_6.r.r T3_1.r.r T4_1.l.r T5_3.l.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix7879
  | decide +kernel

theorem ok_root_1_1_3_b12_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.l.v).add T3_1.r.l.v).add T4_1.l.l.v).add T5_3.l.l.v) T1_5.l.r T2_6.r.l T3_1.r.l T4_1.l.l T5_3.l.l suffix7879 = some suffix7908 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.l.v).add T3_1.r.l.v).add T4_1.l.l.v).add T5_3.l.l.v) T1_5.l.r T2_6.r.l T3_1.r.l T4_1.l.l T5_3.l.l ([0, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423] ++ tail) = some tail from by
      intro tail
      rfl) suffix7908
  | decide +kernel

theorem ok_root_1_1_3_b12_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.l.v).add T3_1.r.l.v).add T4_1.l.l.v).add T5_3.l.r.v) T1_5.l.r T2_6.r.l T3_1.r.l T4_1.l.l T5_3.l.r suffix7908 = some suffix7941 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.l.v).add T3_1.r.l.v).add T4_1.l.l.v).add T5_3.l.r.v) T1_5.l.r T2_6.r.l T3_1.r.l T4_1.l.l T5_3.l.r ([0, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423] ++ tail) = some tail from by
      intro tail
      rfl) suffix7941
  | decide +kernel

theorem ok_root_1_1_3_b12_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.l.v).add T3_1.r.l.v).add T4_1.l.r.v).add T5_3.l.l.v) T1_5.l.r T2_6.r.l T3_1.r.l T4_1.l.r T5_3.l.l suffix7941 = some suffix7942 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.l.v).add T3_1.r.l.v).add T4_1.l.r.v).add T5_3.l.l.v) T1_5.l.r T2_6.r.l T3_1.r.l T4_1.l.r T5_3.l.l ([4607715053748250634] ++ tail) = some tail from by
      intro tail
      rfl) suffix7942
  | decide +kernel

theorem ok_root_1_1_3_b12_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.l.v).add T3_1.r.l.v).add T4_1.l.r.v).add T5_3.l.r.v) T1_5.l.r T2_6.r.l T3_1.r.l T4_1.l.r T5_3.l.r suffix7942 = some suffix7943 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.l.v).add T3_1.r.l.v).add T4_1.l.r.v).add T5_3.l.r.v) T1_5.l.r T2_6.r.l T3_1.r.l T4_1.l.r T5_3.l.r ([4314945688562362146] ++ tail) = some tail from by
      intro tail
      rfl) suffix7943
  | decide +kernel

theorem ok_root_1_1_3_b12_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.l.v).add T3_1.r.r.v).add T4_1.l.l.v).add T5_3.l.l.v) T1_5.l.r T2_6.r.l T3_1.r.r T4_1.l.l T5_3.l.l suffix7943 = some suffix7958 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.l.v).add T3_1.r.r.v).add T4_1.l.l.v).add T5_3.l.l.v) T1_5.l.r T2_6.r.l T3_1.r.r T4_1.l.l T5_3.l.l ([0, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423] ++ tail) = some tail from by
      intro tail
      rfl) suffix7958
  | decide +kernel

theorem ok_root_1_1_3_b12_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.l.v).add T3_1.r.r.v).add T4_1.l.l.v).add T5_3.l.r.v) T1_5.l.r T2_6.r.l T3_1.r.r T4_1.l.l T5_3.l.r suffix7958 = some suffix7991 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.l.v).add T3_1.r.r.v).add T4_1.l.l.v).add T5_3.l.r.v) T1_5.l.r T2_6.r.l T3_1.r.r T4_1.l.l T5_3.l.r ([0, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423] ++ tail) = some tail from by
      intro tail
      rfl) suffix7991
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay05_06
