import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell07_03.Part004

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay07_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_3_4_8 : run_root_3_4 T5_8 suffix4262 = some suffix4266 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_4 T5_8 ([0, 3770887005260935174, 3699426883981225990, 3698569796816728694] ++ tail) = some tail from by
      intro tail
      rfl) suffix4266
  | decide +kernel

theorem ok_root_3_4_9 : run_root_3_4 T5_9 suffix4266 = some suffix4266 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_4 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4266
  | decide +kernel

theorem ok_root_3_4_10 : run_root_3_4 T5_10 suffix4266 = some suffix4266 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_4 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4266
  | decide +kernel

theorem ok_root_3_4_11 : run_root_3_4 T5_11 suffix4266 = some suffix4266 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_4 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4266
  | decide +kernel

theorem ok_root_3_4 : run_root_3 T4_4 suffix3562 = some suffix4266 := by
  have h12 : allH [] run_root_3_4 suffix4266 = some suffix4266 := rfl
  have h11 := prepend (f := run_root_3_4) ok_root_3_4_11 h12
  have h10 := prepend (f := run_root_3_4) ok_root_3_4_10 h11
  have h9 := prepend (f := run_root_3_4) ok_root_3_4_9 h10
  have h8 := prepend (f := run_root_3_4) ok_root_3_4_8 h9
  have h7 := prepend (f := run_root_3_4) ok_root_3_4_7 h8
  have h6 := prepend (f := run_root_3_4) ok_root_3_4_6 h7
  have h5 := prepend (f := run_root_3_4) ok_root_3_4_5 h6
  have h4 := prepend (f := run_root_3_4) ok_root_3_4_4 h5
  have h3 := prepend (f := run_root_3_4) ok_root_3_4_3 h4
  have h2 := prepend (f := run_root_3_4) ok_root_3_4_2 h3
  have h1 := prepend (f := run_root_3_4) ok_root_3_4_1 h2
  have h0 := prepend (f := run_root_3_4) ok_root_3_4_0 h1
  exact h0

theorem ok_root_3_5 : run_root_3 T4_5 suffix4266 = some suffix4276 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_5 ([0, 0, 1174476963448878946, 2813184463956079374, 1061417492989082074, 5, 0, 3555856319132987510, 5, 3608765802896453638] ++ tail) = some tail from by
      intro tail
      rfl) suffix4276
  | decide +kernel

theorem ok_root_3_6 : run_root_3 T4_6 suffix4276 = some suffix4278 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_6 ([7371614290606922, 1885169867275614090] ++ tail) = some tail from by
      intro tail
      rfl) suffix4278
  | decide +kernel

theorem ok_root_3_7 : run_root_3 T4_7 suffix4278 = some suffix4278 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4278
  | decide +kernel

theorem ok_root_3_8 : run_root_3 T4_8 suffix4278 = some suffix4278 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4278
  | decide +kernel

theorem ok_root_3_9 : run_root_3 T4_9 suffix4278 = some suffix4278 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4278
  | decide +kernel

theorem ok_root_3_10 : run_root_3 T4_10 suffix4278 = some suffix4280 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_10 ([4213497551468924934, 4024602690054000662] ++ tail) = some tail from by
      intro tail
      rfl) suffix4280
  | decide +kernel

theorem ok_root_3_11 : run_root_3 T4_11 suffix4280 = some suffix4280 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4280
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix3256 = some suffix4280 := by
  have h12 : allH [] run_root_3 suffix4280 = some suffix4280 := rfl
  have h11 := prepend (f := run_root_3) ok_root_3_11 h12
  have h10 := prepend (f := run_root_3) ok_root_3_10 h11
  have h9 := prepend (f := run_root_3) ok_root_3_9 h10
  have h8 := prepend (f := run_root_3) ok_root_3_8 h9
  have h7 := prepend (f := run_root_3) ok_root_3_7 h8
  have h6 := prepend (f := run_root_3) ok_root_3_6 h7
  have h5 := prepend (f := run_root_3) ok_root_3_5 h6
  have h4 := prepend (f := run_root_3) ok_root_3_4 h5
  have h3 := prepend (f := run_root_3) ok_root_3_3 h4
  have h2 := prepend (f := run_root_3) ok_root_3_2 h3
  have h1 := prepend (f := run_root_3) ok_root_3_1 h2
  have h0 := prepend (f := run_root_3) ok_root_3_0 h1
  exact h0

theorem ok_root_4 : run_root T3_4 suffix4280 = some suffix4301 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([0, 0, 2181609662845360842, 3072341478748453058, 0, 1308711607801642054, 0, 5, 0, 2945360567096047466, 7240534774930386, 5, 5, 2318019465758797830, 2407950790170030086, 1, 3262895849190653958, 0, 3272308089001893894, 0, 4114490707069112326] ++ tail) = some tail from by
      intro tail
      rfl) suffix4301
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix4301 = some suffix4312 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([2377907554089310986, 2801246108393600362, 2984059303724691462, 1, 5, 5, 17, 5, 2110862808625418246, 3136531756243361798, 3307870839044407302] ++ tail) = some tail from by
      intro tail
      rfl) suffix4312
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix4312 = some suffix4322 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([2929032376831131654, 3261814972604702726, 2596767669897819402, 2858169920330067974, 2731946148779159558, 1, 5, 1621831150240527222, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix4322
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix4322 = some suffix4337 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([0, 2560484471457800198, 1, 2947864476321726470, 6670992080197122, 7031336371819198, 0, 1042991753797103622, 0, 0, 1722349717301186566, 2001994282909577222, 1, 0, 3170973938545062286] ++ tail) = some tail from by
      intro tail
      rfl) suffix4337
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix4337 = some suffix4369 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([0, 1956642510586606406, 1335717232582473322, 1948294528086881306, 0, 1929937572720427262, 1151351398050362402, 1097712823329292654, 1723018279639778230, 1912714529783320582, 0, 3363405953907466246, 2633104692924063750, 0, 7568467502347890, 0, 0, 493632338089719186, 376890592220312166, 1416316056283624850, 1353582373026181862, 223697320010897714, 7674132010612738, 998034843502819466, 565936025146529546, 1435156823680660618, 0, 710393850383052806, 1380955737885356038, 278048894593799354, 1408667381466263558, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix4369
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix4369 = some suffix4385 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([0, 9, 9, 0, 710314915624212250, 1417388604106437874, 1885648607553672202, 0, 9, 0, 2471771186320211974, 1115321436759411442, 0, 439966764658448698, 1106393758824495122, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix4385
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix4385 = some suffix4389 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([0, 17, 2723475424241378946, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix4389
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix4389 = some suffix4390 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix4390
  | decide +kernel

theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_7.v).add T2_3.v) T1_7 T2_3 L3 L4 L5 suffix0 = some suffix4390 := by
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

end NoFourMUBs.KernelAtlas.X.SC175.Replay07_03
