import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell05_06.Part008

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay05_06
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_5 : run_root T3_5 suffix11219 = some suffix11238 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([13, 2956053905867546630, 2677314359367360518, 3616398892622061622, 3063502357743632390, 3125505661235004318, 0, 0, 3082417884255808314, 2739528951136005742, 1, 0, 0, 2650098777026661590, 1060064686157418494, 2416360708249536186, 0, 2803415997731487758, 2551619038810480734] ++ tail) = some tail from by
      intro tail
      rfl) suffix11238
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix11238 = some suffix11254 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([13, 2433953257189056518, 3082004745894821894, 3616397556946355030, 3526510351432957958, 17, 3008411400732951730, 2801246015136212442, 3415197471207558974, 3100413934665534450, 3261738180523511446, 1, 2803062173258681414, 3018518073791360334, 2288585071527937394, 2046081184813663410] ++ tail) = some tail from by
      intro tail
      rfl) suffix11254
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix11254 = some suffix11286 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([0, 0, 4607513616149521450, 0, 4201935731421347846, 0, 3807195358092192418, 4455977587697543178, 0, 3852452902127802458, 3179547911363798586, 3341677446791598830, 3299150617130732250, 3583159246918786018, 0, 0, 3010761910676310930, 3019760313988697150, 2776671487478066654, 0, 0, 0, 3064822697200127438, 2560366762904538990, 0, 0, 1677803046134632446, 1088043669966143102, 0, 1, 1308711607801642054, 322229448944385598] ++ tail) = some tail from by
      intro tail
      rfl) suffix11286
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix11286 = some suffix11312 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([0, 3645955762193956870, 0, 0, 4123801931025195950, 0, 3961603200036901870, 3518835492980670470, 13, 3970600386925960010, 0, 0, 13, 0, 0, 2776645098747104122, 0, 1804368955891805694, 152089856086417406, 0, 1263919408932581294, 7662515260346246, 1254780268601642390, 0, 0, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix11312
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix11312 = some suffix11319 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([0, 7320173424699714, 21, 7284971973404954, 7452320995207194, 21, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix11319
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix11319 = some suffix11326 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([7495266889521194, 7802983957223290, 88787770825709874, 8017715377346418, 0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix11326
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix11326 = some suffix11328 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([2047721667108939770, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix11328
  | decide +kernel

theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_5.v).add T2_6.v) T1_5 T2_6 L3 L4 L5 suffix0 = some suffix11328 := by
  have h12 : allH [] run_root suffix11328 = some suffix11328 := rfl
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

end NoFourMUBs.KernelAtlas.X.SC175.Replay05_06
