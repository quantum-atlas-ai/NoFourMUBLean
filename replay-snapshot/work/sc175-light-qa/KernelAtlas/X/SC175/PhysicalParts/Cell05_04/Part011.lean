import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell05_04.Part010

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay05_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_10_3 : run_root_10 T4_3 suffix14203 = some suffix14205 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_3 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix14205
  | decide +kernel

theorem ok_root_10_4 : run_root_10 T4_4 suffix14205 = some suffix14205 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14205
  | decide +kernel

theorem ok_root_10_5 : run_root_10 T4_5 suffix14205 = some suffix14205 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14205
  | decide +kernel

theorem ok_root_10_6 : run_root_10 T4_6 suffix14205 = some suffix14205 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14205
  | decide +kernel

theorem ok_root_10_7 : run_root_10 T4_7 suffix14205 = some suffix14206 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_7 ([747593550739641554] ++ tail) = some tail from by
      intro tail
      rfl) suffix14206
  | decide +kernel

theorem ok_root_10_8 : run_root_10 T4_8 suffix14206 = some suffix14208 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_8 ([1751623347545830198, 2381819268694054730] ++ tail) = some tail from by
      intro tail
      rfl) suffix14208
  | decide +kernel

theorem ok_root_10_9 : run_root_10 T4_9 suffix14208 = some suffix14212 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_9 ([0, 1777987347438284806, 0, 2282583710042976262] ++ tail) = some tail from by
      intro tail
      rfl) suffix14212
  | decide +kernel

theorem ok_root_10_10 : run_root_10 T4_10 suffix14212 = some suffix14220 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_10 ([0, 2020729140926119942, 0, 1, 2290971412148453382, 1, 2641891637859221510, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix14220
  | decide +kernel

theorem ok_root_10_11 : run_root_10 T4_11 suffix14220 = some suffix14223 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_11 ([0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix14223
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix13867 = some suffix14223 := by
  have h12 : allH [] run_root_10 suffix14223 = some suffix14223 := rfl
  have h11 := prepend (f := run_root_10) ok_root_10_11 h12
  have h10 := prepend (f := run_root_10) ok_root_10_10 h11
  have h9 := prepend (f := run_root_10) ok_root_10_9 h10
  have h8 := prepend (f := run_root_10) ok_root_10_8 h9
  have h7 := prepend (f := run_root_10) ok_root_10_7 h8
  have h6 := prepend (f := run_root_10) ok_root_10_6 h7
  have h5 := prepend (f := run_root_10) ok_root_10_5 h6
  have h4 := prepend (f := run_root_10) ok_root_10_4 h5
  have h3 := prepend (f := run_root_10) ok_root_10_3 h4
  have h2 := prepend (f := run_root_10) ok_root_10_2 h3
  have h1 := prepend (f := run_root_10) ok_root_10_1 h2
  have h0 := prepend (f := run_root_10) ok_root_10_0 h1
  exact h0

theorem ok_root_11 : run_root T3_11 suffix14223 = some suffix14266 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([13, 1192781007261346418, 1310543504985147322, 4427045273452004426, 0, 0, 4385921103165908338, 13, 1256077692548639026, 1598774344645093066, 0, 0, 4610199640775730290, 4034002616166360698, 21, 4610600764464775630, 4611031102639014782, 0, 3772846614320195426, 3880998976326084370, 13, 4575125064433812778, 4611092460952179978, 4322554049864319998, 4493787592987288470, 3092635944594131002, 0, 0, 4610643972527289334, 4169308517348451850, 4610943194509677454, 4313626015852754322, 4006928242305361178, 4106205346380530850, 4610838349430182326, 4611057645871952758, 4611075427321312110, 4610863943292002630, 4610952067602559286, 0, 0, 1, 4608815419084756062] ++ tail) = some tail from by
      intro tail
      rfl) suffix14266
  | decide +kernel

theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_5.v).add T2_4.v) T1_5 T2_4 L3 L4 L5 suffix0 = some suffix14266 := by
  have h12 : allH [] run_root suffix14266 = some suffix14266 := rfl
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

end NoFourMUBs.KernelAtlas.X.SC175.Replay05_04
