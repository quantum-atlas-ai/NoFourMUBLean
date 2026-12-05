import MUB6Joint.FirstArithmetic.Parts.Slab11_09.Part004

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab11_09
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_8_8_3 : run_root_8_8 T5_3 suffix4065 = some suffix4073 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_8 T5_3 ([0, 1390838098354508782, 7058528529294402, 548291262294972258, 7986360783379050, 1832964385002868926, 792633411181131050, 8980112574437818] ++ tail) = some tail from by
      intro tail
      rfl) suffix4073
  | decide +kernel

theorem ok_root_8_8_4 : run_root_8_8 T5_4 suffix4073 = some suffix4074 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_8 T5_4 ([1768538063774380422] ++ tail) = some tail from by
      intro tail
      rfl) suffix4074
  | decide +kernel

theorem ok_root_8_8_5 : run_root_8_8 T5_5 suffix4074 = some suffix4075 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_8 T5_5 ([60996505755714810] ++ tail) = some tail from by
      intro tail
      rfl) suffix4075
  | decide +kernel

theorem ok_root_8_8_6 : run_root_8_8 T5_6 suffix4075 = some suffix4075 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_8 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4075
  | decide +kernel

theorem ok_root_8_8_7 : run_root_8_8 T5_7 suffix4075 = some suffix4075 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_8 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4075
  | decide +kernel

theorem ok_root_8_8_8 : run_root_8_8 T5_8 suffix4075 = some suffix4075 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_8 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4075
  | decide +kernel

theorem ok_root_8_8_9 : run_root_8_8 T5_9 suffix4075 = some suffix4075 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_8 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4075
  | decide +kernel

theorem ok_root_8_8_10 : run_root_8_8 T5_10 suffix4075 = some suffix4075 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_8 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4075
  | decide +kernel

theorem ok_root_8_8_11 : run_root_8_8 T5_11 suffix4075 = some suffix4075 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_8 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4075
  | decide +kernel

theorem ok_root_8_8 : run_root_8 T4_8 suffix2517 = some suffix4075 := by
  have h12 : allH [] run_root_8_8 suffix4075 = some suffix4075 := rfl
  have h11 := prepend (f := run_root_8_8) ok_root_8_8_11 h12
  have h10 := prepend (f := run_root_8_8) ok_root_8_8_10 h11
  have h9 := prepend (f := run_root_8_8) ok_root_8_8_9 h10
  have h8 := prepend (f := run_root_8_8) ok_root_8_8_8 h9
  have h7 := prepend (f := run_root_8_8) ok_root_8_8_7 h8
  have h6 := prepend (f := run_root_8_8) ok_root_8_8_6 h7
  have h5 := prepend (f := run_root_8_8) ok_root_8_8_5 h6
  have h4 := prepend (f := run_root_8_8) ok_root_8_8_4 h5
  have h3 := prepend (f := run_root_8_8) ok_root_8_8_3 h4
  have h2 := prepend (f := run_root_8_8) ok_root_8_8_2 h3
  have h1 := prepend (f := run_root_8_8) ok_root_8_8_1 h2
  have h0 := prepend (f := run_root_8_8) ok_root_8_8_0 h1
  exact h0

noncomputable def run_root_8_9 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_11.v).add T2_9.v).add T3_8.v).add T4_9.v).add v.v) T1_11 T2_9 T3_8 T4_9 v

theorem ok_root_8_9_0 : run_root_8_9 T5_0 suffix4075 = some suffix4075 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_9 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4075
  | decide +kernel

theorem ok_root_8_9_1 : run_root_8_9 T5_1 suffix4075 = some suffix4101 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_9 T5_1 ([0, 0, 13, 13, 13, 13, 13, 13, 13, 13, 0, 2983705127144033830, 0, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 2929896092397047806, 13, 3264076195173345698] ++ tail) = some tail from by
      intro tail
      rfl) suffix4101
  | decide +kernel

theorem ok_root_8_9_2_b0_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_9.l.l.v).add T3_8.l.l.v).add T4_9.l.l.v).add T5_2.l.l.v) T1_11.l.l T2_9.l.l T3_8.l.l T4_9.l.l T5_2.l.l suffix4103 = some suffix4133 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_9.l.l.v).add T3_8.l.l.v).add T4_9.l.l.v).add T5_2.l.l.v) T1_11.l.l T2_9.l.l T3_8.l.l T4_9.l.l T5_2.l.l ([0, 13, 3242596704824224450, 13, 3895706259508994046, 13, 1415529231149199278, 1614805520655654910, 13, 3062452444474518498, 13, 3414032101742063614, 1442418646455439358, 1659577380358942718, 13, 2875, 13, 2875, 13, 1425072631024439118, 13, 1624366637170163710, 13, 2887, 13, 2887, 13, 1505996686124887854, 13, 1660060967504146430] ++ tail) = some tail from by
      intro tail
      rfl) suffix4133
  | decide +kernel

theorem ok_root_8_9_2_b0_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_9.l.l.v).add T3_8.l.l.v).add T4_9.l.l.v).add T5_2.l.r.v) T1_11.l.l T2_9.l.l T3_8.l.l T4_9.l.l T5_2.l.r suffix4133 = some suffix4163 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_9.l.l.v).add T3_8.l.l.v).add T4_9.l.l.v).add T5_2.l.r.v) T1_11.l.l T2_9.l.l T3_8.l.l T4_9.l.l T5_2.l.r ([0, 3207061919689669026, 2614193265993324458, 2929268621966318298, 1299589753770876094, 5, 5, 2887, 2891, 2992001996455681454, 2470588155955255786, 808564929140465662, 1336138215261739842, 1471201579137768998, 5, 2875, 2614677166817810042, 2875, 2542997722512758826, 1201020666459986990, 1516528636948126050, 1651697639755881442, 2887, 2887, 2887, 2891, 548103637986009086, 1219436111034587834, 1381626539740765702, 1570813681439087338] ++ tail) = some tail from by
      intro tail
      rfl) suffix4163
  | decide +kernel

theorem ok_root_8_9_2_b0_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_9.l.l.v).add T3_8.l.l.v).add T4_9.l.r.v).add T5_2.l.l.v) T1_11.l.l T2_9.l.l T3_8.l.l T4_9.l.r T5_2.l.l suffix4163 = some suffix4164 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_9.l.l.v).add T3_8.l.l.v).add T4_9.l.r.v).add T5_2.l.l.v) T1_11.l.l T2_9.l.l T3_8.l.l T4_9.l.r T5_2.l.l ([4609064969345613494] ++ tail) = some tail from by
      intro tail
      rfl) suffix4164
  | decide +kernel

theorem ok_root_8_9_2_b0_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_9.l.l.v).add T3_8.l.l.v).add T4_9.l.r.v).add T5_2.l.r.v) T1_11.l.l T2_9.l.l T3_8.l.l T4_9.l.r T5_2.l.r suffix4164 = some suffix4172 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_9.l.l.v).add T3_8.l.l.v).add T4_9.l.r.v).add T5_2.l.r.v) T1_11.l.l T2_9.l.l T3_8.l.l T4_9.l.r T5_2.l.r ([0, 2650872319722921110, 2687314713435445914, 5, 2678412946610068542, 5, 2498660542005124082, 1697098707511549198] ++ tail) = some tail from by
      intro tail
      rfl) suffix4172
  | decide +kernel

theorem ok_root_8_9_2_b0_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_9.l.l.v).add T3_8.l.r.v).add T4_9.l.l.v).add T5_2.l.l.v) T1_11.l.l T2_9.l.l T3_8.l.r T4_9.l.l T5_2.l.l suffix4172 = some suffix4173 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_9.l.l.v).add T3_8.l.r.v).add T4_9.l.l.v).add T5_2.l.l.v) T1_11.l.l T2_9.l.l T3_8.l.r T4_9.l.l T5_2.l.l ([1948387388410769070] ++ tail) = some tail from by
      intro tail
      rfl) suffix4173
  | decide +kernel

theorem ok_root_8_9_2_b0_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_9.l.l.v).add T3_8.l.r.v).add T4_9.l.l.v).add T5_2.l.r.v) T1_11.l.l T2_9.l.l T3_8.l.r T4_9.l.l T5_2.l.r suffix4173 = some suffix4174 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_9.l.l.v).add T3_8.l.r.v).add T4_9.l.l.v).add T5_2.l.r.v) T1_11.l.l T2_9.l.l T3_8.l.r T4_9.l.l T5_2.l.r ([1309621619659906230] ++ tail) = some tail from by
      intro tail
      rfl) suffix4174
  | decide +kernel

theorem ok_root_8_9_2_b0_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_9.l.l.v).add T3_8.l.r.v).add T4_9.l.r.v).add T5_2.l.l.v) T1_11.l.l T2_9.l.l T3_8.l.r T4_9.l.r T5_2.l.l suffix4174 = some suffix4174 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_9.l.l.v).add T3_8.l.r.v).add T4_9.l.r.v).add T5_2.l.l.v) T1_11.l.l T2_9.l.l T3_8.l.r T4_9.l.r T5_2.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4174
  | decide +kernel

theorem ok_root_8_9_2_b0_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_9.l.l.v).add T3_8.l.r.v).add T4_9.l.r.v).add T5_2.l.r.v) T1_11.l.l T2_9.l.l T3_8.l.r T4_9.l.r T5_2.l.r suffix4174 = some suffix4175 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_9.l.l.v).add T3_8.l.r.v).add T4_9.l.r.v).add T5_2.l.r.v) T1_11.l.l T2_9.l.l T3_8.l.r T4_9.l.r T5_2.l.r ([1976137003556674614] ++ tail) = some tail from by
      intro tail
      rfl) suffix4175
  | decide +kernel

theorem ok_root_8_9_2_b0_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_9.l.r.v).add T3_8.l.l.v).add T4_9.l.l.v).add T5_2.l.l.v) T1_11.l.l T2_9.l.r T3_8.l.l T4_9.l.l T5_2.l.l suffix4175 = some suffix4192 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_9.l.r.v).add T3_8.l.l.v).add T4_9.l.l.v).add T5_2.l.l.v) T1_11.l.l T2_9.l.r T3_8.l.l T4_9.l.l T5_2.l.l ([0, 2882580845656857594, 2891315520847731926, 3089931335010545662, 1460380259355979774, 2720178700312649150, 2919031854805367690, 2963847948837248102, 3027540457798434094, 3216682845752397790, 13, 1487876734067593070, 1659832217219379198, 2810919075259857958, 2765707157024996726, 2919537886609977342, 1406732792765599742] ++ tail) = some tail from by
      intro tail
      rfl) suffix4192
  | decide +kernel

theorem ok_root_8_9_2_b0_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_9.l.r.v).add T3_8.l.l.v).add T4_9.l.l.v).add T5_2.l.r.v) T1_11.l.l T2_9.l.r T3_8.l.l T4_9.l.l T5_2.l.r suffix4192 = some suffix4224 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_9.l.r.v).add T3_8.l.l.v).add T4_9.l.l.v).add T5_2.l.r.v) T1_11.l.l T2_9.l.r T3_8.l.l T4_9.l.l T5_2.l.r ([0, 2887, 2891, 2847675340867280894, 3158239658920386102, 916448777522339838, 1016461729103617246, 1263974174276427774, 1471501298690956374, 2911, 2715, 2577538458815049726, 2218465783846018358, 970386367925710846, 602236081890402046, 1264428074540211638, 2887, 2887, 2887, 2891, 2887, 2891, 1151960301453983742, 1363788810038549534, 2887, 2891, 2923, 2923, 2911, 2911, 1183234723951788030, 1125282781732019606] ++ tail) = some tail from by
      intro tail
      rfl) suffix4224
  | decide +kernel

theorem ok_root_8_9_2_b0_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_9.l.r.v).add T3_8.l.l.v).add T4_9.l.r.v).add T5_2.l.l.v) T1_11.l.l T2_9.l.r T3_8.l.l T4_9.l.r T5_2.l.l suffix4224 = some suffix4225 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_9.l.r.v).add T3_8.l.l.v).add T4_9.l.r.v).add T5_2.l.l.v) T1_11.l.l T2_9.l.r T3_8.l.l T4_9.l.r T5_2.l.l ([3771378412574568446] ++ tail) = some tail from by
      intro tail
      rfl) suffix4225
  | decide +kernel

theorem ok_root_8_9_2_b0_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_9.l.r.v).add T3_8.l.l.v).add T4_9.l.r.v).add T5_2.l.r.v) T1_11.l.l T2_9.l.r T3_8.l.l T4_9.l.r T5_2.l.r suffix4225 = some suffix4241 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_9.l.r.v).add T3_8.l.l.v).add T4_9.l.r.v).add T5_2.l.r.v) T1_11.l.l T2_9.l.r T3_8.l.l T4_9.l.r T5_2.l.r ([0, 2632849004408348358, 2353969545372244810, 1, 2273001568846486654, 1, 2651545185325948574, 2318349886552021754, 2480804464080985430, 5, 1517121736145903318, 1634101587351706594, 2525426742873956350, 2219446697723960374, 2237654580122885106, 1490127170796788966] ++ tail) = some tail from by
      intro tail
      rfl) suffix4241
  | decide +kernel

theorem ok_root_8_9_2_b0_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_9.l.r.v).add T3_8.l.r.v).add T4_9.l.l.v).add T5_2.l.l.v) T1_11.l.l T2_9.l.r T3_8.l.r T4_9.l.l T5_2.l.l suffix4241 = some suffix4242 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_9.l.r.v).add T3_8.l.r.v).add T4_9.l.l.v).add T5_2.l.l.v) T1_11.l.l T2_9.l.r T3_8.l.r T4_9.l.l T5_2.l.l ([1254745505160499198] ++ tail) = some tail from by
      intro tail
      rfl) suffix4242
  | decide +kernel

theorem ok_root_8_9_2_b0_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_9.l.r.v).add T3_8.l.r.v).add T4_9.l.l.v).add T5_2.l.r.v) T1_11.l.l T2_9.l.r T3_8.l.r T4_9.l.l T5_2.l.r suffix4242 = some suffix4243 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_9.l.r.v).add T3_8.l.r.v).add T4_9.l.l.v).add T5_2.l.r.v) T1_11.l.l T2_9.l.r T3_8.l.r T4_9.l.l T5_2.l.r ([215616672013230062] ++ tail) = some tail from by
      intro tail
      rfl) suffix4243
  | decide +kernel

theorem ok_root_8_9_2_b0_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_9.l.r.v).add T3_8.l.r.v).add T4_9.l.r.v).add T5_2.l.l.v) T1_11.l.l T2_9.l.r T3_8.l.r T4_9.l.r T5_2.l.l suffix4243 = some suffix4243 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_9.l.r.v).add T3_8.l.r.v).add T4_9.l.r.v).add T5_2.l.l.v) T1_11.l.l T2_9.l.r T3_8.l.r T4_9.l.r T5_2.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4243
  | decide +kernel

theorem ok_root_8_9_2_b0_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_9.l.r.v).add T3_8.l.r.v).add T4_9.l.r.v).add T5_2.l.r.v) T1_11.l.l T2_9.l.r T3_8.l.r T4_9.l.r T5_2.l.r suffix4243 = some suffix4244 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_9.l.r.v).add T3_8.l.r.v).add T4_9.l.r.v).add T5_2.l.r.v) T1_11.l.l T2_9.l.r T3_8.l.r T4_9.l.r T5_2.l.r ([1462955593084968454] ++ tail) = some tail from by
      intro tail
      rfl) suffix4244
  | decide +kernel

theorem ok_root_8_9_2_b0_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_9.l.l.v).add T3_8.l.l.v).add T4_9.l.l.v).add T5_2.l.l.v) T1_11.l.r T2_9.l.l T3_8.l.l T4_9.l.l T5_2.l.l suffix4244 = some suffix4277 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_9.l.l.v).add T3_8.l.l.v).add T4_9.l.l.v).add T5_2.l.l.v) T1_11.l.r T2_9.l.l T3_8.l.l T4_9.l.l T5_2.l.l ([0, 13, 2875, 13, 2875, 13, 2875, 13, 2875, 13, 2875, 13, 2875, 13, 2887, 13, 2192650492549959674, 13, 2875, 3735621547510819442, 2875, 13, 2875, 13, 2875, 13, 2875, 13, 2875, 13, 2915, 13, 2915] ++ tail) = some tail from by
      intro tail
      rfl) suffix4277
  | decide +kernel

theorem ok_root_8_9_2_b0_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_9.l.l.v).add T3_8.l.l.v).add T4_9.l.l.v).add T5_2.l.r.v) T1_11.l.r T2_9.l.l T3_8.l.l T4_9.l.l T5_2.l.r suffix4277 = some suffix4310 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_9.l.l.v).add T3_8.l.l.v).add T4_9.l.l.v).add T5_2.l.r.v) T1_11.l.r T2_9.l.l T3_8.l.l T4_9.l.l T5_2.l.r ([0, 2875, 2795340275684218034, 2875, 2651471240128108338, 2875, 1561903334166632570, 2875, 1787127286932183386, 2875, 2887, 2875, 2927, 2887, 2927, 2927, 2927, 2875, 3210326947406025230, 2875, 2904117141798131162, 2875, 1760475194012473106, 2875, 1940566376301205642, 2875, 2899, 2875, 2875, 2915, 2915, 2875, 2875] ++ tail) = some tail from by
      intro tail
      rfl) suffix4310
  | decide +kernel

theorem ok_root_8_9_2_b0_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_9.l.l.v).add T3_8.l.l.v).add T4_9.l.r.v).add T5_2.l.l.v) T1_11.l.r T2_9.l.l T3_8.l.l T4_9.l.r T5_2.l.l suffix4310 = some suffix4342 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_9.l.l.v).add T3_8.l.l.v).add T4_9.l.r.v).add T5_2.l.l.v) T1_11.l.r T2_9.l.l T3_8.l.l T4_9.l.r T5_2.l.l ([0, 3664214863898308118, 3782378428926271030, 3512495933433315326, 3021622734393187598, 13, 1985864674373017302, 13, 2049003527983865254, 3443292191385284190, 3638025329165787134, 3318383752569597910, 3030664876956917390, 13, 1922638022370181118, 1995092032917511982, 3952937820638719190, 4016979068234308586, 3503392312112958806, 21, 13, 2355379642573380990, 13, 2301336962273139926, 3700463562488532326, 3557066462576651390, 3327373711825915238, 3084576191220169814, 13, 2292328882248662814, 13, 2265307975923596750] ++ tail) = some tail from by
      intro tail
      rfl) suffix4342
  | decide +kernel

theorem ok_root_8_9_2_b0_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_9.l.l.v).add T3_8.l.l.v).add T4_9.l.r.v).add T5_2.l.r.v) T1_11.l.r T2_9.l.l T3_8.l.l T4_9.l.r T5_2.l.r suffix4342 = some suffix4369 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_9.l.l.v).add T3_8.l.l.v).add T4_9.l.r.v).add T5_2.l.r.v) T1_11.l.r T2_9.l.l T3_8.l.l T4_9.l.r T5_2.l.r ([0, 2849897341299726842, 5, 5, 1904449119959653226, 2859150727471700930, 2462702629277407594, 2616176395830696882, 5, 1760562509682580710, 1769359152703871666, 1886733822385462390, 3165685919239903506, 2706072986850432946, 21, 5, 2102985709399841514, 5, 5, 3193015259220794058, 2643260137644497066, 21, 21, 1986085486682315846, 1886760657483733562, 2049136061711481878, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix4369
  | decide +kernel

theorem ok_root_8_9_2_b0_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_9.l.l.v).add T3_8.l.r.v).add T4_9.l.l.v).add T5_2.l.l.v) T1_11.l.r T2_9.l.l T3_8.l.r T4_9.l.l T5_2.l.l suffix4369 = some suffix4391 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_9.l.l.v).add T3_8.l.r.v).add T4_9.l.l.v).add T5_2.l.l.v) T1_11.l.r T2_9.l.l T3_8.l.r T4_9.l.l T5_2.l.l ([0, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix4391
  | decide +kernel

theorem ok_root_8_9_2_b0_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_9.l.l.v).add T3_8.l.r.v).add T4_9.l.l.v).add T5_2.l.r.v) T1_11.l.r T2_9.l.l T3_8.l.r T4_9.l.l T5_2.l.r suffix4391 = some suffix4416 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_9.l.l.v).add T3_8.l.r.v).add T4_9.l.l.v).add T5_2.l.r.v) T1_11.l.r T2_9.l.l T3_8.l.r T4_9.l.l T5_2.l.r ([0, 296909803744140590, 891148275711744626, 972379687646928022, 8687845510635214, 522081710062443450, 594358561786568318, 1008391373272914850, 13, 62863987255024846, 585465437475781646, 981510530596346274, 1107857009018936366, 1319201371752241706, 36026351731588430, 459189593514711858, 567451407880338710, 315249064395046334, 603480728902097666, 936746353491770726, 1080739238154083130, 13, 126099013966593102, 423336004880236022, 612426329534503990] ++ tail) = some tail from by
      intro tail
      rfl) suffix4416
  | decide +kernel

theorem ok_root_8_9_2_b0_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_9.l.l.v).add T3_8.l.r.v).add T4_9.l.r.v).add T5_2.l.l.v) T1_11.l.r T2_9.l.l T3_8.l.r T4_9.l.r T5_2.l.l suffix4416 = some suffix4417 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_9.l.l.v).add T3_8.l.r.v).add T4_9.l.r.v).add T5_2.l.l.v) T1_11.l.r T2_9.l.l T3_8.l.r T4_9.l.r T5_2.l.l ([2481479380397317614] ++ tail) = some tail from by
      intro tail
      rfl) suffix4417
  | decide +kernel

theorem ok_root_8_9_2_b0_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_9.l.l.v).add T3_8.l.r.v).add T4_9.l.r.v).add T5_2.l.r.v) T1_11.l.r T2_9.l.l T3_8.l.r T4_9.l.r T5_2.l.r suffix4417 = some suffix4418 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_9.l.l.v).add T3_8.l.r.v).add T4_9.l.r.v).add T5_2.l.r.v) T1_11.l.r T2_9.l.l T3_8.l.r T4_9.l.r T5_2.l.r ([1886997112906849286] ++ tail) = some tail from by
      intro tail
      rfl) suffix4418
  | decide +kernel

theorem ok_root_8_9_2_b0_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_9.l.r.v).add T3_8.l.l.v).add T4_9.l.l.v).add T5_2.l.l.v) T1_11.l.r T2_9.l.r T3_8.l.l T4_9.l.l T5_2.l.l suffix4418 = some suffix4450 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_9.l.r.v).add T3_8.l.l.v).add T4_9.l.l.v).add T5_2.l.l.v) T1_11.l.r T2_9.l.r T3_8.l.l T4_9.l.l T5_2.l.l ([0, 3027514069679184634, 2887, 3172082255924558998, 3451639683680636590, 13, 1740526913441328694, 13, 1813429343920017406, 2928399693278624682, 2937433280485309598, 3072950287279283542, 3217417361090093054, 13, 1623354157940481790, 1759201567583817726, 13, 2887, 3379661254677560298, 3844200526852930878, 13, 2110209110450367702, 13, 2165294659111456766, 3108917511907490586, 3244254198555917202, 3298552480588659902, 3317174349910326598, 13, 1975021956440022478, 13, 2056940244672499710] ++ tail) = some tail from by
      intro tail
      rfl) suffix4450
  | decide +kernel

theorem ok_root_8_9_2_b0_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_9.l.r.v).add T3_8.l.l.v).add T4_9.l.l.v).add T5_2.l.r.v) T1_11.l.r T2_9.l.r T3_8.l.l T4_9.l.l T5_2.l.r suffix4450 = some suffix4483 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_9.l.r.v).add T3_8.l.l.v).add T4_9.l.l.v).add T5_2.l.r.v) T1_11.l.r T2_9.l.r T3_8.l.l T4_9.l.l T5_2.l.r ([0, 2887, 2887, 2887, 2887, 2887, 2887, 2887, 2887, 2887, 2887, 2887, 2887, 2887, 2887, 2887, 2887, 2887, 2887, 2887, 2887, 2887, 2887, 2887, 2887, 2887, 2887, 2887, 2887, 2887, 2887, 2887, 2887] ++ tail) = some tail from by
      intro tail
      rfl) suffix4483
  | decide +kernel

theorem ok_root_8_9_2_b0_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_9.l.r.v).add T3_8.l.l.v).add T4_9.l.r.v).add T5_2.l.l.v) T1_11.l.r T2_9.l.r T3_8.l.l T4_9.l.r T5_2.l.l suffix4483 = some suffix4484 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_9.l.r.v).add T3_8.l.l.v).add T4_9.l.r.v).add T5_2.l.l.v) T1_11.l.r T2_9.l.r T3_8.l.l T4_9.l.r T5_2.l.l ([3466897064466034462] ++ tail) = some tail from by
      intro tail
      rfl) suffix4484
  | decide +kernel

theorem ok_root_8_9_2_b0_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_9.l.r.v).add T3_8.l.l.v).add T4_9.l.r.v).add T5_2.l.r.v) T1_11.l.r T2_9.l.r T3_8.l.l T4_9.l.r T5_2.l.r suffix4484 = some suffix4516 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_9.l.r.v).add T3_8.l.l.v).add T4_9.l.r.v).add T5_2.l.r.v) T1_11.l.r T2_9.l.r T3_8.l.l T4_9.l.r T5_2.l.r ([0, 2805300950728883646, 2372841806904695426, 2589418705972632878, 2327928904293030602, 1562694293552897750, 1634427102604303274, 1787874506715438526, 5, 2579716246002867590, 2265010630765321170, 2480962767340264694, 2265080939405122490, 1445600651240587262, 1481507093717458118, 1688681481150405734, 2895293701130386258, 2553487323299846610, 2697355443189660546, 2454416841708149346, 1887006182808673622, 1733875807207562058, 1995092814316502222, 1859950208377428826, 2687820212066347922, 2418176878117862026, 9, 2373228842774248154, 1787926973390732878, 1652819792484334598, 1932042419181206910, 1796935014844374002] ++ tail) = some tail from by
      intro tail
      rfl) suffix4516
  | decide +kernel

theorem ok_root_8_9_2_b0_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_9.l.r.v).add T3_8.l.r.v).add T4_9.l.l.v).add T5_2.l.l.v) T1_11.l.r T2_9.l.r T3_8.l.r T4_9.l.l T5_2.l.l suffix4516 = some suffix4517 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_9.l.r.v).add T3_8.l.r.v).add T4_9.l.l.v).add T5_2.l.l.v) T1_11.l.r T2_9.l.r T3_8.l.r T4_9.l.l T5_2.l.l ([1328170469875945222] ++ tail) = some tail from by
      intro tail
      rfl) suffix4517
  | decide +kernel

theorem ok_root_8_9_2_b0_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_9.l.r.v).add T3_8.l.r.v).add T4_9.l.l.v).add T5_2.l.r.v) T1_11.l.r T2_9.l.r T3_8.l.r T4_9.l.l T5_2.l.r suffix4517 = some suffix4549 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_9.l.r.v).add T3_8.l.r.v).add T4_9.l.l.v).add T5_2.l.r.v) T1_11.l.r T2_9.l.r T3_8.l.r T4_9.l.l T5_2.l.r ([0, 8450135915683718, 62987158025149782, 351225548116328446, 747384879028640958, 8371237441986166, 8723888498589006, 8925648597106566, 324151964319358310, 26270934152613886, 8829501316652558, 449996799085379582, 459365617397415438, 8230413870026446, 8609453205700006, 108084700769246798, 36025569301860222, 414329389640424470, 765609378354691742, 882703948035791926, 13, 8961305549856006, 261206246286761702, 441351038843378942, 80771268350652414, 243192526155668766, 603479696902889414, 765610305891179774, 8476489508343518, 8820481944378742, 99076556379185102, 333264596037361054] ++ tail) = some tail from by
      intro tail
      rfl) suffix4549
  | decide +kernel

theorem ok_root_8_9_2_b0_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_9.l.r.v).add T3_8.l.r.v).add T4_9.l.r.v).add T5_2.l.l.v) T1_11.l.r T2_9.l.r T3_8.l.r T4_9.l.r T5_2.l.l suffix4549 = some suffix4550 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_9.l.r.v).add T3_8.l.r.v).add T4_9.l.r.v).add T5_2.l.l.v) T1_11.l.r T2_9.l.r T3_8.l.r T4_9.l.r T5_2.l.l ([1950054907194191694] ++ tail) = some tail from by
      intro tail
      rfl) suffix4550
  | decide +kernel

theorem ok_root_8_9_2_b0_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_9.l.r.v).add T3_8.l.r.v).add T4_9.l.r.v).add T5_2.l.r.v) T1_11.l.r T2_9.l.r T3_8.l.r T4_9.l.r T5_2.l.r suffix4550 = some suffix4551 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_9.l.r.v).add T3_8.l.r.v).add T4_9.l.r.v).add T5_2.l.r.v) T1_11.l.r T2_9.l.r T3_8.l.r T4_9.l.r T5_2.l.r ([1436646220625214734] ++ tail) = some tail from by
      intro tail
      rfl) suffix4551
  | decide +kernel

theorem ok_root_8_9_2_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_9.l.v).add T3_8.l.v).add T4_9.l.v).add T5_2.l.v) T1_11.l T2_9.l T3_8.l T4_9.l T5_2.l suffix4102 = some suffix4551 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_11.l T2_9.l T3_8.l T4_9.l T5_2.l suffix4103 = some suffix4551
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix4244)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix4175)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix4172)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4163)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4133)
            · exact ok_root_8_9_2_b0_b0
            · exact ok_root_8_9_2_b0_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4164)
            · exact ok_root_8_9_2_b0_b2
            · exact ok_root_8_9_2_b0_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4174)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4173)
            · exact ok_root_8_9_2_b0_b4
            · exact ok_root_8_9_2_b0_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4174)
            · exact ok_root_8_9_2_b0_b6
            · exact ok_root_8_9_2_b0_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix4241)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4224)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4192)
            · exact ok_root_8_9_2_b0_b8
            · exact ok_root_8_9_2_b0_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4225)
            · exact ok_root_8_9_2_b0_b10
            · exact ok_root_8_9_2_b0_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4243)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4242)
            · exact ok_root_8_9_2_b0_b12
            · exact ok_root_8_9_2_b0_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4243)
            · exact ok_root_8_9_2_b0_b14
            · exact ok_root_8_9_2_b0_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix4418)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix4369)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4310)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4277)
            · exact ok_root_8_9_2_b0_b16
            · exact ok_root_8_9_2_b0_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4342)
            · exact ok_root_8_9_2_b0_b18
            · exact ok_root_8_9_2_b0_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4416)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4391)
            · exact ok_root_8_9_2_b0_b20
            · exact ok_root_8_9_2_b0_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4417)
            · exact ok_root_8_9_2_b0_b22
            · exact ok_root_8_9_2_b0_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix4516)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4483)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4450)
            · exact ok_root_8_9_2_b0_b24
            · exact ok_root_8_9_2_b0_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4484)
            · exact ok_root_8_9_2_b0_b26
            · exact ok_root_8_9_2_b0_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4549)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4517)
            · exact ok_root_8_9_2_b0_b28
            · exact ok_root_8_9_2_b0_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4550)
            · exact ok_root_8_9_2_b0_b30
            · exact ok_root_8_9_2_b0_b31

theorem ok_root_8_9_2_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_9.l.v).add T3_8.l.v).add T4_9.l.v).add T5_2.r.v) T1_11.l T2_9.l T3_8.l T4_9.l T5_2.r suffix4551 = some suffix4686 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_9.l.v).add T3_8.l.v).add T4_9.l.v).add T5_2.r.v) T1_11.l T2_9.l T3_8.l T4_9.l T5_2.r ([0, 0, 2263581285282748354, 5, 2209907662882084586, 5, 5, 1471708440928721170, 5, 5, 5, 0, 2101530906249402554, 5, 5, 1372475244450683490, 2715, 1930834105079961730, 2092831526629677642, 5, 1174418058656095058, 5, 1498721169056996162, 2891, 2003054504198543146, 2147125470963964138, 5, 1255685217964792306, 5, 1534917139113187906, 2891, 1832084929740019698, 2003168706682690010, 1985215966916647090, 1026168822597425914, 1309851781865412986, 1381935540558895890, 5, 1876808544670455930, 2272984187340331754, 918003142249946034, 5, 5, 0, 2444297273929110754, 5, 5, 2273349655326627250, 2174314521307387274, 2309431048154388314, 5, 1471981214142306386, 5, 5, 2642829663017112374, 2570780641364809106, 1805335633430845034, 5, 2471965650147349510, 2282708955790578754, 2453898234234410578, 2309695171354170874, 1571377185334236994, 1679314206060451498, 1769473892889401442, 5, 2219578846582150690, 2543811136998873346, 1364430804754635170, 5, 0, 2057414470392616634, 2003362530444973642, 2174516658918398010, 2102432762710464378, 1228989195683371338, 1445056587906422842, 1517175513758570970, 5, 2891, 1823420966798104346, 2021623098389829946, 1967500789911918634, 2891, 1256072606382037234, 1346214718179646130, 1490206898576693618, 2256136069718217994, 2111792174994560266, 2310038244059780922, 2174780782151734954, 1310441154197592138, 1490347808132175714, 1589532277744867642, 1661422892245588042, 2899, 1913889023672194546, 2139200696602335314, 2030868024092792682, 2899, 1292391828837898282, 1400609894494640682, 1517474924141222130, 1697478335124215698, 2057818625879841410, 1985567707231164690, 0, 702217319643880146, 5, 1071442094297455338, 315004362826980314, 423178912005102538, 855322367973399090, 882440494842387370, 5, 35948337307851958, 5, 531229946840882270, 702498863155518010, 1044535159400962298, 1089685251153730186, 5, 261181086694906754, 5, 702419500682713978, 540430831764806418, 837536770802325938, 891711641060653914, 1125679108504689162, 126099451591957542, 468258996193598162, 513409087979945006, 5, 1116663130462624162, 1319491839551609738] ++ tail) = some tail from by
      intro tail
      rfl) suffix4686
  | decide +kernel

theorem ok_root_8_9_2_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_9.l.v).add T3_8.l.v).add T4_9.r.v).add T5_2.l.v) T1_11.l T2_9.l T3_8.l T4_9.r T5_2.l suffix4686 = some suffix4687 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_9.l.v).add T3_8.l.v).add T4_9.r.v).add T5_2.l.v) T1_11.l T2_9.l T3_8.l T4_9.r T5_2.l ([4177943147860467086] ++ tail) = some tail from by
      intro tail
      rfl) suffix4687
  | decide +kernel

theorem ok_root_8_9_2_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_9.l.v).add T3_8.l.v).add T4_9.r.v).add T5_2.r.v) T1_11.l T2_9.l T3_8.l T4_9.r T5_2.r suffix4687 = some suffix4688 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_9.l.v).add T3_8.l.v).add T4_9.r.v).add T5_2.r.v) T1_11.l T2_9.l T3_8.l T4_9.r T5_2.r ([2516239860721785546] ++ tail) = some tail from by
      intro tail
      rfl) suffix4688
  | decide +kernel

theorem ok_root_8_9_2_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_9.l.v).add T3_8.r.v).add T4_9.l.v).add T5_2.l.v) T1_11.l T2_9.l T3_8.r T4_9.l T5_2.l suffix4688 = some suffix4692 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_9.l.v).add T3_8.r.v).add T4_9.l.v).add T5_2.l.v) T1_11.l T2_9.l T3_8.r T4_9.l T5_2.l ([0, 747595049311181826, 315249647982296294, 891710588903251134] ++ tail) = some tail from by
      intro tail
      rfl) suffix4692
  | decide +kernel

theorem ok_root_8_9_2_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_9.l.v).add T3_8.r.v).add T4_9.l.v).add T5_2.r.v) T1_11.l T2_9.l T3_8.r T4_9.l T5_2.r suffix4692 = some suffix4693 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_9.l.v).add T3_8.r.v).add T4_9.l.v).add T5_2.r.v) T1_11.l T2_9.l T3_8.r T4_9.l T5_2.r ([936685588411587450] ++ tail) = some tail from by
      intro tail
      rfl) suffix4693
  | decide +kernel

theorem ok_root_8_9_2_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_9.l.v).add T3_8.r.v).add T4_9.r.v).add T5_2.l.v) T1_11.l T2_9.l T3_8.r T4_9.r T5_2.l suffix4693 = some suffix4693 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_9.l.v).add T3_8.r.v).add T4_9.r.v).add T5_2.l.v) T1_11.l T2_9.l T3_8.r T4_9.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4693
  | decide +kernel

theorem ok_root_8_9_2_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_9.l.v).add T3_8.r.v).add T4_9.r.v).add T5_2.r.v) T1_11.l T2_9.l T3_8.r T4_9.r T5_2.r suffix4693 = some suffix4693 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_9.l.v).add T3_8.r.v).add T4_9.r.v).add T5_2.r.v) T1_11.l T2_9.l T3_8.r T4_9.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4693
  | decide +kernel

theorem ok_root_8_9_2_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_9.r.v).add T3_8.l.v).add T4_9.l.v).add T5_2.l.v) T1_11.l T2_9.r T3_8.l T4_9.l T5_2.l suffix4693 = some suffix4788 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_9.r.v).add T3_8.l.v).add T4_9.l.v).add T5_2.l.v) T1_11.l T2_9.r T3_8.l T4_9.l T5_2.l ([0, 2396852822125465598, 0, 2207209117442633726, 2715, 2361480111374118910, 2011423495937859454, 1, 476091251310313470, 1034867698598682446, 1991414880324612094, 1874300880000167934, 1858336271026814974, 539053667589570558, 2907, 2907, 2326181492320620542, 1877190992369557270, 844743000111149054, 2907, 837272401904410454, 1902042253647376382, 2907, 2146134470055374846, 1813902871088537206, 853750396557078526, 296435568723435518, 765188453528002558, 2173790537549963262, 8222785168695254, 871942618208555006, 1804504219924860574, 8117532193042286, 2119727417561804574, 0, 2907, 2907, 2434874959346953734, 2907, 2907, 2907, 1210621393001361406, 900718680500010646, 2064937279976136334, 2907, 2263694390610406790, 1976181840931826750, 836219756777639934, 134983443775643646, 1201508803537367038, 810646764809289558, 2907, 2907, 2597250948206209962, 2282655271061957234, 972035375275429886, 2931, 1481250786361536310, 1283524562650791142, 2353634098165926858, 2030136852192496234, 9, 962887833333878774, 657524102500978158, 1525970338035043966, 1256379853659061582, 2561336053719764398, 2003449411473026230, 657126204719157246, 0, 134155092060966910, 8706312754617990, 360286425276710606, 21, 197091283361968126, 8618385874001646, 279221683184107382, 21, 197592325472268286, 99077346300894726, 621291845113335806, 666531130954530222, 21, 8706106739047886, 234185395402178102, 260484613604970494, 8987847093694150, 657153662125567998, 594473605300706886, 21, 153120653389225654, 1053840612531043798, 1255658513902611606, 1805062458299558974, 9005773649948342] ++ tail) = some tail from by
      intro tail
      rfl) suffix4788
  | decide +kernel

theorem ok_root_8_9_2_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_9.r.v).add T3_8.l.v).add T4_9.l.v).add T5_2.r.v) T1_11.l T2_9.r T3_8.l T4_9.l T5_2.r suffix4788 = some suffix4967 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_9.r.v).add T3_8.l.v).add T4_9.l.v).add T5_2.r.v) T1_11.l T2_9.r T3_8.l T4_9.l T5_2.r ([0, 0, 2715, 1777848142796953930, 1957864377998646098, 1958035979306539450, 953873682457959526, 1282698191107529338, 1354720385764957206, 5, 1901020215098978302, 13, 1813903275712322670, 13, 719844942825921934, 1152217024282237738, 1210728437170314486, 1435917326460394282, 2715, 1670131376331954370, 1850248766473378538, 1868280800449927522, 756146461728578590, 1152375405546576434, 1219955573135514610, 1418052504515517026, 2715, 13, 1688348066723142670, 13, 486141744493108582, 990395455328230130, 1062496831830760670, 1310098140484868866, 1444740366082251218, 1840960083534552174, 1841030452727519866, 296797046474546518, 945104329700809490, 1152322413812260030, 0, 1133992153865789070, 13, 1660983386946149782, 13, 476826647580909262, 1017232274959113194, 1, 1336952569498442690, 1125002443365924566, 13, 269837166480220158, 13, 1161462300482583806, 13, 1607318457433701550, 13, 216172254491319998, 837440313680206778, 900560913466138070, 1202152598279297962, 1291828885927541950, 13, 207165106382135102, 13, 13, 1044263346871737186, 1444986715327536622, 13, 8654828289130062, 585054094113119286, 783300249094462982, 1161409061212658690, 0, 2907, 1643505825722931202, 1841734379810855514, 1841593634286213346, 2911, 1080608236962322874, 1166273163093351338, 1364264532888787482, 2907, 1454601094696016130, 1733683164150487850, 13, 576460061656996990, 900657894402300554, 1017812816314301574, 1238322175761455810, 2931, 1751900225682921218, 2004101477702048090, 1895988879274547258, 2931, 1125899448489154818, 1310546697713310434, 1373544556766697890, 1751635861160474930, 1643813774152775698, 1949741347947354602, 1805943257507756282, 909726339333462834, 1062849036228483514, 1247496328381348738, 1301539773344766522, 1202460985344948538, 1598759695714278378, 1625631906546588226, 0, 180142917342518462, 666320794288134882, 702463708252609662, 1008523919730154226, 21, 342105421412047802, 342219551317957910, 5, 108085340191047006, 495342432351689626, 576459744127040814, 882555157206801290, 21, 21, 234185970960924062, 585335011046071326, 441351631087705026, 666531994808670826, 819654046762859498, 981713539649510058, 27020250981940406, 297236610901130098, 441351493740846238, 657454186367032178, 369294062509374558, 603481599773981426, 765610885321677926, 900719166389050162, 21, 21, 387308323755842830, 558445406040693738, 684546539061828306, 1017812464336886862, 1161813578353744674, 0, 1445197572452735786, 13, 9, 13, 531424099357359398, 819654716387621690, 981784053328108806, 1125899439332924274, 9, 13, 9, 522416951290076582, 801640317593082810, 9, 13, 9, 13, 9, 855683194992466914, 1017813039661341274, 1211467574001835010, 1274518183902198458, 9, 9, 999798658055043818, 9, 1008806157906999954, 1544320452662197194, 13, 261207924331502822, 513409830132964274, 846675841294785758, 963769680990993378] ++ tail) = some tail from by
      intro tail
      rfl) suffix4967
  | decide +kernel

theorem ok_root_8_9_2_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_9.r.v).add T3_8.l.v).add T4_9.r.v).add T5_2.l.v) T1_11.l T2_9.r T3_8.l T4_9.r T5_2.l suffix4967 = some suffix4968 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_9.r.v).add T3_8.l.v).add T4_9.r.v).add T5_2.l.v) T1_11.l T2_9.r T3_8.l T4_9.r T5_2.l ([2327062209245347350] ++ tail) = some tail from by
      intro tail
      rfl) suffix4968
  | decide +kernel

theorem ok_root_8_9_2_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_9.r.v).add T3_8.l.v).add T4_9.r.v).add T5_2.r.v) T1_11.l T2_9.r T3_8.l T4_9.r T5_2.r suffix4968 = some suffix4969 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_9.r.v).add T3_8.l.v).add T4_9.r.v).add T5_2.r.v) T1_11.l T2_9.r T3_8.l T4_9.r T5_2.r ([1544004283358256326] ++ tail) = some tail from by
      intro tail
      rfl) suffix4969
  | decide +kernel

theorem ok_root_8_9_2_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_9.r.v).add T3_8.r.v).add T4_9.l.v).add T5_2.l.v) T1_11.l T2_9.r T3_8.r T4_9.l T5_2.l suffix4969 = some suffix4971 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_9.r.v).add T3_8.r.v).add T4_9.l.v).add T5_2.l.v) T1_11.l T2_9.r T3_8.r T4_9.l T5_2.l ([0, 8926000181235070] ++ tail) = some tail from by
      intro tail
      rfl) suffix4971
  | decide +kernel

theorem ok_root_8_9_2_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_9.r.v).add T3_8.r.v).add T4_9.l.v).add T5_2.r.v) T1_11.l T2_9.r T3_8.r T4_9.l T5_2.r suffix4971 = some suffix4980 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_9.r.v).add T3_8.r.v).add T4_9.l.v).add T5_2.r.v) T1_11.l T2_9.r T3_8.r T4_9.l T5_2.r ([0, 99077861931515030, 315251077886876618, 639509834135575670, 5, 21, 21, 477380419026148590, 630503085650893894] ++ tail) = some tail from by
      intro tail
      rfl) suffix4980
  | decide +kernel

theorem ok_root_8_9_2_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_9.r.v).add T3_8.r.v).add T4_9.r.v).add T5_2.l.v) T1_11.l T2_9.r T3_8.r T4_9.r T5_2.l suffix4980 = some suffix4980 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_9.r.v).add T3_8.r.v).add T4_9.r.v).add T5_2.l.v) T1_11.l T2_9.r T3_8.r T4_9.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4980
  | decide +kernel

theorem ok_root_8_9_2_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_9.r.v).add T3_8.r.v).add T4_9.r.v).add T5_2.r.v) T1_11.l T2_9.r T3_8.r T4_9.r T5_2.r suffix4980 = some suffix4981 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_9.r.v).add T3_8.r.v).add T4_9.r.v).add T5_2.r.v) T1_11.l T2_9.r T3_8.r T4_9.r T5_2.r ([783291341831412886] ++ tail) = some tail from by
      intro tail
      rfl) suffix4981
  | decide +kernel

theorem ok_root_8_9_2_b16_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_9.l.l.v).add T3_8.l.l.v).add T4_9.l.l.v).add T5_2.l.l.v) T1_11.r.l T2_9.l.l T3_8.l.l T4_9.l.l T5_2.l.l suffix4982 = some suffix5015 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_9.l.l.v).add T3_8.l.l.v).add T4_9.l.l.v).add T5_2.l.l.v) T1_11.r.l T2_9.l.l T3_8.l.l T4_9.l.l T5_2.l.l ([0, 13, 2875, 13, 4610640126095898198, 13, 2915, 13, 3976102332836415954, 13, 2915, 13, 4241168651621370234, 13, 2915, 13, 2913604663232154950, 13, 4610164754792715254, 13, 4583957258599425578, 13, 3548058057683134258, 13, 3512803882950175058, 13, 4601113119244858802, 13, 4061179079190734834, 13, 3236975431646185698, 13, 3391048053688625898] ++ tail) = some tail from by
      intro tail
      rfl) suffix5015
  | decide +kernel

theorem ok_root_8_9_2_b16_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_9.l.l.v).add T3_8.l.l.v).add T4_9.l.l.v).add T5_2.l.r.v) T1_11.r.l T2_9.l.l T3_8.l.l T4_9.l.l T5_2.l.r suffix5015 = some suffix5048 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_9.l.l.v).add T3_8.l.l.v).add T4_9.l.l.v).add T5_2.l.r.v) T1_11.r.l T2_9.l.l T3_8.l.l T4_9.l.l T5_2.l.r ([0, 2875, 3629601439481221126, 2875, 3319020207606862854, 2915, 2157222977974949162, 2875, 2220176632461662050, 2915, 2935, 2875, 3175036848687060346, 2915, 2915, 2875, 2875, 4611085428116709446, 17, 4332460865859232678, 17, 17, 17, 17, 17, 4539089036633498182, 3783022510578327734, 3773521690330048018, 3418231030720255082, 2985883418381682338, 17, 2832761683575015610, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix5048
  | decide +kernel

theorem ok_root_8_9_2_b16_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_9.l.l.v).add T3_8.l.l.v).add T4_9.l.r.v).add T5_2.l.l.v) T1_11.r.l T2_9.l.l T3_8.l.l T4_9.l.r T5_2.l.l suffix5048 = some suffix5049 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_9.l.l.v).add T3_8.l.l.v).add T4_9.l.r.v).add T5_2.l.l.v) T1_11.r.l T2_9.l.l T3_8.l.l T4_9.l.r T5_2.l.l ([3611882834309204810] ++ tail) = some tail from by
      intro tail
      rfl) suffix5049
  | decide +kernel

theorem ok_root_8_9_2_b16_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_9.l.l.v).add T3_8.l.l.v).add T4_9.l.r.v).add T5_2.l.r.v) T1_11.r.l T2_9.l.l T3_8.l.l T4_9.l.r T5_2.l.r suffix5049 = some suffix5081 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_9.l.l.v).add T3_8.l.l.v).add T4_9.l.r.v).add T5_2.l.r.v) T1_11.r.l T2_9.l.l T3_8.l.l T4_9.l.r T5_2.l.r ([0, 21, 21, 21, 21, 2418431119671417330, 2220123821283743906, 2355380845004642938, 5, 3264861609587955978, 2904820810797692842, 21, 21, 2337366162817972978, 2112186929100470658, 2301337563283487538, 2130201336065628690, 21, 21, 21, 17, 17, 21, 21, 21, 21, 21, 21, 2679639656903866826, 17, 2571553454783396434, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix5081
  | decide +kernel

theorem ok_root_8_9_2_b16_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_9.l.l.v).add T3_8.l.r.v).add T4_9.l.l.v).add T5_2.l.l.v) T1_11.r.l T2_9.l.l T3_8.l.r T4_9.l.l T5_2.l.l suffix5081 = some suffix5114 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_9.l.l.v).add T3_8.l.r.v).add T4_9.l.l.v).add T5_2.l.l.v) T1_11.r.l T2_9.l.l T3_8.l.r T4_9.l.l T5_2.l.l ([0, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix5114
  | decide +kernel

theorem ok_root_8_9_2_b16_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_9.l.l.v).add T3_8.l.r.v).add T4_9.l.l.v).add T5_2.l.r.v) T1_11.r.l T2_9.l.l T3_8.l.r T4_9.l.l T5_2.l.r suffix5114 = some suffix5147 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_9.l.l.v).add T3_8.l.r.v).add T4_9.l.l.v).add T5_2.l.r.v) T1_11.r.l T2_9.l.l T3_8.l.r T4_9.l.l T5_2.l.r ([0, 1265508817547467298, 1256502734966855786, 1562746813298350826, 1517641221500049770, 558443710653201402, 17, 972775210883554334, 1026766299918768834, 1044832066104044474, 1080862143064480146, 1418631384411069446, 1364589090984630866, 13, 513408444263684930, 828659816448228614, 864689378038045578, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 1941048829164923562, 17, 17, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix5147
  | decide +kernel

theorem ok_root_8_9_2_b16_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_9.l.l.v).add T3_8.l.r.v).add T4_9.l.r.v).add T5_2.l.l.v) T1_11.r.l T2_9.l.l T3_8.l.r T4_9.l.r T5_2.l.l suffix5147 = some suffix5148 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_9.l.l.v).add T3_8.l.r.v).add T4_9.l.r.v).add T5_2.l.l.v) T1_11.r.l T2_9.l.l T3_8.l.r T4_9.l.r T5_2.l.l ([2580558786671578026] ++ tail) = some tail from by
      intro tail
      rfl) suffix5148
  | decide +kernel


end MUB6Joint.Seed0Native.Slab11_09
