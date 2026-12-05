import MUB6Joint.FirstArithmetic.Parts.Slab04_08.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab04_08
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_4.v).add T2_8.v).add v.v) T1_4 T2_8 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix7 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([3210933493414797366, 0, 2949857004472980506, 2661458640210526214, 0, 3139007982656365006, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix7
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix7 = some suffix19 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([0, 0, 0, 0, 3147795160014430214, 0, 3292130585187885158, 3021685772074319878, 3291567236536795142, 3530513519953571846, 3255310003268231174, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix19
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix19 = some suffix22 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([3435488335627780102, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix22
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix22 = some suffix22 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix22
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix22 = some suffix22 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix22
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix22 = some suffix26 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([0, 3328557351945892586, 3312204159268157354, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix26
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix26 = some suffix129 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([0, 2974947073910108494, 1, 2884883903158415814, 1, 2911940762495087014, 0, 2812421827018616886, 1, 2695451390599229478, 2451887687141781510, 1, 1, 1, 4391015948086108718, 2460745404572733446, 1, 1, 2202267682322944514, 0, 2776867442599556210, 0, 9, 5, 5, 9, 9, 9, 3218395578488582854, 3173571074692240078, 5, 9, 9, 9, 3326517325414093678, 9, 2398652837261809530, 2858318929632162102, 0, 9, 5, 0, 5, 0, 5, 5, 5, 2371332722426639286, 5, 5, 5, 5, 5, 5, 2723000212678242430, 2155203793300369414, 5, 5, 5, 5, 5, 2632277411932140602, 5, 5, 5, 5, 5, 5, 2938917684823191870, 5, 5, 5, 802786891492488422, 1407931168556316242, 5, 2723017290051219486, 2596952002550239238, 2182374735851819014, 1894723844799722390, 5, 0, 5, 5, 5, 5, 3127831125636936198, 5, 5, 5, 5, 5, 1689471821696464490, 1489022015279986322, 5, 2506958900222185478, 2173288174426296326, 1894819910752662578, 5, 0, 1101495410351930366, 7091629524396402, 6168623965239530, 428490146690628554] ++ tail) = some tail from by
      intro tail
      rfl) suffix129
  | decide +kernel

noncomputable def run_root_7 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_4.v).add T2_8.v).add T3_7.v).add v.v) T1_4 T2_8 T3_7 v L5

theorem ok_root_7_0 : run_root_7 T4_0 suffix129 = some suffix129 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix129
  | decide +kernel

theorem ok_root_7_1 : run_root_7 T4_1 suffix129 = some suffix130 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_1 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix130
  | decide +kernel

theorem ok_root_7_2 : run_root_7 T4_2 suffix130 = some suffix211 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_2 ([0, 2848855071729381942, 2776867923677934134, 9, 0, 0, 1, 1, 1, 1, 1, 3145688546967056390, 2631979050364088326, 1, 1, 1, 1, 1, 1, 2362000309661388806, 1, 1, 1, 0, 1, 3361553367024242694, 2838854284869267462, 3253801403520045062, 2749090262909612038, 1, 1, 1, 1, 3500856903372632246, 3063673566369959942, 3424639001938522118, 2919945500792229894, 1, 1, 1, 1, 0, 1, 1, 2613454453318545414, 1, 1, 0, 1, 1, 3316869433346650118, 2839162289774743558, 9, 1, 1, 1, 0, 2541687194707554310, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 2560044301718466566, 2551142629952602118] ++ tail) = some tail from by
      intro tail
      rfl) suffix211
  | decide +kernel

noncomputable def run_root_7_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_4.v).add T2_8.v).add T3_7.v).add T4_3.v).add v.v) T1_4 T2_8 T3_7 T4_3 v

theorem ok_root_7_3_0 : run_root_7_3 T5_0 suffix211 = some suffix211 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_3 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix211
  | decide +kernel

theorem ok_root_7_3_1 : run_root_7_3 T5_1 suffix211 = some suffix211 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_3 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix211
  | decide +kernel

theorem ok_root_7_3_2 : run_root_7_3 T5_2 suffix211 = some suffix211 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_3 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix211
  | decide +kernel

theorem ok_root_7_3_3 : run_root_7_3 T5_3 suffix211 = some suffix211 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_3 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix211
  | decide +kernel

theorem ok_root_7_3_4 : run_root_7_3 T5_4 suffix211 = some suffix211 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_3 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix211
  | decide +kernel

theorem ok_root_7_3_5 : run_root_7_3 T5_5 suffix211 = some suffix211 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_3 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix211
  | decide +kernel

theorem ok_root_7_3_6 : run_root_7_3 T5_6 suffix211 = some suffix244 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_3 T5_6 ([0, 0, 9, 9, 9, 9, 9, 9, 9, 2849250346469945766, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 2265306378298747490, 0, 9, 9, 9, 0, 9, 2732270985100128798] ++ tail) = some tail from by
      intro tail
      rfl) suffix244
  | decide +kernel

theorem ok_root_7_3_7_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_7.l.v).add T4_3.l.v).add T5_7.l.v) T1_4.l T2_8.l T3_7.l T4_3.l T5_7.l suffix245 = some suffix270 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_7.l.v).add T4_3.l.v).add T5_7.l.v) T1_4.l T2_8.l T3_7.l T4_3.l T5_7.l ([0, 2209572940779746142, 1389583717197935038, 9, 394657098576688618, 2651268468933701638, 1, 1831960215197578238, 899438214207501030, 2524525624194741174, 1848607595347046966, 1822262599731820370, 979808150217553418, 2380709726619448362, 1506756738370498838, 9, 421793191256126994, 2939252339640365118, 2326358291459592198, 2218957238431642778, 1435032043409896286, 2894568607650107398, 2209555264182857734, 2084109129222886666, 989673097315480262] ++ tail) = some tail from by
      intro tail
      rfl) suffix270
  | decide +kernel

theorem ok_root_7_3_7_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_7.l.v).add T4_3.l.v).add T5_7.r.v) T1_4.l T2_8.l T3_7.l T4_3.l T5_7.r suffix270 = some suffix278 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_7.l.v).add T4_3.l.v).add T5_7.r.v) T1_4.l T2_8.l T3_7.l T4_3.l T5_7.r ([0, 1, 1217769517178941862, 21, 1830654598780178438, 5, 1, 7523556678160918] ++ tail) = some tail from by
      intro tail
      rfl) suffix278
  | decide +kernel

theorem ok_root_7_3_7_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_7.l.v).add T4_3.r.v).add T5_7.l.v) T1_4.l T2_8.l T3_7.l T4_3.r T5_7.l suffix278 = some suffix279 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_7.l.v).add T4_3.r.v).add T5_7.l.v) T1_4.l T2_8.l T3_7.l T4_3.r T5_7.l ([1191864154114225826] ++ tail) = some tail from by
      intro tail
      rfl) suffix279
  | decide +kernel

theorem ok_root_7_3_7_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_7.l.v).add T4_3.r.v).add T5_7.r.v) T1_4.l T2_8.l T3_7.l T4_3.r T5_7.r suffix279 = some suffix280 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_7.l.v).add T4_3.r.v).add T5_7.r.v) T1_4.l T2_8.l T3_7.l T4_3.r T5_7.r ([7364694276454034] ++ tail) = some tail from by
      intro tail
      rfl) suffix280
  | decide +kernel

theorem ok_root_7_3_7_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_7.r.v).add T4_3.l.v).add T5_7.l.v) T1_4.l T2_8.l T3_7.r T4_3.l T5_7.l suffix280 = some suffix281 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_7.r.v).add T4_3.l.v).add T5_7.l.v) T1_4.l T2_8.l T3_7.r T4_3.l T5_7.l ([864690802957870170] ++ tail) = some tail from by
      intro tail
      rfl) suffix281
  | decide +kernel

theorem ok_root_7_3_7_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_7.r.v).add T4_3.l.v).add T5_7.r.v) T1_4.l T2_8.l T3_7.r T4_3.l T5_7.r suffix281 = some suffix281 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_7.r.v).add T4_3.l.v).add T5_7.r.v) T1_4.l T2_8.l T3_7.r T4_3.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix281
  | decide +kernel

theorem ok_root_7_3_7_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_7.r.v).add T4_3.r.v).add T5_7.l.v) T1_4.l T2_8.l T3_7.r T4_3.r T5_7.l suffix281 = some suffix281 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_7.r.v).add T4_3.r.v).add T5_7.l.v) T1_4.l T2_8.l T3_7.r T4_3.r T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix281
  | decide +kernel

theorem ok_root_7_3_7_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_7.r.v).add T4_3.r.v).add T5_7.r.v) T1_4.l T2_8.l T3_7.r T4_3.r T5_7.r suffix281 = some suffix281 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_7.r.v).add T4_3.r.v).add T5_7.r.v) T1_4.l T2_8.l T3_7.r T4_3.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix281
  | decide +kernel

theorem ok_root_7_3_7_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_7.l.v).add T4_3.l.v).add T5_7.l.v) T1_4.l T2_8.r T3_7.l T4_3.l T5_7.l suffix281 = some suffix293 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_7.l.v).add T4_3.l.v).add T5_7.l.v) T1_4.l T2_8.r T3_7.l T4_3.l T5_7.l ([0, 1, 1, 1453692886498275334, 1, 1, 2570602592539242910, 1876762661337690206, 1, 1642958557227487238, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix293
  | decide +kernel

theorem ok_root_7_3_7_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_7.l.v).add T4_3.l.v).add T5_7.r.v) T1_4.l T2_8.r T3_7.l T4_3.l T5_7.r suffix293 = some suffix302 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_7.l.v).add T4_3.l.v).add T5_7.r.v) T1_4.l T2_8.r T3_7.l T4_3.l T5_7.r ([0, 1, 1, 1164868774814240774, 5, 1, 881467840236466182, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix302
  | decide +kernel

theorem ok_root_7_3_7_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_7.l.v).add T4_3.r.v).add T5_7.l.v) T1_4.l T2_8.r T3_7.l T4_3.r T5_7.l suffix302 = some suffix303 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_7.l.v).add T4_3.r.v).add T5_7.l.v) T1_4.l T2_8.r T3_7.l T4_3.r T5_7.l ([1624648939485524846] ++ tail) = some tail from by
      intro tail
      rfl) suffix303
  | decide +kernel

theorem ok_root_7_3_7_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_7.l.v).add T4_3.r.v).add T5_7.r.v) T1_4.l T2_8.r T3_7.l T4_3.r T5_7.r suffix303 = some suffix304 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_7.l.v).add T4_3.r.v).add T5_7.r.v) T1_4.l T2_8.r T3_7.l T4_3.r T5_7.r ([8001896211813246] ++ tail) = some tail from by
      intro tail
      rfl) suffix304
  | decide +kernel

theorem ok_root_7_3_7_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_7.r.v).add T4_3.l.v).add T5_7.l.v) T1_4.l T2_8.r T3_7.r T4_3.l T5_7.l suffix304 = some suffix305 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_7.r.v).add T4_3.l.v).add T5_7.l.v) T1_4.l T2_8.r T3_7.r T4_3.l T5_7.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix305
  | decide +kernel

theorem ok_root_7_3_7_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_7.r.v).add T4_3.l.v).add T5_7.r.v) T1_4.l T2_8.r T3_7.r T4_3.l T5_7.r suffix305 = some suffix306 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_7.r.v).add T4_3.l.v).add T5_7.r.v) T1_4.l T2_8.r T3_7.r T4_3.l T5_7.r ([1588295676132954118] ++ tail) = some tail from by
      intro tail
      rfl) suffix306
  | decide +kernel

theorem ok_root_7_3_7_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_7.r.v).add T4_3.r.v).add T5_7.l.v) T1_4.l T2_8.r T3_7.r T4_3.r T5_7.l suffix306 = some suffix306 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_7.r.v).add T4_3.r.v).add T5_7.l.v) T1_4.l T2_8.r T3_7.r T4_3.r T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix306
  | decide +kernel

theorem ok_root_7_3_7_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_7.r.v).add T4_3.r.v).add T5_7.r.v) T1_4.l T2_8.r T3_7.r T4_3.r T5_7.r suffix306 = some suffix306 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_7.r.v).add T4_3.r.v).add T5_7.r.v) T1_4.l T2_8.r T3_7.r T4_3.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix306
  | decide +kernel

theorem ok_root_7_3_7_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_8.l.v).add T3_7.l.v).add T4_3.l.v).add T5_7.l.v) T1_4.r T2_8.l T3_7.l T4_3.l T5_7.l suffix306 = some suffix371 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_8.l.v).add T3_7.l.v).add T4_3.l.v).add T5_7.l.v) T1_4.r T2_8.l T3_7.l T4_3.l T5_7.l ([0, 2767429492585526354, 2199571492226724542, 2128269639363303362, 5, 2614615208927892594, 1983733330767507934, 1984374619900606442, 1060925814285006410, 3128121791399063870, 2605317422340542470, 2506932253066523978, 1840074268616946662, 3146470853256876174, 2497504002065444870, 2390067747393131922, 1570219308397622142, 2974313360067130642, 5, 5, 5, 2821516694248068314, 2325672384696152734, 2227357661617936458, 1515463654944798386, 3289996016501125686, 2866218114184376438, 2740899222193698338, 5, 3281279482949792166, 2767438332873797638, 2624034750813025850, 0, 5, 5, 5, 5, 2506967428714460594, 5, 5, 5, 5, 5, 5, 5, 3182894134515987302, 2371472679359214038, 2048377531056191954, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix371
  | decide +kernel

theorem ok_root_7_3_7_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_8.l.v).add T3_7.l.v).add T4_3.l.v).add T5_7.r.v) T1_4.r T2_8.l T3_7.l T4_3.l T5_7.r suffix371 = some suffix393 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_8.l.v).add T3_7.l.v).add T4_3.l.v).add T5_7.r.v) T1_4.r T2_8.l T3_7.l T4_3.l T5_7.r ([0, 1649771870561497598, 5, 1352842480457871622, 285963803651208546, 2127601774268002310, 5, 5, 2010789882187214854, 1533109383942656006, 745708974505980566, 21, 5, 5, 1793834402246029710, 844066895018587570, 5, 5, 2289705066962776070, 1866041410327285766, 1281285202924008238, 609870902129062614] ++ tail) = some tail from by
      intro tail
      rfl) suffix393
  | decide +kernel

theorem ok_root_7_3_7_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_8.l.v).add T3_7.l.v).add T4_3.r.v).add T5_7.l.v) T1_4.r T2_8.l T3_7.l T4_3.r T5_7.l suffix393 = some suffix409 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_8.l.v).add T3_7.l.v).add T4_3.r.v).add T5_7.l.v) T1_4.r T2_8.l T3_7.l T4_3.r T5_7.l ([0, 5, 5, 1354151700368972354, 259645179353364842, 1885698828976257122, 5, 9, 701349391549593490, 5, 5, 1669209919720299138, 5, 5, 2065842942550866218, 1209974373792872434] ++ tail) = some tail from by
      intro tail
      rfl) suffix409
  | decide +kernel

theorem ok_root_7_3_7_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_8.l.v).add T3_7.l.v).add T4_3.r.v).add T5_7.r.v) T1_4.r T2_8.l T3_7.l T4_3.r T5_7.r suffix409 = some suffix416 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_8.l.v).add T3_7.l.v).add T4_3.r.v).add T5_7.r.v) T1_4.r T2_8.l T3_7.l T4_3.r T5_7.r ([0, 5, 21, 21, 5, 5, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix416
  | decide +kernel

theorem ok_root_7_3_7_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_8.l.v).add T3_7.r.v).add T4_3.l.v).add T5_7.l.v) T1_4.r T2_8.l T3_7.r T4_3.l T5_7.l suffix416 = some suffix472 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_8.l.v).add T3_7.r.v).add T4_3.l.v).add T5_7.l.v) T1_4.r T2_8.l T3_7.r T4_3.l T5_7.l ([0, 9, 1659940955714744486, 9, 457936483110614658, 9, 2389734596606750726, 9, 1106960398692643590, 2650652759090042130, 2127866209578775006, 2083436202336663642, 1164543841315845818, 9, 1840093805311684838, 9, 620101296648615698, 9, 2659642521880768518, 9, 0, 2246361843930142234, 773443763069514398, 9, 8054662388742962, 9, 225179917395469238, 9, 8468697243454298, 2877111893387932738, 2021323107578015750, 1877540589767047658, 198155334504544698, 9, 1670834787954491822, 495393837907659250, 2723184285589468682, 1911850731040666698, 1768811787567422274, 5, 9, 1061960209091523206, 9, 8362525141203970, 3272895930033640554, 2668868661250355670, 2291431482683087330, 1363448153516276026, 9, 2390908693399539734, 9, 720529056524147266, 9, 2578912336332296198, 9, 1363665662815122498] ++ tail) = some tail from by
      intro tail
      rfl) suffix472
  | decide +kernel

theorem ok_root_7_3_7_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_8.l.v).add T3_7.r.v).add T4_3.l.v).add T5_7.r.v) T1_4.r T2_8.l T3_7.r T4_3.l T5_7.r suffix472 = some suffix487 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_8.l.v).add T3_7.r.v).add T4_3.l.v).add T5_7.r.v) T1_4.r T2_8.l T3_7.r T4_3.l T5_7.r ([0, 21, 1857958014983802886, 7655703996985846, 1505929820695949486, 367037478709753250, 1096507347187929094, 21, 2163885984166891526, 1722216673625665542, 844814674569458366, 6740773714260574, 2011062951644106758, 7787881145791046, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix487
  | decide +kernel

theorem ok_root_7_3_7_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_8.l.v).add T3_7.r.v).add T4_3.r.v).add T5_7.l.v) T1_4.r T2_8.l T3_7.r T4_3.r T5_7.l suffix487 = some suffix495 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_8.l.v).add T3_7.r.v).add T4_3.r.v).add T5_7.l.v) T1_4.r T2_8.l T3_7.r T4_3.r T5_7.l ([0, 71369180154165306, 1543241346426927722, 367775576326404594, 21, 9, 854533402596997210, 287603603034601802] ++ tail) = some tail from by
      intro tail
      rfl) suffix495
  | decide +kernel

theorem ok_root_7_3_7_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_8.l.v).add T3_7.r.v).add T4_3.r.v).add T5_7.r.v) T1_4.r T2_8.l T3_7.r T4_3.r T5_7.r suffix495 = some suffix498 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_8.l.v).add T3_7.r.v).add T4_3.r.v).add T5_7.r.v) T1_4.r T2_8.l T3_7.r T4_3.r T5_7.r ([0, 7522680102000506, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix498
  | decide +kernel

theorem ok_root_7_3_7_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_7.l.v).add T4_3.l.v).add T5_7.l.v) T1_4.r T2_8.r T3_7.l T4_3.l T5_7.l suffix498 = some suffix520 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_7.l.v).add T4_3.l.v).add T5_7.l.v) T1_4.r T2_8.r T3_7.l T4_3.l T5_7.l ([0, 1, 1, 2813537169895846558, 2227761639485075774, 1, 1, 2813929024886141462, 2057043088609636398, 1, 1, 1, 1, 1, 1, 2524743758910583342, 1, 1, 3011766024753116006, 2407967265598206326, 1, 2741461993398112262] ++ tail) = some tail from by
      intro tail
      rfl) suffix520
  | decide +kernel

theorem ok_root_7_3_7_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_7.l.v).add T4_3.l.v).add T5_7.r.v) T1_4.r T2_8.r T3_7.l T4_3.l T5_7.r suffix520 = some suffix552 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_7.l.v).add T4_3.l.v).add T5_7.r.v) T1_4.r T2_8.r T3_7.l T4_3.l T5_7.r ([0, 1, 1, 5, 5, 1, 1, 1336040847979638790, 574580951460147206, 1, 1, 1, 5, 1, 1, 1, 1, 1, 5, 5, 5, 1, 1, 1741056616154787910, 1033587190170374150, 1, 2371577392104484870, 5, 1, 1, 2245679402077097990, 1740959894212104198] ++ tail) = some tail from by
      intro tail
      rfl) suffix552
  | decide +kernel

theorem ok_root_7_3_7_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_7.l.v).add T4_3.r.v).add T5_7.l.v) T1_4.r T2_8.r T3_7.l T4_3.r T5_7.l suffix552 = some suffix556 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_7.l.v).add T4_3.r.v).add T5_7.l.v) T1_4.r T2_8.r T3_7.l T4_3.r T5_7.l ([0, 5, 1107073039448667458, 1588649979839247866] ++ tail) = some tail from by
      intro tail
      rfl) suffix556
  | decide +kernel

theorem ok_root_7_3_7_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_7.l.v).add T4_3.r.v).add T5_7.r.v) T1_4.r T2_8.r T3_7.l T4_3.r T5_7.r suffix556 = some suffix567 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_7.l.v).add T4_3.r.v).add T5_7.r.v) T1_4.r T2_8.r T3_7.l T4_3.r T5_7.r ([0, 5, 79997539465557138, 21, 512817487578919390, 7830012413178662, 5, 719178459334571290, 5, 1133944336350704358, 187858991437574830] ++ tail) = some tail from by
      intro tail
      rfl) suffix567
  | decide +kernel

theorem ok_root_7_3_7_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_7.r.v).add T4_3.l.v).add T5_7.l.v) T1_4.r T2_8.r T3_7.r T4_3.l T5_7.l suffix567 = some suffix578 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_7.r.v).add T4_3.l.v).add T5_7.l.v) T1_4.r T2_8.r T3_7.r T4_3.l T5_7.l ([0, 1, 1841337023067738118, 1, 1, 2912806103865234466, 2282328734222512286, 1, 2084901069820579846, 1, 2678645184387207174] ++ tail) = some tail from by
      intro tail
      rfl) suffix578
  | decide +kernel

theorem ok_root_7_3_7_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_7.r.v).add T4_3.l.v).add T5_7.r.v) T1_4.r T2_8.r T3_7.r T4_3.l T5_7.r suffix578 = some suffix603 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_7.r.v).add T4_3.l.v).add T5_7.r.v) T1_4.r T2_8.r T3_7.r T4_3.l T5_7.r ([0, 1, 1, 1007683124873048070, 124625995615891462, 1, 1, 1, 1, 1, 1, 1471210520869351430, 700681852615839750, 1, 1, 1097935651698200582, 97718961725231110, 1, 1, 2110809311334797318, 1534058546280378374, 1, 1, 1940037984144023558, 1219193978481156102] ++ tail) = some tail from by
      intro tail
      rfl) suffix603
  | decide +kernel

theorem ok_root_7_3_7_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_7.r.v).add T4_3.r.v).add T5_7.l.v) T1_4.r T2_8.r T3_7.r T4_3.r T5_7.l suffix603 = some suffix605 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_7.r.v).add T4_3.r.v).add T5_7.l.v) T1_4.r T2_8.r T3_7.r T4_3.r T5_7.l ([0, 1282836612601869874] ++ tail) = some tail from by
      intro tail
      rfl) suffix605
  | decide +kernel

theorem ok_root_7_3_7_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_7.r.v).add T4_3.r.v).add T5_7.r.v) T1_4.r T2_8.r T3_7.r T4_3.r T5_7.r suffix605 = some suffix613 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_7.r.v).add T4_3.r.v).add T5_7.r.v) T1_4.r T2_8.r T3_7.r T4_3.r T5_7.r ([0, 8107569234441618, 98179054833759514, 7443447635350994, 8292346939881058, 477131566221357582, 7957504230601606, 8098765444146450] ++ tail) = some tail from by
      intro tail
      rfl) suffix613
  | decide +kernel

theorem ok_root_7_3_7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_4.v).add T2_8.v).add T3_7.v).add T4_3.v).add T5_7.v) T1_4 T2_8 T3_7 T4_3 T5_7 suffix244 = some suffix613 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_4 T2_8 T3_7 T4_3 T5_7 suffix245 = some suffix613
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix306)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix281)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix280)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix278)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix270)
            · exact ok_root_7_3_7_b0
            · exact ok_root_7_3_7_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix279)
            · exact ok_root_7_3_7_b2
            · exact ok_root_7_3_7_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix281)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix281)
            · exact ok_root_7_3_7_b4
            · exact ok_root_7_3_7_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix281)
            · exact ok_root_7_3_7_b6
            · exact ok_root_7_3_7_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix304)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix302)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix293)
            · exact ok_root_7_3_7_b8
            · exact ok_root_7_3_7_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix303)
            · exact ok_root_7_3_7_b10
            · exact ok_root_7_3_7_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix306)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix305)
            · exact ok_root_7_3_7_b12
            · exact ok_root_7_3_7_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix306)
            · exact ok_root_7_3_7_b14
            · exact ok_root_7_3_7_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix498)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix416)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix393)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix371)
            · exact ok_root_7_3_7_b16
            · exact ok_root_7_3_7_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix409)
            · exact ok_root_7_3_7_b18
            · exact ok_root_7_3_7_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix487)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix472)
            · exact ok_root_7_3_7_b20
            · exact ok_root_7_3_7_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix495)
            · exact ok_root_7_3_7_b22
            · exact ok_root_7_3_7_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix567)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix552)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix520)
            · exact ok_root_7_3_7_b24
            · exact ok_root_7_3_7_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix556)
            · exact ok_root_7_3_7_b26
            · exact ok_root_7_3_7_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix603)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix578)
            · exact ok_root_7_3_7_b28
            · exact ok_root_7_3_7_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix605)
            · exact ok_root_7_3_7_b30
            · exact ok_root_7_3_7_b31

theorem ok_root_7_3_8 : run_root_7_3 T5_8 suffix613 = some suffix629 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_3 T5_8 ([0, 871818844538564614, 21, 916142536844636798, 21, 763275167508984390, 1452475212602396678, 7355504107402450, 0, 1, 6740705862586622, 1, 817704988866424838, 1, 259698826530177030, 7487660229686610] ++ tail) = some tail from by
      intro tail
      rfl) suffix629
  | decide +kernel

theorem ok_root_7_3_9 : run_root_7_3 T5_9 suffix629 = some suffix630 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_3 T5_9 ([6353651487409922] ++ tail) = some tail from by
      intro tail
      rfl) suffix630
  | decide +kernel

theorem ok_root_7_3_10 : run_root_7_3 T5_10 suffix630 = some suffix630 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_3 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix630
  | decide +kernel

theorem ok_root_7_3_11 : run_root_7_3 T5_11 suffix630 = some suffix630 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_3 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix630
  | decide +kernel

theorem ok_root_7_3 : run_root_7 T4_3 suffix211 = some suffix630 := by
  have h12 : allH [] run_root_7_3 suffix630 = some suffix630 := rfl
  have h11 := prepend (f := run_root_7_3) ok_root_7_3_11 h12
  have h10 := prepend (f := run_root_7_3) ok_root_7_3_10 h11
  have h9 := prepend (f := run_root_7_3) ok_root_7_3_9 h10
  have h8 := prepend (f := run_root_7_3) ok_root_7_3_8 h9
  have h7 := prepend (f := run_root_7_3) ok_root_7_3_7 h8
  have h6 := prepend (f := run_root_7_3) ok_root_7_3_6 h7
  have h5 := prepend (f := run_root_7_3) ok_root_7_3_5 h6
  have h4 := prepend (f := run_root_7_3) ok_root_7_3_4 h5
  have h3 := prepend (f := run_root_7_3) ok_root_7_3_3 h4
  have h2 := prepend (f := run_root_7_3) ok_root_7_3_2 h3
  have h1 := prepend (f := run_root_7_3) ok_root_7_3_1 h2
  have h0 := prepend (f := run_root_7_3) ok_root_7_3_0 h1
  exact h0

theorem ok_root_7_4 : run_root_7 T4_4 suffix630 = some suffix636 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_4 ([0, 0, 7294017056966914, 21, 6854281876493842, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix636
  | decide +kernel

theorem ok_root_7_5 : run_root_7 T4_5 suffix636 = some suffix640 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_5 ([21, 6186267187583618, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix640
  | decide +kernel

theorem ok_root_7_6 : run_root_7 T4_6 suffix640 = some suffix643 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_6 ([0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix643
  | decide +kernel

theorem ok_root_7_7 : run_root_7 T4_7 suffix643 = some suffix644 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_7 ([1139575959809162990] ++ tail) = some tail from by
      intro tail
      rfl) suffix644
  | decide +kernel

theorem ok_root_7_8 : run_root_7 T4_8 suffix644 = some suffix644 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix644
  | decide +kernel

theorem ok_root_7_9 : run_root_7 T4_9 suffix644 = some suffix644 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix644
  | decide +kernel

theorem ok_root_7_10 : run_root_7 T4_10 suffix644 = some suffix644 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix644
  | decide +kernel

theorem ok_root_7_11 : run_root_7 T4_11 suffix644 = some suffix644 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix644
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix129 = some suffix644 := by
  have h12 : allH [] run_root_7 suffix644 = some suffix644 := rfl
  have h11 := prepend (f := run_root_7) ok_root_7_11 h12
  have h10 := prepend (f := run_root_7) ok_root_7_10 h11
  have h9 := prepend (f := run_root_7) ok_root_7_9 h10
  have h8 := prepend (f := run_root_7) ok_root_7_8 h9
  have h7 := prepend (f := run_root_7) ok_root_7_7 h8
  have h6 := prepend (f := run_root_7) ok_root_7_6 h7
  have h5 := prepend (f := run_root_7) ok_root_7_5 h6
  have h4 := prepend (f := run_root_7) ok_root_7_4 h5
  have h3 := prepend (f := run_root_7) ok_root_7_3 h4
  have h2 := prepend (f := run_root_7) ok_root_7_2 h3
  have h1 := prepend (f := run_root_7) ok_root_7_1 h2
  have h0 := prepend (f := run_root_7) ok_root_7_0 h1
  exact h0

theorem ok_root_8 : run_root T3_8 suffix644 = some suffix765 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([0, 1962122477699228470, 0, 1085367223231923338, 846676525386543870, 0, 818397643065619474, 0, 21, 6625094024521778, 7584237110675690, 7249169792919794, 0, 9, 17386568777680754, 557360070663866322, 8669227957176490, 0, 0, 0, 5746085065784334, 222268646376094714, 1, 2019055199610219942, 6582220456496018, 0, 21, 9, 6440221408800566, 1060281645599690198, 21, 7487824078072418, 7276571355168206, 313801816859205326, 21, 7591774593609374, 935429316414197102, 21, 21, 8730448126328558, 258299670313521150, 0, 1, 2514838187010346710, 1290590439284154366, 2146334958003134462, 3271909116570591174, 1, 2245624963381554486, 1, 1, 1904006700622532238, 1, 1, 944207817083579154, 13, 8404983852608518, 7240406193172430, 0, 13, 21, 1850262571913309542, 1, 0, 1777013108601481498, 13, 0, 9, 1597432546516556926, 9, 1849598467976579906, 9, 8687198258797098, 1292036121681566854, 2048420956603382474, 9, 2102270638228474050, 0, 2965444440293362766, 2857973775822675326, 3182329705928727442, 3474641468672494966, 13, 13, 2444293520447712406, 13, 3011404025432525990, 13, 2255168724662033806, 2804449549267503738, 1831645641879759298, 13, 0, 404923752474503730, 13, 13, 21, 1310252829764799502, 1877486480479529714, 1364366393727298514, 1202078478083464486, 1823161810142530050, 0, 13, 13, 13, 13, 13, 13, 13, 13, 1427135314175281930, 2291413025700678402, 13, 0, 0, 3519598299069280174, 3020604737979305158, 0, 3443476910558399622, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix765
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix765 = some suffix947 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([0, 8943379467901442, 0, 0, 13, 2949844602825219270, 0, 0, 7453506001767426, 0, 8152203718417058, 7923530662673750, 764659531090238662, 5, 5, 21, 21, 207162442130963886, 21, 693551759846562950, 349516103854620670, 0, 1106629533806632854, 1993829134345707134, 1, 3200485184709419006, 5, 5, 1, 5, 792199246845059070, 1562621671725260798, 1, 2813839377804541702, 945577330607136494, 1724681808429194750, 1, 2850422517519097766, 1499175831098892158, 1895432661560728106, 2516682861474487090, 369291959771028378, 0, 21, 1517708743034199686, 2570864900042886622, 1571752642785959310, 2589433452227624654, 1, 1373595294738045610, 2301336121604439094, 1697852686017478078, 0, 0, 1597868849980513178, 9, 5, 171134014894586466, 1125896177800436870, 1805939292128885642, 1364578810099407818, 1877962431523724066, 1152601296713293158, 2247292347496798818, 0, 2678446066780609902, 3200981898482424942, 3601305208132755054, 3691377200755948718, 5, 5, 5, 5, 2309893617080540590, 2687976083496262694, 3056857836031991118, 3173876659687259206, 2274138074269097278, 2679461688670952598, 3165489584746503710, 3291414452612046046, 2057665744518258350, 2444852072647179638, 2831721835497274902, 5, 5, 5, 5, 3174611133688732602, 2219858505207126578, 0, 5, 5, 5, 5, 3003361011966155562, 0, 21, 1152917672003779590, 1652816895743417202, 1283522606414814098, 1697853467282430762, 17, 17, 17, 17, 972773618566487382, 1463665677335665862, 1769910486130481922, 0, 2102877567459515630, 2417927231345044474, 2777880949547068606, 13, 2058141007572688118, 2391407088082885766, 2823347954252561750, 2949290414320770182, 2012849555184602246, 13, 13, 13, 17, 17, 2634249546335669478, 13, 1904692795970010566, 2237783246535097542, 1, 13, 1814946636720356846, 2157219942171262334, 2598185565489102350, 2760174414670109998, 1841651197070560526, 13, 13, 1715867341638188382, 2022111893036539150, 2445071974101007702, 13, 2598106400769964938, 1959062679343823466, 2103177656974572306, 2697652335014067034, 2769709722943831026, 1409622876893920138, 1607781002724695046, 2319164699201567722, 2382091948590316530, 2436267884310174570, 2499370883760528378, 0, 3336573593961757798, 0, 4160283732835680254, 3601900090161110238, 3363375288679705878, 3791885756067593726, 0, 0, 4042262146984918574, 5, 3502357957055761726, 13, 3646820590696480174, 3637738624852499654, 3727955753035308038, 3782360112111295582, 3800427081171475526, 3264313689533295578, 3120128132948151218, 3890023766005517446, 3530501056478395438, 3381811900232326190, 3863213274825710662, 3021189678894103474, 13, 3282978999436885070, 3165867816939306086, 4610525274692771038, 3991233222956609534] ++ tail) = some tail from by
      intro tail
      rfl) suffix947
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix947 = some suffix961 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([4609490488716842002, 953936285914494446, 0, 0, 0, 2742477933674240666, 2769464201029098298, 0, 0, 0, 3503699807757671426, 3391100918052166718, 4610428183030996398, 4409022617899070306] ++ tail) = some tail from by
      intro tail
      rfl) suffix961
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix961 = some suffix966 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([2543164693451643106, 3030401870342046438, 2922095722988111090, 3381920144789323782, 2229262565511693506] ++ tail) = some tail from by
      intro tail
      rfl) suffix966
  | decide +kernel

theorem ok_root : top3L cfg t2cfg MUB6Joint.HintOwners.hinted ((cfg.W0.add T1_4.v).add T2_8.v) T1_4 T2_8 L3 L4 L5 suffix0 = some suffix966 := by
  have h12 : allH [] run_root suffix966 = some suffix966 := rfl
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


end MUB6Joint.Seed0Native.Slab04_08
