import MUB6Joint.FirstArithmetic.Parts.Slab04_02.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab04_02
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_4.v).add T2_2.v).add v.v) T1_4 T2_2 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix43 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([2017625835471466182, 0, 0, 890150012628344830, 0, 0, 9, 1983374254643679230, 0, 1516520095723081438, 584385358423670782, 2165156992329457382, 1777737559829388718, 0, 1, 0, 9, 9, 1174356372126707494, 1, 9, 9, 1697046410216234894, 1, 9, 9, 638682982908374990, 1, 1336925385447522302, 1, 1804336316769782942, 620075084536139774, 1, 2219182088287788902, 2363089898163605174, 1696689920045146110, 1, 562946347072749038, 1480191192161176718, 7638015780589270, 1, 1165330585364668414, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix43
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix43 = some suffix50 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([0, 0, 0, 1993707207908138462, 0, 0, 2417265311410560622] ++ tail) = some tail from by
      intro tail
      rfl) suffix50
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix50 = some suffix58 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([0, 0, 0, 0, 13, 2544389190806269774, 1166428769559072366, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix58
  | decide +kernel

noncomputable def run_root_3 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_4.v).add T2_2.v).add T3_3.v).add v.v) T1_4 T2_2 T3_3 v L5

noncomputable def run_root_3_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_4.v).add T2_2.v).add T3_3.v).add T4_0.v).add v.v) T1_4 T2_2 T3_3 T4_0 v

theorem ok_root_3_0_0 : run_root_3_0 T5_0 suffix58 = some suffix58 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_0 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix58
  | decide +kernel

theorem ok_root_3_0_1 : run_root_3_0 T5_1 suffix58 = some suffix58 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_0 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix58
  | decide +kernel

theorem ok_root_3_0_2 : run_root_3_0 T5_2 suffix58 = some suffix58 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_0 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix58
  | decide +kernel

theorem ok_root_3_0_3 : run_root_3_0 T5_3 suffix58 = some suffix58 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_0 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix58
  | decide +kernel

theorem ok_root_3_0_4 : run_root_3_0 T5_4 suffix58 = some suffix59 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_0 T5_4 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix59
  | decide +kernel

theorem ok_root_3_0_5_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_3.l.v).add T4_0.l.v).add T5_5.l.v) T1_4.l T2_2.l T3_3.l T4_0.l T5_5.l suffix60 = some suffix61 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_3.l.v).add T4_0.l.v).add T5_5.l.v) T1_4.l T2_2.l T3_3.l T4_0.l T5_5.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix61
  | decide +kernel

theorem ok_root_3_0_5_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_3.l.v).add T4_0.l.v).add T5_5.r.v) T1_4.l T2_2.l T3_3.l T4_0.l T5_5.r suffix61 = some suffix63 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_3.l.v).add T4_0.l.v).add T5_5.r.v) T1_4.l T2_2.l T3_3.l T4_0.l T5_5.r ([0, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix63
  | decide +kernel

theorem ok_root_3_0_5_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_3.l.v).add T4_0.r.v).add T5_5.l.v) T1_4.l T2_2.l T3_3.l T4_0.r T5_5.l suffix63 = some suffix63 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_3.l.v).add T4_0.r.v).add T5_5.l.v) T1_4.l T2_2.l T3_3.l T4_0.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix63
  | decide +kernel

theorem ok_root_3_0_5_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_3.l.v).add T4_0.r.v).add T5_5.r.v) T1_4.l T2_2.l T3_3.l T4_0.r T5_5.r suffix63 = some suffix63 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_3.l.v).add T4_0.r.v).add T5_5.r.v) T1_4.l T2_2.l T3_3.l T4_0.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix63
  | decide +kernel

theorem ok_root_3_0_5_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_3.r.v).add T4_0.l.v).add T5_5.l.v) T1_4.l T2_2.l T3_3.r T4_0.l T5_5.l suffix63 = some suffix67 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_3.r.v).add T4_0.l.v).add T5_5.l.v) T1_4.l T2_2.l T3_3.r T4_0.l T5_5.l ([0, 3771993393103695022, 13, 4320596919351724314] ++ tail) = some tail from by
      intro tail
      rfl) suffix67
  | decide +kernel

theorem ok_root_3_0_5_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_3.r.v).add T4_0.l.v).add T5_5.r.v) T1_4.l T2_2.l T3_3.r T4_0.l T5_5.r suffix67 = some suffix72 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_3.r.v).add T4_0.l.v).add T5_5.r.v) T1_4.l T2_2.l T3_3.r T4_0.l T5_5.r ([0, 2858220066452700074, 3753223296628300594, 13, 3798355285330642618] ++ tail) = some tail from by
      intro tail
      rfl) suffix72
  | decide +kernel

theorem ok_root_3_0_5_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_3.r.v).add T4_0.r.v).add T5_5.l.v) T1_4.l T2_2.l T3_3.r T4_0.r T5_5.l suffix72 = some suffix72 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_3.r.v).add T4_0.r.v).add T5_5.l.v) T1_4.l T2_2.l T3_3.r T4_0.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix72
  | decide +kernel

theorem ok_root_3_0_5_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_3.r.v).add T4_0.r.v).add T5_5.r.v) T1_4.l T2_2.l T3_3.r T4_0.r T5_5.r suffix72 = some suffix72 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_3.r.v).add T4_0.r.v).add T5_5.r.v) T1_4.l T2_2.l T3_3.r T4_0.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix72
  | decide +kernel

theorem ok_root_3_0_5_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_3.l.v).add T4_0.l.v).add T5_5.l.v) T1_4.l T2_2.r T3_3.l T4_0.l T5_5.l suffix72 = some suffix76 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_3.l.v).add T4_0.l.v).add T5_5.l.v) T1_4.l T2_2.r T3_3.l T4_0.l T5_5.l ([0, 13, 3055762721764453806, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix76
  | decide +kernel

theorem ok_root_3_0_5_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_3.l.v).add T4_0.l.v).add T5_5.r.v) T1_4.l T2_2.r T3_3.l T4_0.l T5_5.r suffix76 = some suffix128 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_3.l.v).add T4_0.l.v).add T5_5.r.v) T1_4.l T2_2.r T3_3.l T4_0.l T5_5.r ([0, 13, 1840670432850701250, 8158865390995858, 1192631472715705582, 21, 0, 13, 557676702871976314, 2461393124470631758, 52741381695822482, 141670011654281490, 2407736956549024862, 719463241510951490, 2866048587378093758, 783, 321101616142875098, 13, 13, 13, 13, 13, 13, 13, 2839642716595427842, 1642081040832395202, 13, 0, 21, 21, 21, 21, 21, 7214449185154874, 21, 21, 13, 8035565798257802, 21, 13, 21, 21, 7767224806708362, 21, 21, 21, 1199241738615126634, 21, 13, 13, 2425566638304634978, 1052267820206380426] ++ tail) = some tail from by
      intro tail
      rfl) suffix128
  | decide +kernel

theorem ok_root_3_0_5_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_3.l.v).add T4_0.r.v).add T5_5.l.v) T1_4.l T2_2.r T3_3.l T4_0.r T5_5.l suffix128 = some suffix128 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_3.l.v).add T4_0.r.v).add T5_5.l.v) T1_4.l T2_2.r T3_3.l T4_0.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix128
  | decide +kernel

theorem ok_root_3_0_5_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_3.l.v).add T4_0.r.v).add T5_5.r.v) T1_4.l T2_2.r T3_3.l T4_0.r T5_5.r suffix128 = some suffix128 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_3.l.v).add T4_0.r.v).add T5_5.r.v) T1_4.l T2_2.r T3_3.l T4_0.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix128
  | decide +kernel

theorem ok_root_3_0_5_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_3.r.v).add T4_0.l.v).add T5_5.l.v) T1_4.l T2_2.r T3_3.r T4_0.l T5_5.l suffix128 = some suffix138 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_3.r.v).add T4_0.l.v).add T5_5.l.v) T1_4.l T2_2.r T3_3.r T4_0.l T5_5.l ([0, 3825262532421594406, 4607337199599504494, 4166141923165638262, 3778526137397865098, 13, 4553908888879261842, 3752985036076181818, 4409028973161195522, 3341676205512464314] ++ tail) = some tail from by
      intro tail
      rfl) suffix138
  | decide +kernel

theorem ok_root_3_0_5_b13_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.l.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_5.r.l.v) T1_4.l.l T2_2.r.l T3_3.r.l T4_0.l.l T5_5.r.l suffix139 = some suffix161 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.l.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_5.r.l.v) T1_4.l.l T2_2.r.l T3_3.r.l T4_0.l.l T5_5.r.l ([0, 2848799450234793542, 557180463720458714, 3680387681264607198, 9, 2938035813828063182, 385331443454126682, 744722298055682250, 3616440471364722686, 1703980377209228594, 13, 13, 3573122526552541922, 1758779444033562330, 13, 1484353899905801242, 13, 13, 3734464862796065650, 1019, 13, 1604461097290569426] ++ tail) = some tail from by
      intro tail
      rfl) suffix161
  | decide +kernel

theorem ok_root_3_0_5_b13_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.l.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_5.r.r.v) T1_4.l.l T2_2.r.l T3_3.r.l T4_0.l.l T5_5.r.r suffix161 = some suffix168 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.l.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_5.r.r.v) T1_4.l.l T2_2.r.l T3_3.r.l T4_0.l.l T5_5.r.r ([0, 7294001030055578, 9, 259837601487250538, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix168
  | decide +kernel

theorem ok_root_3_0_5_b13_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.l.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_5.r.l.v) T1_4.l.l T2_2.r.l T3_3.r.l T4_0.l.r T5_5.r.l suffix168 = some suffix169 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.l.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_5.r.l.v) T1_4.l.l T2_2.r.l T3_3.r.l T4_0.l.r T5_5.r.l ([2000438553492736378] ++ tail) = some tail from by
      intro tail
      rfl) suffix169
  | decide +kernel

theorem ok_root_3_0_5_b13_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.l.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_5.r.r.v) T1_4.l.l T2_2.r.l T3_3.r.l T4_0.l.r T5_5.r.r suffix169 = some suffix169 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.l.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_5.r.r.v) T1_4.l.l T2_2.r.l T3_3.r.l T4_0.l.r T5_5.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix169
  | decide +kernel

theorem ok_root_3_0_5_b13_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.l.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_5.r.l.v) T1_4.l.l T2_2.r.l T3_3.r.r T4_0.l.l T5_5.r.l suffix169 = some suffix180 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.l.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_5.r.l.v) T1_4.l.l T2_2.r.l T3_3.r.r T4_0.l.l T5_5.r.l ([0, 3508311190630210806, 9, 4607240546154150974, 9, 3958670002618878778, 2419995633550895678, 3197561580017723826, 9, 3715476558858906218, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix180
  | decide +kernel

theorem ok_root_3_0_5_b13_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.l.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_5.r.r.v) T1_4.l.l T2_2.r.l T3_3.r.r T4_0.l.l T5_5.r.r suffix180 = some suffix182 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.l.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_5.r.r.v) T1_4.l.l T2_2.r.l T3_3.r.r T4_0.l.l T5_5.r.r ([0, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix182
  | decide +kernel

theorem ok_root_3_0_5_b13_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.l.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_5.r.l.v) T1_4.l.l T2_2.r.l T3_3.r.r T4_0.l.r T5_5.r.l suffix182 = some suffix182 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.l.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_5.r.l.v) T1_4.l.l T2_2.r.l T3_3.r.r T4_0.l.r T5_5.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix182
  | decide +kernel

theorem ok_root_3_0_5_b13_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.l.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_5.r.r.v) T1_4.l.l T2_2.r.l T3_3.r.r T4_0.l.r T5_5.r.r suffix182 = some suffix182 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.l.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_5.r.r.v) T1_4.l.l T2_2.r.l T3_3.r.r T4_0.l.r T5_5.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix182
  | decide +kernel

theorem ok_root_3_0_5_b13_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.r.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_5.r.l.v) T1_4.l.l T2_2.r.r T3_3.r.l T4_0.l.l T5_5.r.l suffix182 = some suffix215 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.r.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_5.r.l.v) T1_4.l.l T2_2.r.r T3_3.r.l T4_0.l.l T5_5.r.l ([0, 3126329868348846078, 783, 1, 753100726983498050, 2293010766847307774, 1019, 1, 1315092868337478010, 3458857858125672446, 783, 1, 869297253246204426, 3323663175791742182, 1019, 1, 1720381813025204618, 1019, 1019, 13, 1217520071891302090, 4066754971791166526, 1019, 3080467074895731194, 1648938679096596242, 1103, 1019, 2892001461325674994, 1469189684755167034, 1019, 1019, 3089474806294338018, 1846481494994327410] ++ tail) = some tail from by
      intro tail
      rfl) suffix215
  | decide +kernel

theorem ok_root_3_0_5_b13_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.r.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_5.r.r.v) T1_4.l.l T2_2.r.r T3_3.r.l T4_0.l.l T5_5.r.r suffix215 = some suffix245 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.r.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_5.r.r.v) T1_4.l.l T2_2.r.r T3_3.r.l T4_0.l.l T5_5.r.r ([0, 6898322831197922, 21, 114386347869718194, 294302613797545730, 9, 9, 783, 21, 167963479317198586, 21, 783, 6283549944866186, 599627956220503858, 9, 232464245901726842, 7372968366662598, 502002963036140818, 9, 1019, 9, 825629461753935178, 783, 7117950413820862, 573682385203852594, 21, 783, 222719536337339326, 915274946869163378, 411465894249682018] ++ tail) = some tail from by
      intro tail
      rfl) suffix245
  | decide +kernel

theorem ok_root_3_0_5_b13_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.r.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_5.r.l.v) T1_4.l.l T2_2.r.r T3_3.r.l T4_0.l.r T5_5.r.l suffix245 = some suffix246 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.r.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_5.r.l.v) T1_4.l.l T2_2.r.r T3_3.r.l T4_0.l.r T5_5.r.l ([1801445099364104442] ++ tail) = some tail from by
      intro tail
      rfl) suffix246
  | decide +kernel

theorem ok_root_3_0_5_b13_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.r.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_5.r.r.v) T1_4.l.l T2_2.r.r T3_3.r.l T4_0.l.r T5_5.r.r suffix246 = some suffix247 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.r.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_5.r.r.v) T1_4.l.l T2_2.r.r T3_3.r.l T4_0.l.r T5_5.r.r ([779999591762548490] ++ tail) = some tail from by
      intro tail
      rfl) suffix247
  | decide +kernel

theorem ok_root_3_0_5_b13_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.r.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_5.r.l.v) T1_4.l.l T2_2.r.r T3_3.r.r T4_0.l.l T5_5.r.l suffix247 = some suffix270 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.r.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_5.r.l.v) T1_4.l.l T2_2.r.r T3_3.r.r T4_0.l.l T5_5.r.l ([0, 3323663657196555294, 2152728322085423690, 1972583821704399170, 2549045282257045986, 3269620487228566426, 2359893801400101402, 2152727815020226898, 2621102747156916674, 3652425562613246634, 1019, 3098482671394163090, 2089676639291770738, 3517318252354693658, 2684152734467901458, 9, 3544339386019752546, 1019, 3080468470193219970, 2269820787134007250, 3431749910789966322, 2747203103125039178, 2504008422746548234] ++ tail) = some tail from by
      intro tail
      rfl) suffix270
  | decide +kernel

theorem ok_root_3_0_5_b13_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.r.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_5.r.r.v) T1_4.l.l T2_2.r.r T3_3.r.r T4_0.l.l T5_5.r.r suffix270 = some suffix288 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.r.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_5.r.r.v) T1_4.l.l T2_2.r.r T3_3.r.r T4_0.l.l T5_5.r.r ([0, 9, 941392466900887466, 9, 1031331946822952818, 9, 1639318561817552890, 1019, 9, 9, 9, 1019, 573437872714548222, 1252412210109334962, 9, 1684354103177684410, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix288
  | decide +kernel

theorem ok_root_3_0_5_b13_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.r.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_5.r.l.v) T1_4.l.l T2_2.r.r T3_3.r.r T4_0.l.r T5_5.r.l suffix288 = some suffix289 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.r.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_5.r.l.v) T1_4.l.l T2_2.r.r T3_3.r.r T4_0.l.r T5_5.r.l ([2359892436184803306] ++ tail) = some tail from by
      intro tail
      rfl) suffix289
  | decide +kernel

theorem ok_root_3_0_5_b13_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.r.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_5.r.r.v) T1_4.l.l T2_2.r.r T3_3.r.r T4_0.l.r T5_5.r.r suffix289 = some suffix290 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.r.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_5.r.r.v) T1_4.l.l T2_2.r.r T3_3.r.r T4_0.l.r T5_5.r.r ([1450332781374641746] ++ tail) = some tail from by
      intro tail
      rfl) suffix290
  | decide +kernel

theorem ok_root_3_0_5_b13_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.l.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_5.r.l.v) T1_4.l.r T2_2.r.l T3_3.r.l T4_0.l.l T5_5.r.l suffix290 = some suffix303 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.l.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_5.r.l.v) T1_4.l.r T2_2.r.l T3_3.r.l T4_0.l.l T5_5.r.l ([0, 13, 13, 13, 13, 13, 13, 2312875494071691530, 13, 13, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix303
  | decide +kernel

theorem ok_root_3_0_5_b13_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.l.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_5.r.r.v) T1_4.l.r T2_2.r.l T3_3.r.l T4_0.l.l T5_5.r.r suffix303 = some suffix304 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.l.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_5.r.r.v) T1_4.l.r T2_2.r.l T3_3.r.l T4_0.l.l T5_5.r.r ([1722864618267743298] ++ tail) = some tail from by
      intro tail
      rfl) suffix304
  | decide +kernel

theorem ok_root_3_0_5_b13_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.l.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_5.r.l.v) T1_4.l.r T2_2.r.l T3_3.r.l T4_0.l.r T5_5.r.l suffix304 = some suffix305 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.l.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_5.r.l.v) T1_4.l.r T2_2.r.l T3_3.r.l T4_0.l.r T5_5.r.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix305
  | decide +kernel

theorem ok_root_3_0_5_b13_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.l.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_5.r.r.v) T1_4.l.r T2_2.r.l T3_3.r.l T4_0.l.r T5_5.r.r suffix305 = some suffix306 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.l.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_5.r.r.v) T1_4.l.r T2_2.r.l T3_3.r.l T4_0.l.r T5_5.r.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix306
  | decide +kernel

theorem ok_root_3_0_5_b13_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.l.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_5.r.l.v) T1_4.l.r T2_2.r.l T3_3.r.r T4_0.l.l T5_5.r.l suffix306 = some suffix330 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.l.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_5.r.l.v) T1_4.l.r T2_2.r.l T3_3.r.r T4_0.l.l T5_5.r.l ([0, 4130931163934189618, 9, 4553144818864744610, 4328315491403335754, 2608336860085118598, 3526323094844323762, 9, 4048742055396968570, 2891590043449853210, 3404727231588050954, 9, 13, 13, 4607688227986965938, 9, 3635891446393959994, 2694929396438438558, 13, 13, 4553143912762385842, 2991240032111563470, 3661431461547071002, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix330
  | decide +kernel

theorem ok_root_3_0_5_b13_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.l.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_5.r.r.v) T1_4.l.r T2_2.r.l T3_3.r.r T4_0.l.l T5_5.r.r suffix330 = some suffix335 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.l.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_5.r.r.v) T1_4.l.r T2_2.r.l T3_3.r.r T4_0.l.l T5_5.r.r ([0, 9, 1632538277757374870, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix335
  | decide +kernel

theorem ok_root_3_0_5_b13_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.l.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_5.r.l.v) T1_4.l.r T2_2.r.l T3_3.r.r T4_0.l.r T5_5.r.l suffix335 = some suffix336 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.l.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_5.r.l.v) T1_4.l.r T2_2.r.l T3_3.r.r T4_0.l.r T5_5.r.l ([2891685327300367898] ++ tail) = some tail from by
      intro tail
      rfl) suffix336
  | decide +kernel

theorem ok_root_3_0_5_b13_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.l.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_5.r.r.v) T1_4.l.r T2_2.r.l T3_3.r.r T4_0.l.r T5_5.r.r suffix336 = some suffix337 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.l.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_5.r.r.v) T1_4.l.r T2_2.r.l T3_3.r.r T4_0.l.r T5_5.r.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix337
  | decide +kernel

theorem ok_root_3_0_5_b13_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.r.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_5.r.l.v) T1_4.l.r T2_2.r.r T3_3.r.l T4_0.l.l T5_5.r.l suffix337 = some suffix366 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.r.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_5.r.l.v) T1_4.l.r T2_2.r.r T3_3.r.l T4_0.l.l T5_5.r.l ([0, 13, 13, 13, 3460224672269998130, 1019, 13, 1955723442816718082, 3145544443956066378, 2218119580888995314, 13, 13, 3770423290560444546, 1019, 3297026360894863354, 2153481835898729834, 13, 13, 13, 13, 13, 13, 13, 13, 13, 3397446956203046610, 2632090107024028738, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix366
  | decide +kernel

theorem ok_root_3_0_5_b13_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.r.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_5.r.r.v) T1_4.l.r T2_2.r.r T3_3.r.l T4_0.l.l T5_5.r.r suffix366 = some suffix398 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.r.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_5.r.r.v) T1_4.l.r T2_2.r.r T3_3.r.l T4_0.l.l T5_5.r.r ([0, 728193477195453078, 259820108085973526, 13, 13, 1019, 502487315087798846, 1132181382411867094, 9, 934989744230626014, 304636227804082686, 988382226578142150, 21, 1019, 565273887210009134, 1217406783538795494, 690934777636115246, 13, 13, 13, 1416778121742307646, 835964179565850878, 13, 13, 13, 737209824688730326, 13, 13, 1596605593332740502, 898794693498466518, 1542043565863989958, 970403695382221334] ++ tail) = some tail from by
      intro tail
      rfl) suffix398
  | decide +kernel

theorem ok_root_3_0_5_b13_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.r.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_5.r.l.v) T1_4.l.r T2_2.r.r T3_3.r.l T4_0.l.r T5_5.r.l suffix398 = some suffix399 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.r.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_5.r.l.v) T1_4.l.r T2_2.r.r T3_3.r.l T4_0.l.r T5_5.r.l ([2432581524013209242] ++ tail) = some tail from by
      intro tail
      rfl) suffix399
  | decide +kernel

theorem ok_root_3_0_5_b13_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.r.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_5.r.r.v) T1_4.l.r T2_2.r.r T3_3.r.l T4_0.l.r T5_5.r.r suffix399 = some suffix400 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.r.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_5.r.r.v) T1_4.l.r T2_2.r.r T3_3.r.l T4_0.l.r T5_5.r.r ([1469335456154531074] ++ tail) = some tail from by
      intro tail
      rfl) suffix400
  | decide +kernel

theorem ok_root_3_0_5_b13_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.r.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_5.r.l.v) T1_4.l.r T2_2.r.r T3_3.r.r T4_0.l.l T5_5.r.l suffix400 = some suffix433 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.r.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_5.r.l.v) T1_4.l.r T2_2.r.r T3_3.r.r T4_0.l.l T5_5.r.l ([0, 4183848966081636466, 1019, 3368697665821030378, 2270162740200256850, 3787533534422567042, 2891317544636294546, 3278626665129396258, 2549043749609858570, 3958669534066305186, 1019, 3314654852204877858, 2431949480786400698, 3661432925001713810, 2927346470026249794, 17, 2612094290069628546, 3815591228741129786, 2820528808744874582, 13, 2459840891267781542, 4183849292654450242, 3098789977458537142, 3499302261198386818, 2693298876638041070, 4121290645509445202, 3000255262587089638, 3625446086337877570, 2594632426697257990, 3994698490225645242, 3206568736852439902, 3440755753532708570, 2774223155470259338] ++ tail) = some tail from by
      intro tail
      rfl) suffix433
  | decide +kernel

theorem ok_root_3_0_5_b13_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.r.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_5.r.r.v) T1_4.l.r T2_2.r.r T3_3.r.r T4_0.l.l T5_5.r.r suffix433 = some suffix461 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.r.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_5.r.r.v) T1_4.l.r T2_2.r.r T3_3.r.r T4_0.l.l T5_5.r.r ([0, 1019, 9, 9, 1721279212694283150, 9, 1019, 834936286517117550, 1486994510544466970, 9, 1846887549900645262, 1122639412483252910, 1765628950504027234, 1659260885668450694, 1033612986775007518, 1622801080091513534, 9, 1910803526623244758, 9, 9, 1784992277982835030, 1105424341748052230, 1712556469124854462, 1150082011532628526, 2036504179856667062, 1325582312346333502, 1928153751390442238, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix461
  | decide +kernel

theorem ok_root_3_0_5_b13_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.r.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_5.r.l.v) T1_4.l.r T2_2.r.r T3_3.r.r T4_0.l.r T5_5.r.l suffix461 = some suffix462 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.r.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_5.r.l.v) T1_4.l.r T2_2.r.r T3_3.r.r T4_0.l.r T5_5.r.l ([2711172455853348322] ++ tail) = some tail from by
      intro tail
      rfl) suffix462
  | decide +kernel

theorem ok_root_3_0_5_b13_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.r.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_5.r.r.v) T1_4.l.r T2_2.r.r T3_3.r.r T4_0.l.r T5_5.r.r suffix462 = some suffix463 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.r.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_5.r.r.v) T1_4.l.r T2_2.r.r T3_3.r.r T4_0.l.r T5_5.r.r ([1883003199749010514] ++ tail) = some tail from by
      intro tail
      rfl) suffix463
  | decide +kernel

theorem ok_root_3_0_5_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_3.r.v).add T4_0.l.v).add T5_5.r.v) T1_4.l T2_2.r T3_3.r T4_0.l T5_5.r suffix138 = some suffix463 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_4.l T2_2.r T3_3.r T4_0.l T5_5.r suffix139 = some suffix463
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix290)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix182)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix169)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix168)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix161)
            · exact ok_root_3_0_5_b13_b0
            · exact ok_root_3_0_5_b13_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix169)
            · exact ok_root_3_0_5_b13_b2
            · exact ok_root_3_0_5_b13_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix182)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix180)
            · exact ok_root_3_0_5_b13_b4
            · exact ok_root_3_0_5_b13_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix182)
            · exact ok_root_3_0_5_b13_b6
            · exact ok_root_3_0_5_b13_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix247)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix245)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix215)
            · exact ok_root_3_0_5_b13_b8
            · exact ok_root_3_0_5_b13_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix246)
            · exact ok_root_3_0_5_b13_b10
            · exact ok_root_3_0_5_b13_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix288)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix270)
            · exact ok_root_3_0_5_b13_b12
            · exact ok_root_3_0_5_b13_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix289)
            · exact ok_root_3_0_5_b13_b14
            · exact ok_root_3_0_5_b13_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix337)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix306)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix304)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix303)
            · exact ok_root_3_0_5_b13_b16
            · exact ok_root_3_0_5_b13_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix305)
            · exact ok_root_3_0_5_b13_b18
            · exact ok_root_3_0_5_b13_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix335)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix330)
            · exact ok_root_3_0_5_b13_b20
            · exact ok_root_3_0_5_b13_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix336)
            · exact ok_root_3_0_5_b13_b22
            · exact ok_root_3_0_5_b13_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix400)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix398)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix366)
            · exact ok_root_3_0_5_b13_b24
            · exact ok_root_3_0_5_b13_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix399)
            · exact ok_root_3_0_5_b13_b26
            · exact ok_root_3_0_5_b13_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix461)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix433)
            · exact ok_root_3_0_5_b13_b28
            · exact ok_root_3_0_5_b13_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix462)
            · exact ok_root_3_0_5_b13_b30
            · exact ok_root_3_0_5_b13_b31

theorem ok_root_3_0_5_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_3.r.v).add T4_0.r.v).add T5_5.l.v) T1_4.l T2_2.r T3_3.r T4_0.r T5_5.l suffix463 = some suffix463 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_3.r.v).add T4_0.r.v).add T5_5.l.v) T1_4.l T2_2.r T3_3.r T4_0.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix463
  | decide +kernel

theorem ok_root_3_0_5_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_3.r.v).add T4_0.r.v).add T5_5.r.v) T1_4.l T2_2.r T3_3.r T4_0.r T5_5.r suffix463 = some suffix464 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_3.r.v).add T4_0.r.v).add T5_5.r.v) T1_4.l T2_2.r T3_3.r T4_0.r T5_5.r ([2008848219717859226] ++ tail) = some tail from by
      intro tail
      rfl) suffix464
  | decide +kernel

theorem ok_root_3_0_5_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_3.l.v).add T4_0.l.v).add T5_5.l.v) T1_4.r T2_2.l T3_3.l T4_0.l T5_5.l suffix464 = some suffix464 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_3.l.v).add T4_0.l.v).add T5_5.l.v) T1_4.r T2_2.l T3_3.l T4_0.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix464
  | decide +kernel

theorem ok_root_3_0_5_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_3.l.v).add T4_0.l.v).add T5_5.r.v) T1_4.r T2_2.l T3_3.l T4_0.l T5_5.r suffix464 = some suffix465 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_3.l.v).add T4_0.l.v).add T5_5.r.v) T1_4.r T2_2.l T3_3.l T4_0.l T5_5.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix465
  | decide +kernel

theorem ok_root_3_0_5_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_3.l.v).add T4_0.r.v).add T5_5.l.v) T1_4.r T2_2.l T3_3.l T4_0.r T5_5.l suffix465 = some suffix465 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_3.l.v).add T4_0.r.v).add T5_5.l.v) T1_4.r T2_2.l T3_3.l T4_0.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix465
  | decide +kernel

theorem ok_root_3_0_5_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_3.l.v).add T4_0.r.v).add T5_5.r.v) T1_4.r T2_2.l T3_3.l T4_0.r T5_5.r suffix465 = some suffix465 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_3.l.v).add T4_0.r.v).add T5_5.r.v) T1_4.r T2_2.l T3_3.l T4_0.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix465
  | decide +kernel

theorem ok_root_3_0_5_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_3.r.v).add T4_0.l.v).add T5_5.l.v) T1_4.r T2_2.l T3_3.r T4_0.l T5_5.l suffix465 = some suffix466 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_3.r.v).add T4_0.l.v).add T5_5.l.v) T1_4.r T2_2.l T3_3.r T4_0.l T5_5.l ([3582595918595540762] ++ tail) = some tail from by
      intro tail
      rfl) suffix466
  | decide +kernel

theorem ok_root_3_0_5_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_3.r.v).add T4_0.l.v).add T5_5.r.v) T1_4.r T2_2.l T3_3.r T4_0.l T5_5.r suffix466 = some suffix467 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_3.r.v).add T4_0.l.v).add T5_5.r.v) T1_4.r T2_2.l T3_3.r T4_0.l T5_5.r ([3307973098823288162] ++ tail) = some tail from by
      intro tail
      rfl) suffix467
  | decide +kernel

theorem ok_root_3_0_5_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_3.r.v).add T4_0.r.v).add T5_5.l.v) T1_4.r T2_2.l T3_3.r T4_0.r T5_5.l suffix467 = some suffix467 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_3.r.v).add T4_0.r.v).add T5_5.l.v) T1_4.r T2_2.l T3_3.r T4_0.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix467
  | decide +kernel

theorem ok_root_3_0_5_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_3.r.v).add T4_0.r.v).add T5_5.r.v) T1_4.r T2_2.l T3_3.r T4_0.r T5_5.r suffix467 = some suffix467 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_3.r.v).add T4_0.r.v).add T5_5.r.v) T1_4.r T2_2.l T3_3.r T4_0.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix467
  | decide +kernel

theorem ok_root_3_0_5_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_3.l.v).add T4_0.l.v).add T5_5.l.v) T1_4.r T2_2.r T3_3.l T4_0.l T5_5.l suffix467 = some suffix468 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_3.l.v).add T4_0.l.v).add T5_5.l.v) T1_4.r T2_2.r T3_3.l T4_0.l T5_5.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix468
  | decide +kernel

theorem ok_root_3_0_5_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_3.l.v).add T4_0.l.v).add T5_5.r.v) T1_4.r T2_2.r T3_3.l T4_0.l T5_5.r suffix468 = some suffix469 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_3.l.v).add T4_0.l.v).add T5_5.r.v) T1_4.r T2_2.r T3_3.l T4_0.l T5_5.r ([2767857802489374426] ++ tail) = some tail from by
      intro tail
      rfl) suffix469
  | decide +kernel

theorem ok_root_3_0_5_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_3.l.v).add T4_0.r.v).add T5_5.l.v) T1_4.r T2_2.r T3_3.l T4_0.r T5_5.l suffix469 = some suffix469 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_3.l.v).add T4_0.r.v).add T5_5.l.v) T1_4.r T2_2.r T3_3.l T4_0.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix469
  | decide +kernel

theorem ok_root_3_0_5_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_3.l.v).add T4_0.r.v).add T5_5.r.v) T1_4.r T2_2.r T3_3.l T4_0.r T5_5.r suffix469 = some suffix469 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_3.l.v).add T4_0.r.v).add T5_5.r.v) T1_4.r T2_2.r T3_3.l T4_0.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix469
  | decide +kernel

theorem ok_root_3_0_5_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_3.r.v).add T4_0.l.v).add T5_5.l.v) T1_4.r T2_2.r T3_3.r T4_0.l T5_5.l suffix469 = some suffix477 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_3.r.v).add T4_0.l.v).add T5_5.l.v) T1_4.r T2_2.r T3_3.r T4_0.l T5_5.l ([0, 13, 4059247403493787178, 13, 4328816868366480754, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix477
  | decide +kernel

theorem ok_root_3_0_5_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_3.r.v).add T4_0.l.v).add T5_5.r.v) T1_4.r T2_2.r T3_3.r T4_0.l T5_5.r suffix477 = some suffix498 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_3.r.v).add T4_0.l.v).add T5_5.r.v) T1_4.r T2_2.r T3_3.r T4_0.l T5_5.r ([0, 13, 13, 3653941029984383822, 2775959632533049534, 13, 13, 3163541251210614002, 2397999684313297166, 13, 13, 3860319362854203766, 2640377067005947910, 3125837048674341822, 2333705630293619358, 13, 3118505607900409862, 3762062605279678790, 2992141347751251974, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix498
  | decide +kernel

theorem ok_root_3_0_5_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_3.r.v).add T4_0.r.v).add T5_5.l.v) T1_4.r T2_2.r T3_3.r T4_0.r T5_5.l suffix498 = some suffix498 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_3.r.v).add T4_0.r.v).add T5_5.l.v) T1_4.r T2_2.r T3_3.r T4_0.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix498
  | decide +kernel

theorem ok_root_3_0_5_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_3.r.v).add T4_0.r.v).add T5_5.r.v) T1_4.r T2_2.r T3_3.r T4_0.r T5_5.r suffix498 = some suffix499 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_3.r.v).add T4_0.r.v).add T5_5.r.v) T1_4.r T2_2.r T3_3.r T4_0.r T5_5.r ([2829206154460476802] ++ tail) = some tail from by
      intro tail
      rfl) suffix499
  | decide +kernel

theorem ok_root_3_0_5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_4.v).add T2_2.v).add T3_3.v).add T4_0.v).add T5_5.v) T1_4 T2_2 T3_3 T4_0 T5_5 suffix59 = some suffix499 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_4 T2_2 T3_3 T4_0 T5_5 suffix60 = some suffix499
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix464)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix72)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix63)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix63)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix61)
            · exact ok_root_3_0_5_b0
            · exact ok_root_3_0_5_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix63)
            · exact ok_root_3_0_5_b2
            · exact ok_root_3_0_5_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix72)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix67)
            · exact ok_root_3_0_5_b4
            · exact ok_root_3_0_5_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix72)
            · exact ok_root_3_0_5_b6
            · exact ok_root_3_0_5_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix128)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix128)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix76)
            · exact ok_root_3_0_5_b8
            · exact ok_root_3_0_5_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix128)
            · exact ok_root_3_0_5_b10
            · exact ok_root_3_0_5_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix463)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix138)
            · exact ok_root_3_0_5_b12
            · exact ok_root_3_0_5_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix463)
            · exact ok_root_3_0_5_b14
            · exact ok_root_3_0_5_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix467)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix465)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix465)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix464)
            · exact ok_root_3_0_5_b16
            · exact ok_root_3_0_5_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix465)
            · exact ok_root_3_0_5_b18
            · exact ok_root_3_0_5_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix467)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix466)
            · exact ok_root_3_0_5_b20
            · exact ok_root_3_0_5_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix467)
            · exact ok_root_3_0_5_b22
            · exact ok_root_3_0_5_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix469)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix469)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix468)
            · exact ok_root_3_0_5_b24
            · exact ok_root_3_0_5_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix469)
            · exact ok_root_3_0_5_b26
            · exact ok_root_3_0_5_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix498)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix477)
            · exact ok_root_3_0_5_b28
            · exact ok_root_3_0_5_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix498)
            · exact ok_root_3_0_5_b30
            · exact ok_root_3_0_5_b31

theorem ok_root_3_0_6 : run_root_3_0 T5_6 suffix499 = some suffix514 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_0 T5_6 ([0, 7451969147668466, 0, 6722787375539538, 474341140266001414, 556152398875603478, 21, 1158966804219040094, 9, 843093889701566066, 0, 1461436783647232006, 1839194524546904070, 1676563294564512166, 1928728851806573534] ++ tail) = some tail from by
      intro tail
      rfl) suffix514
  | decide +kernel

theorem ok_root_3_0_7 : run_root_3_0 T5_7 suffix514 = some suffix514 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_0 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix514
  | decide +kernel

theorem ok_root_3_0_8 : run_root_3_0 T5_8 suffix514 = some suffix514 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_0 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix514
  | decide +kernel


end MUB6Joint.Seed0Native.Slab04_02
