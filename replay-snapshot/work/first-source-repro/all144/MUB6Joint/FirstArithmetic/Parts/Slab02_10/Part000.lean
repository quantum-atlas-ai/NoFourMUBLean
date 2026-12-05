import MUB6Joint.FirstArithmetic.Parts.Slab02_10.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab02_10
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_2.v).add T2_10.v).add v.v) T1_2 T2_10 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix7 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([0, 548355774815857562, 1651451947936844346, 0, 3236985357878697614, 5, 2876429931896642630] ++ tail) = some tail from by
      intro tail
      rfl) suffix7
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix7 = some suffix44 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([6028680516889154, 0, 0, 21, 21, 6838057256024562, 21, 21, 21, 21, 6697337123723674, 21, 21, 0, 6337366406363938, 7031266695096882, 13, 6873023029054002, 2399577101336427422, 0, 0, 7418787313318266, 7778556020087450, 7576160438336050, 7602694536641042, 7426901709765002, 8064815012051042, 0, 7532651769698890, 556427182301665634, 7383242968775138, 223284075437243186, 494312944360012018, 0, 3547437934657985550, 3299064266828552930, 3218289555509615418] ++ tail) = some tail from by
      intro tail
      rfl) suffix44
  | decide +kernel

noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_2.v).add T2_10.v).add T3_2.v).add v.v) T1_2 T2_10 T3_2 v L5

theorem ok_root_2_0 : run_root_2 T4_0 suffix44 = some suffix44 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix44
  | decide +kernel

theorem ok_root_2_1 : run_root_2 T4_1 suffix44 = some suffix45 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_1 ([1886080263938319514] ++ tail) = some tail from by
      intro tail
      rfl) suffix45
  | decide +kernel

theorem ok_root_2_2 : run_root_2 T4_2 suffix45 = some suffix48 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_2 ([0, 166641757468822178, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix48
  | decide +kernel

theorem ok_root_2_3 : run_root_2 T4_3 suffix48 = some suffix97 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_3 ([0, 3080469568236718962, 3053448193500457914, 2747203526465047466, 2450116522700852558, 2855289733064747898, 2864297133872647058, 3715477496945134942, 1729910018983144694, 0, 2062656880989695238, 17, 2206772284178361382, 17, 17, 17, 3661434353408847182, 173245403662119774, 0, 6099546521516450, 21, 5365099211651666, 6064353786001650, 21, 0, 17, 500497689666247434, 1594415001776430118, 17, 17, 17, 6371899205462626, 212504808084544558, 17, 1918541436000324322, 662037706975517554, 1702368980010355682, 329413680623393402, 1405334186439420890, 17, 17, 17, 2269822086575442578, 5514564131973874, 6248805593721386, 194490409864276970, 17, 4670620213467794, 1549246472831838938] ++ tail) = some tail from by
      intro tail
      rfl) suffix97
  | decide +kernel

noncomputable def run_root_2_4 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_2.v).add T2_10.v).add T3_2.v).add T4_4.v).add v.v) T1_2 T2_10 T3_2 T4_4 v

theorem ok_root_2_4_0 : run_root_2_4 T5_0 suffix97 = some suffix165 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_0 ([0, 2918340431989746734, 2801247202304428962, 1910608105618910302, 0, 2305851491915476318, 17, 3080469855181835446, 2981390616294828818, 1342081257817526174, 2117658463095835990, 17, 2648124132367502862, 2684152749099019318, 3197686276676177494, 2431952582623947778, 2738821733231930026, 17, 3161534923804928898, 3044441299213781418, 3526326724745161530, 1594511759423597926, 2162343543503637662, 2757491122843126966, 2332872412865293090, 2774225330445888662, 0, 17, 17, 3787534639702858066, 9, 17, 17, 17, 17, 17, 17, 2846282034684836894, 2910449592748002510, 17, 17, 17, 17, 17, 3368718905691376266, 3976686593354180266, 3914656518995535866, 17, 17, 17, 17, 17, 1999642211881922134, 2981390921677588874, 3279323842511670114, 17, 17, 17, 17, 3287635764499844222, 3859592933944266166, 0, 3350878749283769366, 3589377188147861626, 2712832980613007882, 3458772395612891562, 3653130720482061066, 3797724947735975794] ++ tail) = some tail from by
      intro tail
      rfl) suffix165
  | decide +kernel

theorem ok_root_2_4_1 : run_root_2_4 T5_1 suffix165 = some suffix165 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix165
  | decide +kernel

theorem ok_root_2_4_2 : run_root_2_4 T5_2 suffix165 = some suffix165 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix165
  | decide +kernel

theorem ok_root_2_4_3 : run_root_2_4 T5_3 suffix165 = some suffix165 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix165
  | decide +kernel

theorem ok_root_2_4_4 : run_root_2_4 T5_4 suffix165 = some suffix165 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix165
  | decide +kernel

theorem ok_root_2_4_5 : run_root_2_4 T5_5 suffix165 = some suffix165 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix165
  | decide +kernel

theorem ok_root_2_4_6 : run_root_2_4 T5_6 suffix165 = some suffix165 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix165
  | decide +kernel

theorem ok_root_2_4_7 : run_root_2_4 T5_7 suffix165 = some suffix165 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix165
  | decide +kernel

theorem ok_root_2_4_8 : run_root_2_4 T5_8 suffix165 = some suffix165 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix165
  | decide +kernel

theorem ok_root_2_4_9 : run_root_2_4 T5_9 suffix165 = some suffix165 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix165
  | decide +kernel

theorem ok_root_2_4_10 : run_root_2_4 T5_10 suffix165 = some suffix180 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_10 ([0, 7338915085277570, 6750723186136666, 0, 21, 21, 7532386073082170, 21, 7206836502976594, 21, 21, 21, 7303894509278810, 7932981511222690, 6574141020149482] ++ tail) = some tail from by
      intro tail
      rfl) suffix180
  | decide +kernel

theorem ok_root_2_4_11_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_2.l.v).add T4_4.l.v).add T5_11.l.v) T1_2.l T2_10.l T3_2.l T4_4.l T5_11.l suffix181 = some suffix182 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_2.l.v).add T4_4.l.v).add T5_11.l.v) T1_2.l T2_10.l T3_2.l T4_4.l T5_11.l ([591585587018496450] ++ tail) = some tail from by
      intro tail
      rfl) suffix182
  | decide +kernel

theorem ok_root_2_4_11_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_2.l.v).add T4_4.l.v).add T5_11.r.v) T1_2.l T2_10.l T3_2.l T4_4.l T5_11.r suffix182 = some suffix182 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_2.l.v).add T4_4.l.v).add T5_11.r.v) T1_2.l T2_10.l T3_2.l T4_4.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix182
  | decide +kernel

theorem ok_root_2_4_11_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_2.l.v).add T4_4.r.v).add T5_11.l.v) T1_2.l T2_10.l T3_2.l T4_4.r T5_11.l suffix182 = some suffix182 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_2.l.v).add T4_4.r.v).add T5_11.l.v) T1_2.l T2_10.l T3_2.l T4_4.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix182
  | decide +kernel

theorem ok_root_2_4_11_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_2.l.v).add T4_4.r.v).add T5_11.r.v) T1_2.l T2_10.l T3_2.l T4_4.r T5_11.r suffix182 = some suffix182 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_2.l.v).add T4_4.r.v).add T5_11.r.v) T1_2.l T2_10.l T3_2.l T4_4.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix182
  | decide +kernel

theorem ok_root_2_4_11_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_2.r.v).add T4_4.l.v).add T5_11.l.v) T1_2.l T2_10.l T3_2.r T4_4.l T5_11.l suffix182 = some suffix182 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_2.r.v).add T4_4.l.v).add T5_11.l.v) T1_2.l T2_10.l T3_2.r T4_4.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix182
  | decide +kernel

theorem ok_root_2_4_11_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_2.r.v).add T4_4.l.v).add T5_11.r.v) T1_2.l T2_10.l T3_2.r T4_4.l T5_11.r suffix182 = some suffix183 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_2.r.v).add T4_4.l.v).add T5_11.r.v) T1_2.l T2_10.l T3_2.r T4_4.l T5_11.r ([2431951921665084074] ++ tail) = some tail from by
      intro tail
      rfl) suffix183
  | decide +kernel

theorem ok_root_2_4_11_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_2.r.v).add T4_4.r.v).add T5_11.l.v) T1_2.l T2_10.l T3_2.r T4_4.r T5_11.l suffix183 = some suffix183 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_2.r.v).add T4_4.r.v).add T5_11.l.v) T1_2.l T2_10.l T3_2.r T4_4.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix183
  | decide +kernel

theorem ok_root_2_4_11_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_2.r.v).add T4_4.r.v).add T5_11.r.v) T1_2.l T2_10.l T3_2.r T4_4.r T5_11.r suffix183 = some suffix183 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_2.r.v).add T4_4.r.v).add T5_11.r.v) T1_2.l T2_10.l T3_2.r T4_4.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix183
  | decide +kernel

theorem ok_root_2_4_11_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_2.l.v).add T4_4.l.v).add T5_11.l.v) T1_2.l T2_10.r T3_2.l T4_4.l T5_11.l suffix183 = some suffix194 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_2.l.v).add T4_4.l.v).add T5_11.l.v) T1_2.l T2_10.r T3_2.l T4_4.l T5_11.l ([0, 6802820920883994, 6592117786238038, 14372442722008286, 21, 6960880305585106, 7488387744652074, 34466262154656830, 21, 6283564244319270, 6679258520812702] ++ tail) = some tail from by
      intro tail
      rfl) suffix194
  | decide +kernel

theorem ok_root_2_4_11_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_2.l.v).add T4_4.l.v).add T5_11.r.v) T1_2.l T2_10.r T3_2.l T4_4.l T5_11.r suffix194 = some suffix195 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_2.l.v).add T4_4.l.v).add T5_11.r.v) T1_2.l T2_10.r T3_2.l T4_4.l T5_11.r ([438463053658733546] ++ tail) = some tail from by
      intro tail
      rfl) suffix195
  | decide +kernel

theorem ok_root_2_4_11_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_2.l.v).add T4_4.r.v).add T5_11.l.v) T1_2.l T2_10.r T3_2.l T4_4.r T5_11.l suffix195 = some suffix196 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_2.l.v).add T4_4.r.v).add T5_11.l.v) T1_2.l T2_10.r T3_2.l T4_4.r T5_11.l ([539247506391349554] ++ tail) = some tail from by
      intro tail
      rfl) suffix196
  | decide +kernel

theorem ok_root_2_4_11_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_2.l.v).add T4_4.r.v).add T5_11.r.v) T1_2.l T2_10.r T3_2.l T4_4.r T5_11.r suffix196 = some suffix196 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_2.l.v).add T4_4.r.v).add T5_11.r.v) T1_2.l T2_10.r T3_2.l T4_4.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix196
  | decide +kernel

theorem ok_root_2_4_11_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_2.r.v).add T4_4.l.v).add T5_11.l.v) T1_2.l T2_10.r T3_2.r T4_4.l T5_11.l suffix196 = some suffix197 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_2.r.v).add T4_4.l.v).add T5_11.l.v) T1_2.l T2_10.r T3_2.r T4_4.l T5_11.l ([67870393070779090] ++ tail) = some tail from by
      intro tail
      rfl) suffix197
  | decide +kernel

theorem ok_root_2_4_11_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_2.r.v).add T4_4.l.v).add T5_11.r.v) T1_2.l T2_10.r T3_2.r T4_4.l T5_11.r suffix197 = some suffix198 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_2.r.v).add T4_4.l.v).add T5_11.r.v) T1_2.l T2_10.r T3_2.r T4_4.l T5_11.r ([1937420290346712218] ++ tail) = some tail from by
      intro tail
      rfl) suffix198
  | decide +kernel

theorem ok_root_2_4_11_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_2.r.v).add T4_4.r.v).add T5_11.l.v) T1_2.l T2_10.r T3_2.r T4_4.r T5_11.l suffix198 = some suffix198 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_2.r.v).add T4_4.r.v).add T5_11.l.v) T1_2.l T2_10.r T3_2.r T4_4.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix198
  | decide +kernel

theorem ok_root_2_4_11_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_2.r.v).add T4_4.r.v).add T5_11.r.v) T1_2.l T2_10.r T3_2.r T4_4.r T5_11.r suffix198 = some suffix199 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_2.r.v).add T4_4.r.v).add T5_11.r.v) T1_2.l T2_10.r T3_2.r T4_4.r T5_11.r ([2171762969283205858] ++ tail) = some tail from by
      intro tail
      rfl) suffix199
  | decide +kernel

theorem ok_root_2_4_11_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_2.l.v).add T4_4.l.v).add T5_11.l.v) T1_2.r T2_10.l T3_2.l T4_4.l T5_11.l suffix199 = some suffix200 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_2.l.v).add T4_4.l.v).add T5_11.l.v) T1_2.r T2_10.l T3_2.l T4_4.l T5_11.l ([519554424603564122] ++ tail) = some tail from by
      intro tail
      rfl) suffix200
  | decide +kernel

theorem ok_root_2_4_11_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_2.l.v).add T4_4.l.v).add T5_11.r.v) T1_2.r T2_10.l T3_2.l T4_4.l T5_11.r suffix200 = some suffix201 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_2.l.v).add T4_4.l.v).add T5_11.r.v) T1_2.r T2_10.l T3_2.l T4_4.l T5_11.r ([1433283754082892378] ++ tail) = some tail from by
      intro tail
      rfl) suffix201
  | decide +kernel

theorem ok_root_2_4_11_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_2.l.v).add T4_4.r.v).add T5_11.l.v) T1_2.r T2_10.l T3_2.l T4_4.r T5_11.l suffix201 = some suffix201 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_2.l.v).add T4_4.r.v).add T5_11.l.v) T1_2.r T2_10.l T3_2.l T4_4.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix201
  | decide +kernel

theorem ok_root_2_4_11_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_2.l.v).add T4_4.r.v).add T5_11.r.v) T1_2.r T2_10.l T3_2.l T4_4.r T5_11.r suffix201 = some suffix201 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_2.l.v).add T4_4.r.v).add T5_11.r.v) T1_2.r T2_10.l T3_2.l T4_4.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix201
  | decide +kernel

theorem ok_root_2_4_11_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_2.r.v).add T4_4.l.v).add T5_11.l.v) T1_2.r T2_10.l T3_2.r T4_4.l T5_11.l suffix201 = some suffix202 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_2.r.v).add T4_4.l.v).add T5_11.l.v) T1_2.r T2_10.l T3_2.r T4_4.l T5_11.l ([1315270990602229594] ++ tail) = some tail from by
      intro tail
      rfl) suffix202
  | decide +kernel

theorem ok_root_2_4_11_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_2.r.v).add T4_4.l.v).add T5_11.r.v) T1_2.r T2_10.l T3_2.r T4_4.l T5_11.r suffix202 = some suffix203 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_2.r.v).add T4_4.l.v).add T5_11.r.v) T1_2.r T2_10.l T3_2.r T4_4.l T5_11.r ([2188757782338947570] ++ tail) = some tail from by
      intro tail
      rfl) suffix203
  | decide +kernel

theorem ok_root_2_4_11_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_2.r.v).add T4_4.r.v).add T5_11.l.v) T1_2.r T2_10.l T3_2.r T4_4.r T5_11.l suffix203 = some suffix203 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_2.r.v).add T4_4.r.v).add T5_11.l.v) T1_2.r T2_10.l T3_2.r T4_4.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix203
  | decide +kernel

theorem ok_root_2_4_11_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_2.r.v).add T4_4.r.v).add T5_11.r.v) T1_2.r T2_10.l T3_2.r T4_4.r T5_11.r suffix203 = some suffix203 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_2.r.v).add T4_4.r.v).add T5_11.r.v) T1_2.r T2_10.l T3_2.r T4_4.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix203
  | decide +kernel

theorem ok_root_2_4_11_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_2.l.v).add T4_4.l.v).add T5_11.l.v) T1_2.r T2_10.r T3_2.l T4_4.l T5_11.l suffix203 = some suffix236 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_2.l.v).add T4_4.l.v).add T5_11.l.v) T1_2.r T2_10.r T3_2.l T4_4.l T5_11.l ([0, 6855718039902746, 6653819672017730, 7418933241616658, 745718863621208538, 6081791059859866, 5523788342672178, 303847182786623394, 654750021773572442, 21, 6987401992669978, 7497390348188154, 7462493227195138, 21, 6362914050063130, 7004740784716114, 6758780368353962, 13, 13, 7568793693214394, 13, 6222778000005066, 149863431899699506, 78878960871470106, 708987084114220706, 21, 7040342002584146, 7559190955337874, 7541924737902994, 21, 6442293912185346, 7119412493760338, 6891100185974938] ++ tail) = some tail from by
      intro tail
      rfl) suffix236
  | decide +kernel

theorem ok_root_2_4_11_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_2.l.v).add T4_4.l.v).add T5_11.r.v) T1_2.r T2_10.r T3_2.l T4_4.l T5_11.r suffix236 = some suffix258 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_2.l.v).add T4_4.l.v).add T5_11.r.v) T1_2.r T2_10.r T3_2.l T4_4.l T5_11.r ([0, 402812505819188270, 590780787817053262, 1270956195274747094, 1397764572113558106, 6899775629405214, 394657909112220626, 6073029091146870, 5792180361662134, 159626518307798134, 1141393430139497582, 13, 13, 13, 1289722737231730834, 1866183283191687650, 6961571924683610, 7568862017612562, 6143690253421394, 393277713821199518, 42656649310132842, 907215835966696362] ++ tail) = some tail from by
      intro tail
      rfl) suffix258
  | decide +kernel

theorem ok_root_2_4_11_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_2.l.v).add T4_4.r.v).add T5_11.l.v) T1_2.r T2_10.r T3_2.l T4_4.r T5_11.l suffix258 = some suffix267 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_2.l.v).add T4_4.r.v).add T5_11.l.v) T1_2.r T2_10.r T3_2.l T4_4.r T5_11.l ([0, 296356660442069194, 908525135188826514, 440036201831855922, 854103647531538650, 8478682280007194, 602637156345694162, 98163621535675094, 350150056377890090] ++ tail) = some tail from by
      intro tail
      rfl) suffix267
  | decide +kernel

theorem ok_root_2_4_11_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_2.l.v).add T4_4.r.v).add T5_11.r.v) T1_2.r T2_10.r T3_2.l T4_4.r T5_11.r suffix267 = some suffix273 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_2.l.v).add T4_4.r.v).add T5_11.r.v) T1_2.r T2_10.r T3_2.l T4_4.r T5_11.r ([0, 1479804928572701154, 9, 1263870349639956442, 1876104649055406418, 2165011847628867090] ++ tail) = some tail from by
      intro tail
      rfl) suffix273
  | decide +kernel

theorem ok_root_2_4_11_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_2.r.v).add T4_4.l.v).add T5_11.l.v) T1_2.r T2_10.r T3_2.r T4_4.l T5_11.l suffix273 = some suffix287 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_2.r.v).add T4_4.l.v).add T5_11.l.v) T1_2.r T2_10.r T3_2.r T4_4.l T5_11.l ([0, 17, 1459578996608989226, 21, 5074450084584290, 455785993954392570, 896224939298207786, 1351519690014258354, 21, 5285848701696434, 6213535834903858, 5418090284127986, 17, 1594281941639173658] ++ tail) = some tail from by
      intro tail
      rfl) suffix287
  | decide +kernel

theorem ok_root_2_4_11_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_2.r.v).add T4_4.l.v).add T5_11.r.v) T1_2.r T2_10.r T3_2.r T4_4.l T5_11.r suffix287 = some suffix414 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_2.r.v).add T4_4.l.v).add T5_11.r.v) T1_2.r T2_10.r T3_2.r T4_4.l T5_11.r ([0, 17, 1918541675642239970, 1855491434958658082, 2288100812854262618, 17, 17, 17, 274727829566373102, 869203057210146262, 770431444781628446, 1369269688898051566, 17, 17, 17, 17, 1522225158309288322, 1972585172166167202, 1891722946380511082, 2351125292223838562, 17, 17, 17, 2774225184652871810, 121605966632459122, 896225110693358702, 0, 1094382721112660386, 1031332926714567594, 2396793443536860738, 2514199547857213394, 17, 17, 2846334683606676922, 2972382945169331906, 4995040601922646, 5232839502175694, 1104233799517993346, 906146406241139734, 17, 17, 1990597763535992834, 2017619592741796178, 13, 13, 2523044930813301198, 13, 17, 17, 3035433770304721518, 3170542097882764190, 5382717611706882, 5567830215166850, 762172661600581058, 1149979208184432666, 1094382203031443586, 1094382481918831002, 1963576896318543154, 2017620439252514450, 0, 1369956153520323750, 1821261258169838646, 2568884694966741242, 17, 2233793468834192370, 3206570494258018298, 3162458113101273386, 5659818638086022, 411731512508076030, 1497028112501599270, 1848889249481657346, 17, 806152293126770590, 2053648732556983074, 2171314385718795518, 13, 13, 13, 13, 2251808031839676434, 13, 3458773031520187538, 3545062883684279906, 357336878239476838, 13, 1461272939677673914, 1777061363178834626, 1013318134908160778, 950497013414292710, 2089678625240651818, 2261466716148574722, 17, 17, 2062656276695971842, 0, 17, 17, 17, 17, 17, 17, 5, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 2729188840856029218, 17, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix414
  | decide +kernel

theorem ok_root_2_4_11_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_2.r.v).add T4_4.r.v).add T5_11.l.v) T1_2.r T2_10.r T3_2.r T4_4.r T5_11.l suffix414 = some suffix417 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_2.r.v).add T4_4.r.v).add T5_11.l.v) T1_2.r T2_10.r T3_2.r T4_4.r T5_11.l ([0, 5, 1335039290471609062] ++ tail) = some tail from by
      intro tail
      rfl) suffix417
  | decide +kernel

theorem ok_root_2_4_11_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_2.r.v).add T4_4.r.v).add T5_11.r.v) T1_2.r T2_10.r T3_2.r T4_4.r T5_11.r suffix417 = some suffix491 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_2.r.v).add T4_4.r.v).add T5_11.r.v) T1_2.r T2_10.r T3_2.r T4_4.r T5_11.r ([0, 1847903743543081370, 2307385254667909818, 3017418786324757074, 2550172037855138814, 2757508715030583114, 3296642989852759690, 0, 3460473833511711598, 3253642519358256578, 3770293868470203498, 2577776836754798066, 2623147255950415794, 3546762896165622686, 3326236185444160978, 2946090676145616258, 3090206052608636570, 3924123774126912586, 3564426769928179718, 3519601965366461054, 3842466216303931398, 4274645087788322822, 2740268467473993734, 2740593776609141786, 3682258652098777094, 3538240306659820222, 3216201856862646590, 3490763558961017342, 3897260979401691142, 4338622830233792518, 0, 3878688319671653810, 9, 2632523908291299554, 3324534218863671282, 3145203958162807074, 3861416606906824154, 9, 13, 4401071615492223422, 3888377907624273098, 2713853404712847018, 2723097918090151946, 3335657445315216666, 3842238422584120174, 3415456060774459034, 4275898087890022982, 3825933923568510210, 2776929685265355462, 2884743328718349938, 2774224974460433618, 0, 3994778735625631018, 4301182019523573242, 17, 3440756516343248658, 3697593773144930362, 4094525897724392746, 4391983460525274642, 5, 17, 17, 4309952163431051822, 4607365943406441214, 17, 3616397563570795618, 3976685876577588522, 4607778569962017126, 4608209766864933654, 17, 17, 4273922525278057094, 4553145839102259982, 4175468893487231886] ++ tail) = some tail from by
      intro tail
      rfl) suffix491
  | decide +kernel

theorem ok_root_2_4_11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_2.v).add T2_10.v).add T3_2.v).add T4_4.v).add T5_11.v) T1_2 T2_10 T3_2 T4_4 T5_11 suffix180 = some suffix491 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_2 T2_10 T3_2 T4_4 T5_11 suffix181 = some suffix491
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix199)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix183)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix182)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix182)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix182)
            · exact ok_root_2_4_11_b0
            · exact ok_root_2_4_11_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix182)
            · exact ok_root_2_4_11_b2
            · exact ok_root_2_4_11_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix183)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix182)
            · exact ok_root_2_4_11_b4
            · exact ok_root_2_4_11_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix183)
            · exact ok_root_2_4_11_b6
            · exact ok_root_2_4_11_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix196)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix195)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix194)
            · exact ok_root_2_4_11_b8
            · exact ok_root_2_4_11_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix196)
            · exact ok_root_2_4_11_b10
            · exact ok_root_2_4_11_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix198)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix197)
            · exact ok_root_2_4_11_b12
            · exact ok_root_2_4_11_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix198)
            · exact ok_root_2_4_11_b14
            · exact ok_root_2_4_11_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix203)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix201)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix201)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix200)
            · exact ok_root_2_4_11_b16
            · exact ok_root_2_4_11_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix201)
            · exact ok_root_2_4_11_b18
            · exact ok_root_2_4_11_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix203)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix202)
            · exact ok_root_2_4_11_b20
            · exact ok_root_2_4_11_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix203)
            · exact ok_root_2_4_11_b22
            · exact ok_root_2_4_11_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix273)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix258)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix236)
            · exact ok_root_2_4_11_b24
            · exact ok_root_2_4_11_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix267)
            · exact ok_root_2_4_11_b26
            · exact ok_root_2_4_11_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix414)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix287)
            · exact ok_root_2_4_11_b28
            · exact ok_root_2_4_11_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix417)
            · exact ok_root_2_4_11_b30
            · exact ok_root_2_4_11_b31

theorem ok_root_2_4 : run_root_2 T4_4 suffix97 = some suffix491 := by
  have h12 : allH [] run_root_2_4 suffix491 = some suffix491 := rfl
  have h11 := prepend (f := run_root_2_4) ok_root_2_4_11 h12
  have h10 := prepend (f := run_root_2_4) ok_root_2_4_10 h11
  have h9 := prepend (f := run_root_2_4) ok_root_2_4_9 h10
  have h8 := prepend (f := run_root_2_4) ok_root_2_4_8 h9
  have h7 := prepend (f := run_root_2_4) ok_root_2_4_7 h8
  have h6 := prepend (f := run_root_2_4) ok_root_2_4_6 h7
  have h5 := prepend (f := run_root_2_4) ok_root_2_4_5 h6
  have h4 := prepend (f := run_root_2_4) ok_root_2_4_4 h5
  have h3 := prepend (f := run_root_2_4) ok_root_2_4_3 h4
  have h2 := prepend (f := run_root_2_4) ok_root_2_4_2 h3
  have h1 := prepend (f := run_root_2_4) ok_root_2_4_1 h2
  have h0 := prepend (f := run_root_2_4) ok_root_2_4_0 h1
  exact h0

theorem ok_root_2_5 : run_root_2 T4_5 suffix491 = some suffix493 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_5 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix493
  | decide +kernel

theorem ok_root_2_6 : run_root_2 T4_6 suffix493 = some suffix493 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix493
  | decide +kernel

theorem ok_root_2_7 : run_root_2 T4_7 suffix493 = some suffix493 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix493
  | decide +kernel

theorem ok_root_2_8 : run_root_2 T4_8 suffix493 = some suffix493 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix493
  | decide +kernel

theorem ok_root_2_9 : run_root_2 T4_9 suffix493 = some suffix493 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix493
  | decide +kernel

theorem ok_root_2_10 : run_root_2 T4_10 suffix493 = some suffix494 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_10 ([3861695951148563226] ++ tail) = some tail from by
      intro tail
      rfl) suffix494
  | decide +kernel

theorem ok_root_2_11 : run_root_2 T4_11 suffix494 = some suffix494 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix494
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix44 = some suffix494 := by
  have h12 : allH [] run_root_2 suffix494 = some suffix494 := rfl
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

theorem ok_root_3 : run_root T3_3 suffix494 = some suffix674 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([0, 17, 0, 17, 3994699261675056150, 3422742556162058994, 4147821640264617094, 17, 4454065182908197834, 3913633953858767578, 4607275376591916086, 3359692204462721706, 4309950986566560870, 4607477558008171466, 17, 3652426111127948234, 3170541226212887234, 3796541333420870642, 17, 3958670001420495642, 17, 4129806752909052746, 17, 0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 0, 17, 3544340244081806282, 17, 17, 4373001828059319454, 17, 3877605268433382170, 17, 4138813969461013274, 0, 4607478038582889638, 4607671604160474182, 4607873734171200526, 0, 17, 17, 17, 0, 3296641981201443618, 3431749789835184858, 4607214675122498878, 4607802738613865494, 3116498219537173170, 3751505568790211630, 17, 4156828376426195866, 0, 17, 17, 17, 3395721249713638178, 17, 17, 17, 17, 17, 3287634515340323826, 17, 17, 17, 17, 17, 3404728758570609122, 17, 17, 17, 17, 17, 17, 17, 3278627771729185410, 17, 17, 17, 17, 0, 3769519863738461470, 3715476119238675410, 3994699226984393690, 4147821630647455478, 17, 3949662758595570862, 4607987893114957446, 3751505886651165602, 4075765179439467370, 3643418980794075802, 4607232962946141278, 3850584589112715842, 21, 3544340166730386558, 3985692878081936486, 4608016149367958990, 17, 4517116706880712062, 3769519555612109530, 4607549218576403622, 0, 17, 3859591383840078878, 17, 21, 3350685280002369698, 3751505671970490874, 4066757499916826354, 21, 17, 17, 0, 4562151873451375902, 21, 4598331874189126678, 4174843401405565562, 4608032925989227434, 21, 17, 0, 17, 4607460068155059470, 13, 17, 13, 13, 13, 13, 13, 17, 4517116337715555170, 17, 21, 17, 4607222806401968818, 17, 21, 17, 4345979320299400222, 17, 4607293505464101826, 17, 4418036257576815474, 17, 4607284095660854018, 0, 17, 0, 3931648721509099946, 4607706882871233250, 17, 4607609568047770170, 0, 13, 4607865075190058102, 4607936375501106390, 4608084763102612450, 4608379174411758646, 0, 17, 0, 17, 17, 17, 17, 17, 17, 0, 17, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix674
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix674 = some suffix705 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([0, 0, 0, 13, 13, 4138813364257057210, 4607266091393120914, 4607459699978873506, 4607450938262334114, 0, 13, 4482018419568863994, 13, 3484018102920768482, 0, 4607582742335982314, 4607626834428234434, 4553759354710764282, 0, 13, 4401186722799774482, 4356282667963263714, 13, 4095452121600789194, 3978798335629789994, 13, 13, 13, 13, 3431738994891537014, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix705
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix705 = some suffix715 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([13, 3120268940478767110, 13, 13, 0, 3529574996864040966, 3380551786718797830, 0, 1, 2779628672145760262] ++ tail) = some tail from by
      intro tail
      rfl) suffix715
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix715 = some suffix739 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([0, 0, 2911780412319592598, 0, 0, 2903494003678113798, 3065499998191461618, 0, 0, 4150535646721888262, 4258683687697215494, 4186573514141217150, 0, 0, 0, 1, 4114225949907980294, 4240300342655553542, 3969653563234267142, 1, 0, 4195150117532250118, 4032343468653236230, 3778994301182124038] ++ tail) = some tail from by
      intro tail
      rfl) suffix739
  | decide +kernel

noncomputable def run_root_7 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_2.v).add T2_10.v).add T3_7.v).add v.v) T1_2 T2_10 T3_7 v L5

noncomputable def run_root_7_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_2.v).add T2_10.v).add T3_7.v).add T4_0.v).add v.v) T1_2 T2_10 T3_7 T4_0 v

theorem ok_root_7_0_0_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_7.l.v).add T4_0.l.v).add T5_0.l.v) T1_2.l T2_10.l T3_7.l T4_0.l T5_0.l suffix740 = some suffix743 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_7.l.v).add T4_0.l.v).add T5_0.l.v) T1_2.l T2_10.l T3_7.l T4_0.l T5_0.l ([0, 4051269344938293066, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix743
  | decide +kernel

theorem ok_root_7_0_0_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_7.l.v).add T4_0.l.v).add T5_0.r.v) T1_2.l T2_10.l T3_7.l T4_0.l T5_0.r suffix743 = some suffix743 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_7.l.v).add T4_0.l.v).add T5_0.r.v) T1_2.l T2_10.l T3_7.l T4_0.l T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix743
  | decide +kernel

theorem ok_root_7_0_0_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_7.l.v).add T4_0.r.v).add T5_0.l.v) T1_2.l T2_10.l T3_7.l T4_0.r T5_0.l suffix743 = some suffix754 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_7.l.v).add T4_0.r.v).add T5_0.l.v) T1_2.l T2_10.l T3_7.l T4_0.r T5_0.l ([0, 13, 13, 3462098239378343674, 2931319997224757050, 13, 13, 4007068979492283286, 3390863081835574370, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix754
  | decide +kernel

theorem ok_root_7_0_0_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_7.l.v).add T4_0.r.v).add T5_0.r.v) T1_2.l T2_10.l T3_7.l T4_0.r T5_0.r suffix754 = some suffix754 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_7.l.v).add T4_0.r.v).add T5_0.r.v) T1_2.l T2_10.l T3_7.l T4_0.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix754
  | decide +kernel

theorem ok_root_7_0_0_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_7.r.v).add T4_0.l.v).add T5_0.l.v) T1_2.l T2_10.l T3_7.r T4_0.l T5_0.l suffix754 = some suffix845 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_7.r.v).add T4_0.l.v).add T5_0.l.v) T1_2.l T2_10.l T3_7.r T4_0.l T5_0.l ([0, 3519133603478305314, 3700006929854290586, 2983926793736088570, 3635750749008297358, 3100728348984237190, 13, 3073004235067424206, 2740528751156506622, 3119516803054153278, 4329156936491219194, 0, 21, 4429907248527648514, 4609680841393530026, 3996277669468305418, 4609795309591124018, 4448575672165984546, 4609566887379551474, 3536858349392792306, 0, 3244634710217828682, 3389453259317299690, 3583670495031142970, 9, 3226338604803684890, 4577923168850586866, 3646764273279101850, 2749098116797901634, 2641679936752241886, 2975517531237821606, 21, 4357858854309087218, 3154518960543361514, 3290409543944547042, 3511665943838911210, 3897022950942415018, 619, 4610837431889832418, 3118155748781066938, 3317026091933797074, 4564149247386418554, 3547703038734748750, 3979942470025514278, 4220519368733162638, 0, 13, 3851783815986936074, 4059915904554801602, 13, 13, 13, 4382887386451801682, 4582104763938530810, 13, 13, 13, 3770213083750317878, 0, 3189904826728872794, 3434004564237532050, 3298887409956007470, 3646754618318630286, 1, 1, 2380250869492363054, 2867439399403155086, 3009325014399843502, 13, 2830046238034075646, 13, 1, 1, 1, 1, 3923423969033583050, 4230956456342870642, 619, 4015865070715226794, 3045614120519220230, 3325804189043313658, 619, 3583739785738292942, 3481807040014187170, 3491749868721884238, 13, 1, 3325460535825481166, 3162552281864667134, 3146468032233148270, 3371568849154461134] ++ tail) = some tail from by
      intro tail
      rfl) suffix845
  | decide +kernel

theorem ok_root_7_0_0_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_7.r.v).add T4_0.l.v).add T5_0.r.v) T1_2.l T2_10.l T3_7.r T4_0.l T5_0.r suffix845 = some suffix846 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_7.r.v).add T4_0.l.v).add T5_0.r.v) T1_2.l T2_10.l T3_7.r T4_0.l T5_0.r ([3434557671286468070] ++ tail) = some tail from by
      intro tail
      rfl) suffix846
  | decide +kernel

theorem ok_root_7_0_0_b6_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_0.l.l.v) T1_2.l.l T2_10.l.l T3_7.r.l T4_0.r.l T5_0.l.l suffix847 = some suffix875 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_0.l.l.v) T1_2.l.l T2_10.l.l T3_7.r.l T4_0.r.l T5_0.l.l ([0, 3863591883286776322, 3310141565788260866, 2975943909821205458, 2733681371280981150, 3381389686682643258, 13, 2904500708635118354, 13, 2787064575426645630, 13, 2373392886269754910, 13, 4611382567006692994, 3728976254637619010, 3710961795797325850, 3872854487066028706, 3918127643103701698, 3139005235465787970, 3310141840808303170, 3791094108364081202, 13, 3282732709252495506, 13, 3485377098256313446, 3539543439321770914, 2832759928773786546, 3102975811700415306] ++ tail) = some tail from by
      intro tail
      rfl) suffix875
  | decide +kernel

theorem ok_root_7_0_0_b6_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_0.l.r.v) T1_2.l.l T2_10.l.l T3_7.r.l T4_0.r.l T5_0.l.r suffix875 = some suffix876 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_0.l.r.v) T1_2.l.l T2_10.l.l T3_7.r.l T4_0.r.l T5_0.l.r ([3381512832449948466] ++ tail) = some tail from by
      intro tail
      rfl) suffix876
  | decide +kernel

theorem ok_root_7_0_0_b6_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_0.l.l.v) T1_2.l.l T2_10.l.l T3_7.r.l T4_0.r.r T5_0.l.l suffix876 = some suffix877 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_0.l.l.v) T1_2.l.l T2_10.l.l T3_7.r.l T4_0.r.r T5_0.l.l ([2463464802941606650] ++ tail) = some tail from by
      intro tail
      rfl) suffix877
  | decide +kernel

theorem ok_root_7_0_0_b6_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_0.l.r.v) T1_2.l.l T2_10.l.l T3_7.r.l T4_0.r.r T5_0.l.r suffix877 = some suffix878 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_0.l.r.v) T1_2.l.l T2_10.l.l T3_7.r.l T4_0.r.r T5_0.l.r ([2931627859909352234] ++ tail) = some tail from by
      intro tail
      rfl) suffix878
  | decide +kernel

theorem ok_root_7_0_0_b6_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_0.l.l.v) T1_2.l.l T2_10.l.l T3_7.r.r T4_0.r.l T5_0.l.l suffix878 = some suffix899 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_0.l.l.v) T1_2.l.l T2_10.l.l T3_7.r.r T4_0.r.l T5_0.l.l ([0, 9, 2184242744536088294, 2156227299477769990, 1796853621515288574, 9, 1463200886566002686, 2886056910104595622, 9, 2571552184424799454, 2904818294823812150, 9, 2049135091074154254, 2625155260533313470, 3139004890229182150, 2211263772381879878, 2670630710901366062, 1976224369748635646, 2517095588467830622, 1679734051226968062, 2247292800792321750] ++ tail) = some tail from by
      intro tail
      rfl) suffix899
  | decide +kernel

theorem ok_root_7_0_0_b6_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_0.l.r.v) T1_2.l.l T2_10.l.l T3_7.r.r T4_0.r.l T5_0.l.r suffix899 = some suffix900 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_0.l.r.v) T1_2.l.l T2_10.l.l T3_7.r.r T4_0.r.l T5_0.l.r ([3391206177429774142] ++ tail) = some tail from by
      intro tail
      rfl) suffix900
  | decide +kernel

theorem ok_root_7_0_0_b6_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_0.l.l.v) T1_2.l.l T2_10.l.l T3_7.r.r T4_0.r.r T5_0.l.l suffix900 = some suffix901 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_0.l.l.v) T1_2.l.l T2_10.l.l T3_7.r.r T4_0.r.r T5_0.l.l ([1958658016114908382] ++ tail) = some tail from by
      intro tail
      rfl) suffix901
  | decide +kernel

theorem ok_root_7_0_0_b6_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_0.l.r.v) T1_2.l.l T2_10.l.l T3_7.r.r T4_0.r.r T5_0.l.r suffix901 = some suffix901 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_0.l.r.v) T1_2.l.l T2_10.l.l T3_7.r.r T4_0.r.r T5_0.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix901
  | decide +kernel

theorem ok_root_7_0_0_b6_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_0.l.l.v) T1_2.l.l T2_10.l.r T3_7.r.l T4_0.r.l T5_0.l.l suffix901 = some suffix918 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_0.l.l.v) T1_2.l.l T2_10.l.r T3_7.r.l T4_0.r.l T5_0.l.l ([0, 13, 13, 2363514598144962518, 13, 2012831962914168542, 13, 13, 13, 13, 13, 2858752228365937870, 13, 2445063178561313918, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix918
  | decide +kernel

theorem ok_root_7_0_0_b6_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_0.l.r.v) T1_2.l.l T2_10.l.r T3_7.r.l T4_0.r.l T5_0.l.r suffix918 = some suffix919 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_0.l.r.v) T1_2.l.l T2_10.l.r T3_7.r.l T4_0.r.l T5_0.l.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix919
  | decide +kernel

theorem ok_root_7_0_0_b6_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_0.l.l.v) T1_2.l.l T2_10.l.r T3_7.r.l T4_0.r.r T5_0.l.l suffix919 = some suffix920 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_0.l.l.v) T1_2.l.l T2_10.l.r T3_7.r.l T4_0.r.r T5_0.l.l ([2102472948065139814] ++ tail) = some tail from by
      intro tail
      rfl) suffix920
  | decide +kernel

theorem ok_root_7_0_0_b6_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_0.l.r.v) T1_2.l.l T2_10.l.r T3_7.r.l T4_0.r.r T5_0.l.r suffix920 = some suffix921 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_0.l.r.v) T1_2.l.l T2_10.l.r T3_7.r.l T4_0.r.r T5_0.l.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix921
  | decide +kernel


end MUB6Joint.Seed0Native.Slab02_10
