import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell05_08
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay05_08
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_5.v).add T2_8.v).add v.v) T1_5 T2_8 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix14 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([2738195705439033186, 2774224966340129694, 2882310816717030882, 2972382466291950770, 9, 5759872347420322, 581559690031265498, 0, 632068520108095102, 9, 9, 2080669293673240266, 2603087622220847138, 2576066705918736242] ++ tail) = some tail from by
      intro tail
      rfl) suffix14
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix14 = some suffix39 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([17, 2819260859819807446, 2793101399631826950, 2846282097057793450, 3206570359506502310, 2900325121118692754, 3224584268414649634, 3152526898482496014, 4030728679933059206, 9, 9, 0, 0, 0, 1504833003963020182, 1226300612191187422, 0, 9, 3251605119554880938, 2666137536785626746, 17, 2540037562513068966, 2352421603280680418, 9, 3071462001464395322] ++ tail) = some tail from by
      intro tail
      rfl) suffix39
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix39 = some suffix51 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([3170541536973275934, 3742886009950576646, 17, 3440757025332634810, 3734581450935972798, 2648123533165786514, 3474001902093950982, 3949664049957888262, 17, 3742657505174290438, 3296642489966002998, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix51
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix51 = some suffix56 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([0, 0, 3082426743586185222, 3306661552918339590, 3198601627672002566] ++ tail) = some tail from by
      intro tail
      rfl) suffix56
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix56 = some suffix62 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([0, 0, 0, 3395802078342742086, 3387559700783972358, 3000931684186292230] ++ tail) = some tail from by
      intro tail
      rfl) suffix62
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix62 = some suffix73 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([3010299316467826694, 2812404944570064902, 3280619503707029510, 3816003076778229766, 4093779510869435794, 3816301912046206982, 4391017034585130450, 0, 2846283465826420642, 3378561734354526742, 2937530028489368406] ++ tail) = some tail from by
      intro tail
      rfl) suffix73
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix73 = some suffix93 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([0, 2775672820551700486, 2614053664740671494, 0, 2605362155161632774, 2884039635768778758, 3189835501391421446, 9, 4608792600536961290, 0, 4608927120858112678, 3978229469564602706, 3163365329916335038, 0, 0, 4609164375035953806, 3807497209514158386, 2936950047762838422, 2605116265981716042, 2577910276681230098] ++ tail) = some tail from by
      intro tail
      rfl) suffix93
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix93 = some suffix146 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([0, 0, 2361535468852564502, 1793738868440462206, 0, 2631619059785523206, 2378991162325024774, 2577795431935705094, 2496643080978587654, 1892853245788667990, 2388776223408267270, 0, 1, 1732015808570040326, 1966343537518567430, 1, 2460403151999442950, 1, 2523963625369722886, 1, 2145406427771920390, 2325893176733224966, 2443039166425456646, 2479278923480367110, 0, 0, 0, 1, 4158232342887325702, 4607655702030361222, 4050401004536975366, 3244617447979581446, 21, 4167986599734286042, 9, 3834718557607962042, 21, 3700122042016733674, 3672703095897616846, 3871232850807218182, 3628346951003055474, 0, 0, 21, 4607188992457473598, 0, 0, 3790467698545665338, 3564707080548247802, 0, 4607884139346545130, 4246901562155895998, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix146
  | decide +kernel

noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_5.v).add T2_8.v).add T3_8.v).add v.v) T1_5 T2_8 T3_8 v L5

theorem ok_root_8_0 : run_root_8 T4_0 suffix146 = some suffix148 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_0 ([4899405043709234, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix148
  | decide +kernel

theorem ok_root_8_1 : run_root_8 T4_1 suffix148 = some suffix168 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_1 ([0, 0, 2460684146367406086, 1352342125600403662, 0, 2352685955660853254, 0, 2010966358550282246, 1, 0, 2443390541902839814, 1, 2263184881228832774, 2371605257817366534, 1, 1235661359768727558, 0, 0, 2497512644444872710, 2515534568140500998] ++ tail) = some tail from by
      intro tail
      rfl) suffix168
  | decide +kernel

theorem ok_root_8_2 : run_root_8 T4_2 suffix168 = some suffix174 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_2 ([0, 0, 2443188472650211334, 1, 2344311135796789254, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix174
  | decide +kernel

theorem ok_root_8_3 : run_root_8 T4_3 suffix174 = some suffix177 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_3 ([3708479224086937606, 4545295628533055494, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix177
  | decide +kernel

theorem ok_root_8_4 : run_root_8 T4_4 suffix177 = some suffix179 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_4 ([4609488050916873054, 4609338959565591794] ++ tail) = some tail from by
      intro tail
      rfl) suffix179
  | decide +kernel

theorem ok_root_8_5 : run_root_8 T4_5 suffix179 = some suffix181 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_5 ([4349272182619339026, 3889677223975721394] ++ tail) = some tail from by
      intro tail
      rfl) suffix181
  | decide +kernel

theorem ok_root_8_6 : run_root_8 T4_6 suffix181 = some suffix198 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_6 ([4115469772210139262, 0, 21, 4609645812277600926, 0, 0, 21, 4608252521252068154, 4609539959041254746, 4609416814462794186, 21, 5, 4609118578943715554, 4311828386705054830, 4438825205126096810, 4069565478387850082, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix198
  | decide +kernel

noncomputable def run_root_8_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_8.v).add T3_8.v).add T4_7.v).add v.v) T1_5 T2_8 T3_8 T4_7 v

theorem ok_root_8_7_0 : run_root_8_7 T5_0 suffix198 = some suffix199 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_0 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix199
  | decide +kernel

theorem ok_root_8_7_1 : run_root_8_7 T5_1 suffix199 = some suffix200 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_1 ([3809742596943057726] ++ tail) = some tail from by
      intro tail
      rfl) suffix200
  | decide +kernel

theorem ok_root_8_7_2 : run_root_8_7 T5_2 suffix200 = some suffix201 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_2 ([3691964436088365910] ++ tail) = some tail from by
      intro tail
      rfl) suffix201
  | decide +kernel

theorem ok_root_8_7_3 : run_root_8_7 T5_3 suffix201 = some suffix207 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_3 ([0, 4609233669887915122, 4609866272127299854, 4448133294436560974, 4609638230754652270, 4610226859667518198] ++ tail) = some tail from by
      intro tail
      rfl) suffix207
  | decide +kernel

theorem ok_root_8_7_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_8.l.v).add T4_7.l.v).add T5_4.l.v) T1_5.l T2_8.l T3_8.l T4_7.l T5_4.l suffix208 = some suffix228 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_8.l.v).add T4_7.l.v).add T5_4.l.v) T1_5.l T2_8.l T3_8.l T4_7.l T5_4.l ([0, 21, 9, 21, 21, 9, 0, 895, 895, 895, 895, 895, 895, 895, 895, 895, 21, 21, 21, 4371268850307996134] ++ tail) = some tail from by
      intro tail
      rfl) suffix228
  | decide +kernel

theorem ok_root_8_7_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_8.l.v).add T4_7.l.v).add T5_4.r.v) T1_5.l T2_8.l T3_8.l T4_7.l T5_4.r suffix228 = some suffix276 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_8.l.v).add T4_7.l.v).add T5_4.r.v) T1_5.l T2_8.l T3_8.l T4_7.l T5_4.r ([0, 21, 3967678926764624434, 3449765026088246454, 4609128091955817026, 3887044224746527830, 0, 895, 895, 895, 895, 895, 895, 571, 571, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 571, 895, 895, 895, 895, 3706469917621861646, 21, 21, 3886613928520424130, 3787535203071159558, 4609585252120656998, 3243715452823674206, 0, 895, 895, 895, 895, 895, 895, 2900932523104149486, 4562153837411207546, 3751506094242028862] ++ tail) = some tail from by
      intro tail
      rfl) suffix276
  | decide +kernel

theorem ok_root_8_7_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_8.l.v).add T4_7.r.v).add T5_4.l.v) T1_5.l T2_8.l T3_8.l T4_7.r T5_4.l suffix276 = some suffix278 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_8.l.v).add T4_7.r.v).add T5_4.l.v) T1_5.l T2_8.l T3_8.l T4_7.r T5_4.l ([0, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix278
  | decide +kernel

theorem ok_root_8_7_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_8.l.v).add T4_7.r.v).add T5_4.r.v) T1_5.l T2_8.l T3_8.l T4_7.r T5_4.r suffix278 = some suffix321 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_8.l.v).add T4_7.r.v).add T5_4.r.v) T1_5.l T2_8.l T3_8.l T4_7.r T5_4.r ([0, 9, 3098484726753070390, 0, 571, 571, 571, 571, 571, 571, 571, 895, 571, 571, 571, 571, 571, 571, 571, 571, 571, 895, 571, 571, 3170542260954688894, 2739432468991814002, 2540250088066706942, 4165837572043655122, 3553347971994331898, 3215578505846475658, 0, 571, 571, 571, 895, 571, 895, 3586548148938280958, 9, 1334389082706235390, 9, 3152528025628515886, 2387294826603876038] ++ tail) = some tail from by
      intro tail
      rfl) suffix321
  | decide +kernel

theorem ok_root_8_7_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_8.r.v).add T4_7.l.v).add T5_4.l.v) T1_5.l T2_8.l T3_8.r T4_7.l T5_4.l suffix321 = some suffix443 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_8.r.v).add T4_7.l.v).add T5_4.l.v) T1_5.l T2_8.l T3_8.r T4_7.l T5_4.l ([0, 21, 0, 895, 895, 895, 895, 895, 895, 895, 4393271685906018310, 0, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 4303638541221486598, 4519784445966344422, 4042421490240671750, 0, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 21, 21, 21, 21, 4168179622987517958, 0, 895, 895, 895, 895, 895, 895, 21, 4610684252647794826, 4555735291548807174, 0, 895, 895, 895, 895, 895, 895, 895, 895, 895, 4024661165671228254, 4096816219967352838, 0, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 21, 4610315911404029786, 21, 4267513712223670278, 0, 895, 895] ++ tail) = some tail from by
      intro tail
      rfl) suffix443
  | decide +kernel

theorem ok_root_8_7_4_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.l T3_8.r.l T4_7.l.l T5_4.r.l suffix444 = some suffix445 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.l T3_8.r.l T4_7.l.l T5_4.r.l ([4609694903571241190] ++ tail) = some tail from by
      intro tail
      rfl) suffix445
  | decide +kernel

theorem ok_root_8_7_4_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.l T3_8.r.l T4_7.l.l T5_4.r.r suffix445 = some suffix446 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.l T3_8.r.l T4_7.l.l T5_4.r.r ([3851810615605598986] ++ tail) = some tail from by
      intro tail
      rfl) suffix446
  | decide +kernel

theorem ok_root_8_7_4_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.l T3_8.r.l T4_7.l.r T5_4.r.l suffix446 = some suffix479 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.l T3_8.r.l T4_7.l.r T5_4.r.l ([0, 895, 895, 571, 571, 895, 895, 571, 571, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 571, 571, 895, 895, 571, 571, 895, 895, 895, 895, 895, 895, 895, 895] ++ tail) = some tail from by
      intro tail
      rfl) suffix479
  | decide +kernel

theorem ok_root_8_7_4_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.l T3_8.r.l T4_7.l.r T5_4.r.r suffix479 = some suffix512 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.l T3_8.r.l T4_7.l.r T5_4.r.r ([0, 895, 3270464535319813150, 571, 367, 895, 3270881826037570418, 571, 367, 895, 21, 895, 3706469892518624234, 895, 5, 895, 3697901991427578674, 895, 2793430403170442510, 571, 571, 895, 2766821732412038270, 571, 571, 895, 5, 895, 895, 895, 5, 571, 895] ++ tail) = some tail from by
      intro tail
      rfl) suffix512
  | decide +kernel

theorem ok_root_8_7_4_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.l T3_8.r.r T4_7.l.l T5_4.r.l suffix512 = some suffix513 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.l T3_8.r.r T4_7.l.l T5_4.r.l ([4303400558168392842] ++ tail) = some tail from by
      intro tail
      rfl) suffix513
  | decide +kernel

theorem ok_root_8_7_4_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.l T3_8.r.r T4_7.l.l T5_4.r.r suffix513 = some suffix514 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.l T3_8.r.r T4_7.l.l T5_4.r.r ([4005811423111338338] ++ tail) = some tail from by
      intro tail
      rfl) suffix514
  | decide +kernel

theorem ok_root_8_7_4_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.l T3_8.r.r T4_7.l.r T5_4.r.l suffix514 = some suffix547 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.l T3_8.r.r T4_7.l.r T5_4.r.l ([0, 895, 895, 895, 571, 895, 1127, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 571, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895] ++ tail) = some tail from by
      intro tail
      rfl) suffix547
  | decide +kernel

theorem ok_root_8_7_4_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.l T3_8.r.r T4_7.l.r T5_4.r.r suffix547 = some suffix580 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.l T3_8.r.r T4_7.l.r T5_4.r.r ([0, 3888498274071967666, 3343396173019880090, 571, 367, 3727001447838914138, 3361937705943677274, 1127, 1127, 895, 5, 895, 3734413955439794754, 4050706905235650146, 5, 895, 3798022172346243346, 895, 5, 571, 571, 3182391296829020250, 5, 895, 2722664156397312874, 895, 5, 895, 895, 895, 5, 895, 3109376126720416482] ++ tail) = some tail from by
      intro tail
      rfl) suffix580
  | decide +kernel

theorem ok_root_8_7_4_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.r T3_8.r.l T4_7.l.l T5_4.r.l suffix580 = some suffix581 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.r T3_8.r.l T4_7.l.l T5_4.r.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix581
  | decide +kernel

theorem ok_root_8_7_4_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.r T3_8.r.l T4_7.l.l T5_4.r.r suffix581 = some suffix582 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.r T3_8.r.l T4_7.l.l T5_4.r.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix582
  | decide +kernel

theorem ok_root_8_7_4_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.r T3_8.r.l T4_7.l.r T5_4.r.l suffix582 = some suffix599 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.r T3_8.r.l T4_7.l.r T5_4.r.l ([0, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895] ++ tail) = some tail from by
      intro tail
      rfl) suffix599
  | decide +kernel

theorem ok_root_8_7_4_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.r T3_8.r.l T4_7.l.r T5_4.r.r suffix599 = some suffix600 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.r T3_8.r.l T4_7.l.r T5_4.r.r ([4373002293805726290] ++ tail) = some tail from by
      intro tail
      rfl) suffix600
  | decide +kernel

theorem ok_root_8_7_4_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.r T3_8.r.r T4_7.l.l T5_4.r.l suffix600 = some suffix601 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.r T3_8.r.r T4_7.l.l T5_4.r.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix601
  | decide +kernel

theorem ok_root_8_7_4_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.r T3_8.r.r T4_7.l.l T5_4.r.r suffix601 = some suffix602 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.r T3_8.r.r T4_7.l.l T5_4.r.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix602
  | decide +kernel

theorem ok_root_8_7_4_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.r T3_8.r.r T4_7.l.r T5_4.r.l suffix602 = some suffix627 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.r T3_8.r.r T4_7.l.r T5_4.r.l ([0, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895] ++ tail) = some tail from by
      intro tail
      rfl) suffix627
  | decide +kernel

theorem ok_root_8_7_4_b5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.r T3_8.r.r T4_7.l.r T5_4.r.r suffix627 = some suffix628 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.r T3_8.r.r T4_7.l.r T5_4.r.r ([4535984088489662570] ++ tail) = some tail from by
      intro tail
      rfl) suffix628
  | decide +kernel

theorem ok_root_8_7_4_b5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.l T3_8.r.l T4_7.l.l T5_4.r.l suffix628 = some suffix629 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.l T3_8.r.l T4_7.l.l T5_4.r.l ([4609056183633140066] ++ tail) = some tail from by
      intro tail
      rfl) suffix629
  | decide +kernel

theorem ok_root_8_7_4_b5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.l T3_8.r.l T4_7.l.l T5_4.r.r suffix629 = some suffix630 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.l T3_8.r.l T4_7.l.l T5_4.r.r ([3118330797904370806] ++ tail) = some tail from by
      intro tail
      rfl) suffix630
  | decide +kernel

theorem ok_root_8_7_4_b5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.l T3_8.r.l T4_7.l.r T5_4.r.l suffix630 = some suffix659 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.l T3_8.r.l T4_7.l.r T5_4.r.l ([0, 895, 895, 895, 571, 895, 895, 895, 571, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895] ++ tail) = some tail from by
      intro tail
      rfl) suffix659
  | decide +kernel

theorem ok_root_8_7_4_b5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.l T3_8.r.l T4_7.l.r T5_4.r.r suffix659 = some suffix683 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.l T3_8.r.l T4_7.l.r T5_4.r.r ([0, 895, 5, 571, 571, 895, 5, 571, 571, 895, 895, 895, 895, 895, 895, 895, 895, 1595974631313907702, 895, 895, 1515340357221490542, 895, 895, 895] ++ tail) = some tail from by
      intro tail
      rfl) suffix683
  | decide +kernel

theorem ok_root_8_7_4_b5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.l T3_8.r.r T4_7.l.l T5_4.r.l suffix683 = some suffix684 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.l T3_8.r.r T4_7.l.l T5_4.r.l ([3646262040522336058] ++ tail) = some tail from by
      intro tail
      rfl) suffix684
  | decide +kernel

theorem ok_root_8_7_4_b5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.l T3_8.r.r T4_7.l.l T5_4.r.r suffix684 = some suffix685 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.l T3_8.r.r T4_7.l.l T5_4.r.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix685
  | decide +kernel

theorem ok_root_8_7_4_b5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.l T3_8.r.r T4_7.l.r T5_4.r.l suffix685 = some suffix712 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.l T3_8.r.r T4_7.l.r T5_4.r.l ([0, 895, 895, 895, 571, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895] ++ tail) = some tail from by
      intro tail
      rfl) suffix712
  | decide +kernel

theorem ok_root_8_7_4_b5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.l T3_8.r.r T4_7.l.r T5_4.r.r suffix712 = some suffix735 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.l T3_8.r.r T4_7.l.r T5_4.r.r ([0, 895, 5, 571, 571, 2561228782581455466, 895, 2020419471167986966, 895, 5, 895, 895, 895, 895, 895, 895, 1461745212979158766, 895, 1426199552888675942, 895, 895, 895, 895] ++ tail) = some tail from by
      intro tail
      rfl) suffix735
  | decide +kernel

theorem ok_root_8_7_4_b5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.r T3_8.r.l T4_7.l.l T5_4.r.l suffix735 = some suffix736 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.r T3_8.r.l T4_7.l.l T5_4.r.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix736
  | decide +kernel

theorem ok_root_8_7_4_b5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.r T3_8.r.l T4_7.l.l T5_4.r.r suffix736 = some suffix736 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.r T3_8.r.l T4_7.l.l T5_4.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix736
  | decide +kernel

theorem ok_root_8_7_4_b5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.r T3_8.r.l T4_7.l.r T5_4.r.l suffix736 = some suffix746 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.r T3_8.r.l T4_7.l.r T5_4.r.l ([0, 895, 895, 895, 895, 895, 895, 895, 895, 895] ++ tail) = some tail from by
      intro tail
      rfl) suffix746
  | decide +kernel

theorem ok_root_8_7_4_b5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.r T3_8.r.l T4_7.l.r T5_4.r.r suffix746 = some suffix751 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.r T3_8.r.l T4_7.l.r T5_4.r.r ([0, 895, 895, 895, 895] ++ tail) = some tail from by
      intro tail
      rfl) suffix751
  | decide +kernel

theorem ok_root_8_7_4_b5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.r T3_8.r.r T4_7.l.l T5_4.r.l suffix751 = some suffix752 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.r T3_8.r.r T4_7.l.l T5_4.r.l ([4609443203321067026] ++ tail) = some tail from by
      intro tail
      rfl) suffix752
  | decide +kernel

theorem ok_root_8_7_4_b5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.r T3_8.r.r T4_7.l.l T5_4.r.r suffix752 = some suffix752 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.r T3_8.r.r T4_7.l.l T5_4.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix752
  | decide +kernel

theorem ok_root_8_7_4_b5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.r T3_8.r.r T4_7.l.r T5_4.r.l suffix752 = some suffix771 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.r T3_8.r.r T4_7.l.r T5_4.r.l ([0, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895] ++ tail) = some tail from by
      intro tail
      rfl) suffix771
  | decide +kernel

theorem ok_root_8_7_4_b5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.r T3_8.r.r T4_7.l.r T5_4.r.r suffix771 = some suffix785 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.r T3_8.r.r T4_7.l.r T5_4.r.r ([0, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895] ++ tail) = some tail from by
      intro tail
      rfl) suffix785
  | decide +kernel

theorem ok_root_8_7_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_8.r.v).add T4_7.l.v).add T5_4.r.v) T1_5.l T2_8.l T3_8.r T4_7.l T5_4.r suffix443 = some suffix785 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_8.l T3_8.r T4_7.l T5_4.r suffix444 = some suffix785
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix628)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix580)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix512)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix446)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix445)
            · exact ok_root_8_7_4_b5_b0
            · exact ok_root_8_7_4_b5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix479)
            · exact ok_root_8_7_4_b5_b2
            · exact ok_root_8_7_4_b5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix514)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix513)
            · exact ok_root_8_7_4_b5_b4
            · exact ok_root_8_7_4_b5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix547)
            · exact ok_root_8_7_4_b5_b6
            · exact ok_root_8_7_4_b5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix600)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix582)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix581)
            · exact ok_root_8_7_4_b5_b8
            · exact ok_root_8_7_4_b5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix599)
            · exact ok_root_8_7_4_b5_b10
            · exact ok_root_8_7_4_b5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix602)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix601)
            · exact ok_root_8_7_4_b5_b12
            · exact ok_root_8_7_4_b5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix627)
            · exact ok_root_8_7_4_b5_b14
            · exact ok_root_8_7_4_b5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix735)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix683)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix630)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix629)
            · exact ok_root_8_7_4_b5_b16
            · exact ok_root_8_7_4_b5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix659)
            · exact ok_root_8_7_4_b5_b18
            · exact ok_root_8_7_4_b5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix685)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix684)
            · exact ok_root_8_7_4_b5_b20
            · exact ok_root_8_7_4_b5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix712)
            · exact ok_root_8_7_4_b5_b22
            · exact ok_root_8_7_4_b5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix751)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix736)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix736)
            · exact ok_root_8_7_4_b5_b24
            · exact ok_root_8_7_4_b5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix746)
            · exact ok_root_8_7_4_b5_b26
            · exact ok_root_8_7_4_b5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix752)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix752)
            · exact ok_root_8_7_4_b5_b28
            · exact ok_root_8_7_4_b5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix771)
            · exact ok_root_8_7_4_b5_b30
            · exact ok_root_8_7_4_b5_b31

theorem ok_root_8_7_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_8.r.v).add T4_7.r.v).add T5_4.l.v) T1_5.l T2_8.l T3_8.r T4_7.r T5_4.l suffix785 = some suffix927 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_8.r.v).add T4_7.r.v).add T5_4.l.v) T1_5.l T2_8.l T3_8.r T4_7.r T5_4.l ([0, 9, 0, 895, 571, 571, 895, 571, 895, 571, 895, 895, 895, 895, 895, 895, 571, 571, 895, 571, 895, 571, 895, 895, 895, 895, 3199801616789861310, 3808296341276667910, 0, 895, 895, 895, 571, 459, 459, 459, 459, 895, 895, 459, 459, 459, 459, 459, 459, 895, 895, 895, 571, 895, 895, 459, 459, 895, 895, 895, 895, 459, 459, 459, 459, 3574232820626501638, 3520163305303822342, 4608495614604710150, 9, 3961076015978319878, 0, 895, 895, 459, 459, 459, 459, 459, 459, 459, 895, 895, 895, 459, 459, 459, 459, 895, 895, 459, 459, 3915847149102501894, 0, 895, 895, 895, 571, 895, 895, 895, 895, 9, 3700676005111599110, 0, 895, 895, 895, 571, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 459, 895, 895, 895, 895, 895, 895, 895, 895, 2318234625526019114, 9, 9, 0, 895, 895, 895, 459, 895, 895, 895, 459, 895, 895, 895, 895, 895, 3065247567080829654] ++ tail) = some tail from by
      intro tail
      rfl) suffix927
  | decide +kernel

theorem ok_root_8_7_4_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.l T3_8.r.l T4_7.r.l T5_4.r.l suffix928 = some suffix961 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.l T3_8.r.l T4_7.r.l T5_4.r.l ([0, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571] ++ tail) = some tail from by
      intro tail
      rfl) suffix961
  | decide +kernel

theorem ok_root_8_7_4_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.l T3_8.r.l T4_7.r.l T5_4.r.r suffix961 = some suffix994 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.l T3_8.r.l T4_7.r.l T5_4.r.r ([0, 367, 367, 367, 367, 367, 367, 367, 367, 571, 571, 571, 367, 571, 367, 571, 367, 571, 571, 571, 367, 571, 367, 571, 367, 571, 571, 571, 571, 571, 571, 571, 571] ++ tail) = some tail from by
      intro tail
      rfl) suffix994
  | decide +kernel

theorem ok_root_8_7_4_b7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.l T3_8.r.l T4_7.r.r T5_4.r.l suffix994 = some suffix1023 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.l T3_8.r.l T4_7.r.r T5_4.r.l ([0, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571] ++ tail) = some tail from by
      intro tail
      rfl) suffix1023
  | decide +kernel

theorem ok_root_8_7_4_b7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.l T3_8.r.l T4_7.r.r T5_4.r.r suffix1023 = some suffix1056 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.l T3_8.r.l T4_7.r.r T5_4.r.r ([0, 367, 367, 571, 367, 367, 367, 367, 367, 571, 367, 571, 571, 571, 367, 571, 367, 571, 367, 571, 571, 571, 367, 571, 367, 571, 571, 571, 571, 571, 367, 571, 571] ++ tail) = some tail from by
      intro tail
      rfl) suffix1056
  | decide +kernel

theorem ok_root_8_7_4_b7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.l T3_8.r.r T4_7.r.l T5_4.r.l suffix1056 = some suffix1089 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.l T3_8.r.r T4_7.r.l T5_4.r.l ([0, 571, 571, 571, 571, 895, 571, 459, 571, 895, 571, 571, 571, 459, 895, 459, 459, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 895, 571, 459, 571] ++ tail) = some tail from by
      intro tail
      rfl) suffix1089
  | decide +kernel

theorem ok_root_8_7_4_b7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.l T3_8.r.r T4_7.r.l T5_4.r.r suffix1089 = some suffix1122 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.l T3_8.r.r T4_7.r.l T5_4.r.r ([0, 367, 367, 367, 367, 571, 367, 367, 367, 571, 367, 571, 367, 571, 571, 571, 367, 571, 367, 571, 367, 571, 571, 571, 367, 571, 571, 571, 367, 571, 571, 571, 571] ++ tail) = some tail from by
      intro tail
      rfl) suffix1122
  | decide +kernel

theorem ok_root_8_7_4_b7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.l T3_8.r.r T4_7.r.r T5_4.r.l suffix1122 = some suffix1155 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.l T3_8.r.r T4_7.r.r T5_4.r.l ([0, 571, 571, 571, 571, 459, 571, 459, 571, 571, 571, 571, 571, 459, 459, 459, 459, 571, 571, 571, 571, 459, 571, 571, 571, 571, 571, 571, 571, 459, 459, 459, 459] ++ tail) = some tail from by
      intro tail
      rfl) suffix1155
  | decide +kernel

theorem ok_root_8_7_4_b7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.l T3_8.r.r T4_7.r.r T5_4.r.r suffix1155 = some suffix1188 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.l T3_8.r.r T4_7.r.r T5_4.r.r ([0, 367, 367, 367, 367, 367, 367, 367, 367, 571, 367, 571, 367, 571, 367, 571, 367, 571, 367, 571, 367, 571, 367, 571, 367, 571, 367, 571, 367, 571, 367, 571, 367] ++ tail) = some tail from by
      intro tail
      rfl) suffix1188
  | decide +kernel

theorem ok_root_8_7_4_b7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.r T3_8.r.l T4_7.r.l T5_4.r.l suffix1188 = some suffix1213 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.r T3_8.r.l T4_7.r.l T5_4.r.l ([0, 895, 895, 895, 571, 895, 895, 895, 571, 895, 895, 895, 895, 895, 895, 895, 571, 895, 895, 895, 571, 895, 895, 895, 895] ++ tail) = some tail from by
      intro tail
      rfl) suffix1213
  | decide +kernel

theorem ok_root_8_7_4_b7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.r T3_8.r.l T4_7.r.l T5_4.r.r suffix1213 = some suffix1238 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.r T3_8.r.l T4_7.r.l T5_4.r.r ([0, 895, 895, 571, 571, 895, 895, 571, 571, 895, 895, 895, 895, 895, 895, 571, 571, 571, 571, 571, 571, 895, 895, 895, 895] ++ tail) = some tail from by
      intro tail
      rfl) suffix1238
  | decide +kernel

theorem ok_root_8_7_4_b7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.r T3_8.r.l T4_7.r.r T5_4.r.l suffix1238 = some suffix1239 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.r T3_8.r.l T4_7.r.r T5_4.r.l ([3959173794889831858] ++ tail) = some tail from by
      intro tail
      rfl) suffix1239
  | decide +kernel

theorem ok_root_8_7_4_b7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.r T3_8.r.l T4_7.r.r T5_4.r.r suffix1239 = some suffix1264 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.r T3_8.r.l T4_7.r.r T5_4.r.r ([0, 571, 571, 571, 571, 571, 571, 571, 571, 895, 3526326468929218946, 3607391707892819898, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571] ++ tail) = some tail from by
      intro tail
      rfl) suffix1264
  | decide +kernel

theorem ok_root_8_7_4_b7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.r T3_8.r.r T4_7.r.l T5_4.r.l suffix1264 = some suffix1297 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.r T3_8.r.r T4_7.r.l T5_4.r.l ([0, 895, 895, 895, 571, 459, 895, 459, 459, 895, 895, 895, 895, 459, 895, 459, 459, 895, 895, 895, 571, 459, 895, 459, 459, 895, 895, 895, 895, 895, 895, 459, 459] ++ tail) = some tail from by
      intro tail
      rfl) suffix1297
  | decide +kernel

theorem ok_root_8_7_4_b7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.r T3_8.r.r T4_7.r.l T5_4.r.r suffix1297 = some suffix1330 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.r T3_8.r.r T4_7.r.l T5_4.r.r ([0, 895, 895, 571, 571, 895, 1127, 571, 571, 895, 895, 895, 895, 895, 5, 895, 4309951984989534194, 571, 571, 571, 571, 895, 895, 571, 571, 895, 895, 895, 571, 895, 895, 895, 895] ++ tail) = some tail from by
      intro tail
      rfl) suffix1330
  | decide +kernel

theorem ok_root_8_7_4_b7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.r T3_8.r.r T4_7.r.r T5_4.r.l suffix1330 = some suffix1363 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.r T3_8.r.r T4_7.r.r T5_4.r.l ([0, 459, 571, 895, 571, 459, 459, 459, 459, 895, 895, 895, 895, 459, 459, 459, 459, 571, 571, 571, 571, 459, 459, 459, 459, 895, 895, 895, 571, 459, 459, 459, 459] ++ tail) = some tail from by
      intro tail
      rfl) suffix1363
  | decide +kernel

theorem ok_root_8_7_4_b7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.r T3_8.r.r T4_7.r.r T5_4.r.r suffix1363 = some suffix1396 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.r T3_8.r.r T4_7.r.r T5_4.r.r ([0, 571, 571, 571, 571, 571, 571, 571, 571, 895, 571, 571, 571, 895, 1127, 1127, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 459, 571] ++ tail) = some tail from by
      intro tail
      rfl) suffix1396
  | decide +kernel

theorem ok_root_8_7_4_b7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.l T3_8.r.l T4_7.r.l T5_4.r.l suffix1396 = some suffix1427 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.l T3_8.r.l T4_7.r.l T5_4.r.l ([0, 571, 571, 571, 571, 571, 571, 571, 571, 895, 571, 571, 571, 571, 571, 571, 571, 895, 571, 571, 571, 571, 571, 571, 895, 895, 571, 895, 571, 571, 571] ++ tail) = some tail from by
      intro tail
      rfl) suffix1427
  | decide +kernel

theorem ok_root_8_7_4_b7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.l T3_8.r.l T4_7.r.l T5_4.r.r suffix1427 = some suffix1460 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.l T3_8.r.l T4_7.r.l T5_4.r.r ([0, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571] ++ tail) = some tail from by
      intro tail
      rfl) suffix1460
  | decide +kernel

theorem ok_root_8_7_4_b7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.l T3_8.r.l T4_7.r.r T5_4.r.l suffix1460 = some suffix1471 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.l T3_8.r.l T4_7.r.r T5_4.r.l ([0, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571] ++ tail) = some tail from by
      intro tail
      rfl) suffix1471
  | decide +kernel

theorem ok_root_8_7_4_b7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.l T3_8.r.l T4_7.r.r T5_4.r.r suffix1471 = some suffix1502 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.l T3_8.r.l T4_7.r.r T5_4.r.r ([0, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571] ++ tail) = some tail from by
      intro tail
      rfl) suffix1502
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay05_08
