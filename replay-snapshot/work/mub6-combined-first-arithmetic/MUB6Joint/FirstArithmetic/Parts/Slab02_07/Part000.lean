import MUB6Joint.FirstArithmetic.Parts.Slab02_07.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab02_07
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_2.v).add T2_7.v).add v.v) T1_2 T2_7 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix88 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([0, 3334356968433129690, 3663753060179531770, 9, 4113901864800491698, 3317493195395975650, 0, 3546017354910680770, 3599352465160890122, 3887151833330401430, 3109519252447602866, 3235444257593750422, 3780987388239803698, 1, 3164380776683988986, 0, 4185730708411991386, 3861480435211173998, 4607956076416671942, 4609974907974039002, 4105554424796917774, 4609006643204096366, 0, 1, 1, 3433734013639180294, 1, 0, 9, 9, 9, 3582528566307411090, 9, 9, 3300090945690575806, 9, 3718313038246324466, 0, 9, 3344225046279942150, 9, 9, 4221581878764761294, 9, 9, 3799483530684679618, 3538372411423576070, 9, 9, 4609207771210305926, 9, 3353582946592650434, 9, 9, 0, 3352774840543809542, 9, 2750497852007866374, 0, 1, 9, 3298529034785951750, 1, 2956915014637711662, 1, 1, 1, 2372393188321808390, 1, 3406826446393708550, 1, 3092427614913032238, 1, 1, 1, 1, 1, 2858675608831537726, 2417019518698827782, 1, 0, 9, 0, 9, 2480298387442218178, 0, 0, 3924671508571493342] ++ tail) = some tail from by
      intro tail
      rfl) suffix88
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix88 = some suffix167 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([0, 0, 3415138984813988002, 3441698642245710814, 0, 0, 3986801032816263174, 1, 0, 4212204959841375562, 9, 4609303806410511658, 3425604677653591898, 3979062577333270562, 0, 3698812487496364406, 3154088099705655302, 3163789725064492014, 5, 3343431817947510050, 5, 0, 4049816018707542086, 1, 3433724296785031814, 3046441512687628454, 3878973171432420342, 3451237258546377190, 4419168096753463302, 1, 3726651537410224646, 3118674959967088646, 1, 4302346274134291438, 3671957406130106686, 3618705952535998902, 1, 1, 3046494066888298502, 3308449832837837582, 2848889552846712950, 4130980790601249430, 3500653375060406278, 3483456264564896938, 3109570050558784046, 3798929206121410566, 3538335801140048318, 1, 3298958823724675334, 0, 3582007197371987482, 3280240197085688774, 3727241296875917318, 0, 1, 2668428746301272070, 2901973262487515582, 0, 0, 9, 9, 0, 9, 2533962844903305966, 3092170853513688562, 5, 5, 5, 3010815450775811330, 9, 9, 0, 2470674698887754054, 5, 5, 9, 2038487480553960890, 0, 2946535404355022854] ++ tail) = some tail from by
      intro tail
      rfl) suffix167
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix167 = some suffix174 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([0, 0, 0, 5, 2982862459968156238, 3145783084037698762, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix174
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix174 = some suffix183 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([4103084135558412194, 2927345395743873602, 21, 3036248591056443858, 5, 4114858822280798214, 4608634698920588690, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix183
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix183 = some suffix195 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([0, 4005347257468580774, 3852392511335035278, 3461494078002499590, 4609346744763232838, 3037159812568710062, 0, 3907332394275594246, 4609936641499718118, 3853253766055043078, 3308688469490517186, 3444095568424395214] ++ tail) = some tail from by
      intro tail
      rfl) suffix195
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix195 = some suffix213 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([0, 3708452995927233586, 0, 3835695600883064838, 0, 0, 3834395533128471706, 9, 3555269190564303970, 3406782395795797274, 3618073595390686094, 9, 5, 1108860940297696490, 1, 4276977669455069190, 0, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix213
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix213 = some suffix218 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([9, 0, 3362686364694044678, 287498865919502698, 2631112362105389062] ++ tail) = some tail from by
      intro tail
      rfl) suffix218
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix218 = some suffix228 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([2163023891011809286, 0, 1112397601655961346, 0, 1873505698482213854, 2812025764431151110, 0, 0, 17, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix228
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix228 = some suffix269 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([0, 914626546574128754, 13, 0, 1594283045462373030, 1, 1693934000171815526, 1234478877359198862, 1, 1406248981468828222, 1, 1, 0, 1049690554804176658, 13, 13, 0, 1765419702235100218, 2549045822993387526, 17, 2873304454645609262, 1838093168452477878, 2576709621027860486, 2306274015216272522, 3359729214263955462, 1567657288401302494, 2495618241938206726, 3287636074867486862, 1766558941387486102, 2613358387499528198, 2577259649802818650, 3608548436862111750, 0, 1, 3699217598084186118, 3780738800966991878, 2234849665129060862, 0, 4437658255747851434, 0, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix269
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix269 = some suffix293 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([0, 0, 0, 13, 0, 13, 1, 13, 3279632050896609286, 2100335486763336510, 2785058079923707910, 2767052948640670694, 3663330529504145414, 3582732049132101638, 0, 3771723852584624134, 3808332702057996294, 9, 0, 4186072360176706706, 0, 21, 21, 4213348589372269658] ++ tail) = some tail from by
      intro tail
      rfl) suffix293
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix293 = some suffix297 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([3245120604489654422, 3281025160662869162, 0, 3781135857637922266] ++ tail) = some tail from by
      intro tail
      rfl) suffix297
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix297 = some suffix302 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([0, 0, 3673190830882952282, 3951657981464049138, 4492458943662665734] ++ tail) = some tail from by
      intro tail
      rfl) suffix302
  | decide +kernel

theorem ok_root : top3L cfg t2cfg MUB6Joint.HintOwners.hinted ((cfg.W0.add T1_2.v).add T2_7.v) T1_2 T2_7 L3 L4 L5 suffix0 = some suffix302 := by
  have h12 : allH [] run_root suffix302 = some suffix302 := rfl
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


end MUB6Joint.Seed0Native.Slab02_07
