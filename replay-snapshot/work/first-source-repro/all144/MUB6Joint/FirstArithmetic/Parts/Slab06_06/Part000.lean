import MUB6Joint.FirstArithmetic.Parts.Slab06_06.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab06_06
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_6.v).add T2_6.v).add v.v) T1_6 T2_6 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix140 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([2233792399379791014, 0, 0, 378300774169550910, 864364112809836550, 8512714769326430, 0, 1543739256510316550, 935344014254161926, 0, 0, 882703477084414286, 1373490274941755398, 2391407578619864386, 783624233524519622, 0, 1, 1, 17, 1553739770030498438, 468372920907710966, 648490891762745350, 17, 1310545561766626174, 1, 1, 17, 2076157403360575678, 171134933629166118, 342263147146305542, 738587696260957370, 1080861259749245854, 17, 1959063032011071638, 8820740575019878, 8812254176592254, 486386245809505682, 711566296320705690, 684545342093869222, 1, 1238487254236849070, 2899945222410833926, 17, 0, 17, 17, 2067149276786005778, 17, 17, 17, 1968069136329103242, 17, 1715867763157678170, 13, 17, 2544529784794777186, 17, 3192253136122220550, 3958660315626865478, 630500631997907238, 13, 8933999319999618, 0, 13, 513407049965217026, 1553738237076562438, 8371813497423162, 8240018487403562, 8925108464838338, 8977730970093074, 449962140458721286, 756601553311671554, 1116889244802343734, 13, 13, 13, 0, 13, 13, 13, 13, 0, 2391275979964096518, 2967269628321952950, 0, 0, 1462763038566440966, 1967904437536035254, 2814053100343812102, 701575374115946502, 1364262993969730286, 1, 3686826666888642566, 0, 2670182146525632698, 3863609100563412426, 0, 1, 4395227705362669574, 0, 9, 1016772548854384090, 1588137184209649670, 2498623088739123206, 4608041270497714646, 2137468204961375498, 0, 2372328286279637546, 3263649585668188218, 13, 13, 0, 3493307933447151622, 0, 3961601974224528898, 13, 2651388734227483554, 0, 2940283215577717426, 13, 0, 13, 1598774231071747638, 2796625423583370998, 3138213527492238638, 1089101457019263882, 818904646783573294, 1507982387934579894, 2175192363227070014, 2741915747545521238, 3610489230561648094, 0, 0, 0, 0, 0, 0, 9, 3099150630166314782, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix140
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix140 = some suffix149 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([0, 2992882281585002154, 2938108434886686482, 2334397765313885450, 3081040412282975890, 0, 0, 0, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix149
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix149 = some suffix154 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([3718436784845492430, 3263080040413262414, 2839618642876755974, 3591042000322818502, 3280239017000225034] ++ tail) = some tail from by
      intro tail
      rfl) suffix154
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix154 = some suffix158 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([3511094500123537414, 3234983118686185698, 3463703698482395418, 3735130712966166098] ++ tail) = some tail from by
      intro tail
      rfl) suffix158
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix158 = some suffix164 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([1, 3134511939635145450, 3377706318645189702, 0, 4141757687444766726, 4150798465714864134] ++ tail) = some tail from by
      intro tail
      rfl) suffix164
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix164 = some suffix271 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([0, 1, 3942377047143596038, 1, 3888588989500178438, 0, 1, 4212566108594814982, 4410723719784366086, 1, 1, 0, 1, 1, 21, 1, 4267215229427605510, 4609057397068833470, 4348622134779047942, 0, 4042323720958878446, 2828267611650141162, 2720181546591579066, 2117676227080490222, 1544731292607983582, 2228573736453500438, 2624796274281565186, 2751503255900004150, 0, 9, 0, 3417395530564237346, 3335306610911544086, 0, 4421280965643100166, 1, 3889654002536260222, 4295233124416209374, 3645852521553018886, 3835091426507358214, 21, 4609323585119494310, 9, 3799827999945532374, 3628005506018361350, 0, 3871296857432817670, 3898678786074927110, 1, 1, 4591863417217466822, 4077801866592043014, 3602079038394089486, 1, 3808588496279405534, 3880136055082991622, 9, 4411578574375649702, 0, 4430591389857046534, 1, 4611061405632909758, 3907333515428601862, 3961807406460059654, 21, 21, 4609366977731674494, 4609577320281637462, 3953394624332919758, 3854965974423835922, 0, 3962181827804889094, 4070848357655367686, 1, 21, 4610237974957081118, 4610664074853593742, 4123136522333511686, 1, 3611692713169444870, 3427237874398867870, 1, 4115382747581244230, 4575655383243158166, 3889547338127286278, 3944069276916236294, 3837063788420350106, 3880751467339343402, 4088554466294044442, 0, 21, 21, 21, 21, 21, 4222848533044020674, 4610663369607243178, 4609691848450482702, 4610095747711582814, 21, 21, 0, 21, 21, 4610543588812399286, 21, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix271
  | decide +kernel

noncomputable def run_root_6 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_6.v).add T2_6.v).add T3_6.v).add v.v) T1_6 T2_6 T3_6 v L5

noncomputable def run_root_6_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_6.v).add T2_6.v).add T3_6.v).add T4_0.v).add v.v) T1_6 T2_6 T3_6 T4_0 v

theorem ok_root_6_0_0 : run_root_6_0 T5_0 suffix271 = some suffix271 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_0 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix271
  | decide +kernel

theorem ok_root_6_0_1 : run_root_6_0 T5_1 suffix271 = some suffix271 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_0 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix271
  | decide +kernel

theorem ok_root_6_0_2 : run_root_6_0 T5_2 suffix271 = some suffix271 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_0 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix271
  | decide +kernel

theorem ok_root_6_0_3 : run_root_6_0 T5_3 suffix271 = some suffix271 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_0 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix271
  | decide +kernel

theorem ok_root_6_0_4 : run_root_6_0 T5_4 suffix271 = some suffix271 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_0 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix271
  | decide +kernel

theorem ok_root_6_0_5 : run_root_6_0 T5_5 suffix271 = some suffix271 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_0 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix271
  | decide +kernel

theorem ok_root_6_0_6 : run_root_6_0 T5_6 suffix271 = some suffix271 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_0 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix271
  | decide +kernel

theorem ok_root_6_0_7 : run_root_6_0 T5_7 suffix271 = some suffix271 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_0 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix271
  | decide +kernel

theorem ok_root_6_0_8 : run_root_6_0 T5_8 suffix271 = some suffix287 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_0 T5_8 ([0, 3528054952723390470, 4454411426150686726, 3019069690932125702, 0, 1, 1, 13, 1, 13, 3217069367081213958, 13, 1, 2460174857005195974, 3950395741942038582, 2918340914112464418] ++ tail) = some tail from by
      intro tail
      rfl) suffix287
  | decide +kernel

theorem ok_root_6_0_9_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_6.l.v).add T3_6.l.v).add T4_0.l.v).add T5_9.l.v) T1_6.l T2_6.l T3_6.l T4_0.l T5_9.l suffix288 = some suffix289 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_6.l.v).add T3_6.l.v).add T4_0.l.v).add T5_9.l.v) T1_6.l T2_6.l T3_6.l T4_0.l T5_9.l ([3654234727023239174] ++ tail) = some tail from by
      intro tail
      rfl) suffix289
  | decide +kernel

theorem ok_root_6_0_9_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_6.l.v).add T3_6.l.v).add T4_0.l.v).add T5_9.r.v) T1_6.l T2_6.l T3_6.l T4_0.l T5_9.r suffix289 = some suffix289 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_6.l.v).add T3_6.l.v).add T4_0.l.v).add T5_9.r.v) T1_6.l T2_6.l T3_6.l T4_0.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix289
  | decide +kernel

theorem ok_root_6_0_9_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_6.l.v).add T3_6.l.v).add T4_0.r.v).add T5_9.l.v) T1_6.l T2_6.l T3_6.l T4_0.r T5_9.l suffix289 = some suffix289 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_6.l.v).add T3_6.l.v).add T4_0.r.v).add T5_9.l.v) T1_6.l T2_6.l T3_6.l T4_0.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix289
  | decide +kernel

theorem ok_root_6_0_9_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_6.l.v).add T3_6.l.v).add T4_0.r.v).add T5_9.r.v) T1_6.l T2_6.l T3_6.l T4_0.r T5_9.r suffix289 = some suffix289 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_6.l.v).add T3_6.l.v).add T4_0.r.v).add T5_9.r.v) T1_6.l T2_6.l T3_6.l T4_0.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix289
  | decide +kernel

theorem ok_root_6_0_9_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_6.l.v).add T3_6.r.v).add T4_0.l.v).add T5_9.l.v) T1_6.l T2_6.l T3_6.r T4_0.l T5_9.l suffix289 = some suffix289 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_6.l.v).add T3_6.r.v).add T4_0.l.v).add T5_9.l.v) T1_6.l T2_6.l T3_6.r T4_0.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix289
  | decide +kernel

theorem ok_root_6_0_9_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_6.l.v).add T3_6.r.v).add T4_0.l.v).add T5_9.r.v) T1_6.l T2_6.l T3_6.r T4_0.l T5_9.r suffix289 = some suffix289 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_6.l.v).add T3_6.r.v).add T4_0.l.v).add T5_9.r.v) T1_6.l T2_6.l T3_6.r T4_0.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix289
  | decide +kernel

theorem ok_root_6_0_9_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_6.l.v).add T3_6.r.v).add T4_0.r.v).add T5_9.l.v) T1_6.l T2_6.l T3_6.r T4_0.r T5_9.l suffix289 = some suffix289 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_6.l.v).add T3_6.r.v).add T4_0.r.v).add T5_9.l.v) T1_6.l T2_6.l T3_6.r T4_0.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix289
  | decide +kernel

theorem ok_root_6_0_9_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_6.l.v).add T3_6.r.v).add T4_0.r.v).add T5_9.r.v) T1_6.l T2_6.l T3_6.r T4_0.r T5_9.r suffix289 = some suffix289 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_6.l.v).add T3_6.r.v).add T4_0.r.v).add T5_9.r.v) T1_6.l T2_6.l T3_6.r T4_0.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix289
  | decide +kernel

theorem ok_root_6_0_9_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_6.r.v).add T3_6.l.v).add T4_0.l.v).add T5_9.l.v) T1_6.l T2_6.r T3_6.l T4_0.l T5_9.l suffix289 = some suffix290 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_6.r.v).add T3_6.l.v).add T4_0.l.v).add T5_9.l.v) T1_6.l T2_6.r T3_6.l T4_0.l T5_9.l ([4607708992899129630] ++ tail) = some tail from by
      intro tail
      rfl) suffix290
  | decide +kernel

theorem ok_root_6_0_9_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_6.r.v).add T3_6.l.v).add T4_0.l.v).add T5_9.r.v) T1_6.l T2_6.r T3_6.l T4_0.l T5_9.r suffix290 = some suffix291 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_6.r.v).add T3_6.l.v).add T4_0.l.v).add T5_9.r.v) T1_6.l T2_6.r T3_6.l T4_0.l T5_9.r ([4607875346398093982] ++ tail) = some tail from by
      intro tail
      rfl) suffix291
  | decide +kernel

theorem ok_root_6_0_9_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_6.r.v).add T3_6.l.v).add T4_0.r.v).add T5_9.l.v) T1_6.l T2_6.r T3_6.l T4_0.r T5_9.l suffix291 = some suffix291 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_6.r.v).add T3_6.l.v).add T4_0.r.v).add T5_9.l.v) T1_6.l T2_6.r T3_6.l T4_0.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix291
  | decide +kernel

theorem ok_root_6_0_9_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_6.r.v).add T3_6.l.v).add T4_0.r.v).add T5_9.r.v) T1_6.l T2_6.r T3_6.l T4_0.r T5_9.r suffix291 = some suffix291 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_6.r.v).add T3_6.l.v).add T4_0.r.v).add T5_9.r.v) T1_6.l T2_6.r T3_6.l T4_0.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix291
  | decide +kernel

theorem ok_root_6_0_9_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_6.r.v).add T3_6.r.v).add T4_0.l.v).add T5_9.l.v) T1_6.l T2_6.r T3_6.r T4_0.l T5_9.l suffix291 = some suffix291 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_6.r.v).add T3_6.r.v).add T4_0.l.v).add T5_9.l.v) T1_6.l T2_6.r T3_6.r T4_0.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix291
  | decide +kernel

theorem ok_root_6_0_9_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_6.r.v).add T3_6.r.v).add T4_0.l.v).add T5_9.r.v) T1_6.l T2_6.r T3_6.r T4_0.l T5_9.r suffix291 = some suffix291 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_6.r.v).add T3_6.r.v).add T4_0.l.v).add T5_9.r.v) T1_6.l T2_6.r T3_6.r T4_0.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix291
  | decide +kernel

theorem ok_root_6_0_9_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_6.r.v).add T3_6.r.v).add T4_0.r.v).add T5_9.l.v) T1_6.l T2_6.r T3_6.r T4_0.r T5_9.l suffix291 = some suffix291 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_6.r.v).add T3_6.r.v).add T4_0.r.v).add T5_9.l.v) T1_6.l T2_6.r T3_6.r T4_0.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix291
  | decide +kernel

theorem ok_root_6_0_9_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_6.r.v).add T3_6.r.v).add T4_0.r.v).add T5_9.r.v) T1_6.l T2_6.r T3_6.r T4_0.r T5_9.r suffix291 = some suffix291 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_6.r.v).add T3_6.r.v).add T4_0.r.v).add T5_9.r.v) T1_6.l T2_6.r T3_6.r T4_0.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix291
  | decide +kernel

theorem ok_root_6_0_9_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_6.l.v).add T3_6.l.v).add T4_0.l.v).add T5_9.l.v) T1_6.r T2_6.l T3_6.l T4_0.l T5_9.l suffix291 = some suffix359 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_6.l.v).add T3_6.l.v).add T4_0.l.v).add T5_9.l.v) T1_6.r T2_6.l T3_6.l T4_0.l T5_9.l ([0, 3563758200096530438, 1, 3463839857835368622, 3617305173070938118, 1, 1920490570298433686, 1722903821515481094, 3154388013394903046, 0, 1, 1, 1, 1, 1, 1, 0, 13, 13, 13, 13, 13, 13, 1, 13, 13, 13, 13, 1, 1, 13, 13, 13, 2513659501331300942, 1, 1, 13, 13, 13, 13, 0, 1, 1, 13, 2729656362150240886, 2648943413123236166, 1, 1, 13, 2279595466684233074, 13, 1990978063052595942, 1, 1, 1, 13, 880115077079999390, 13, 2699723016511229958, 1591, 1, 1, 13, 1757666093072119042, 13, 1378919522464702950, 2603959805935263750, 2487274873540706310] ++ tail) = some tail from by
      intro tail
      rfl) suffix359
  | decide +kernel

theorem ok_root_6_0_9_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_6.l.v).add T3_6.l.v).add T4_0.l.v).add T5_9.r.v) T1_6.r T2_6.l T3_6.l T4_0.l T5_9.r suffix359 = some suffix381 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_6.l.v).add T3_6.l.v).add T4_0.l.v).add T5_9.r.v) T1_6.r T2_6.l T3_6.l T4_0.l T5_9.r ([0, 1, 3762066479395475462, 0, 1, 1, 1, 0, 2640547276556693598, 1, 5, 1, 1912133364275527686, 2020984332709662814, 1, 1, 1578014689714377818, 5, 1307481623647207942, 9, 2948637834392637966, 2487802188540116998] ++ tail) = some tail from by
      intro tail
      rfl) suffix381
  | decide +kernel

theorem ok_root_6_0_9_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_6.l.v).add T3_6.l.v).add T4_0.r.v).add T5_9.l.v) T1_6.r T2_6.l T3_6.l T4_0.r T5_9.l suffix381 = some suffix382 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_6.l.v).add T3_6.l.v).add T4_0.r.v).add T5_9.l.v) T1_6.r T2_6.l T3_6.l T4_0.r T5_9.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix382
  | decide +kernel

theorem ok_root_6_0_9_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_6.l.v).add T3_6.l.v).add T4_0.r.v).add T5_9.r.v) T1_6.r T2_6.l T3_6.l T4_0.r T5_9.r suffix382 = some suffix382 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_6.l.v).add T3_6.l.v).add T4_0.r.v).add T5_9.r.v) T1_6.r T2_6.l T3_6.l T4_0.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix382
  | decide +kernel

theorem ok_root_6_0_9_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_6.l.v).add T3_6.r.v).add T4_0.l.v).add T5_9.l.v) T1_6.r T2_6.l T3_6.r T4_0.l T5_9.l suffix382 = some suffix387 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_6.l.v).add T3_6.r.v).add T4_0.l.v).add T5_9.l.v) T1_6.r T2_6.l T3_6.r T4_0.l T5_9.l ([0, 13, 2054921260241118466, 13, 1883120369986953790] ++ tail) = some tail from by
      intro tail
      rfl) suffix387
  | decide +kernel

theorem ok_root_6_0_9_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_6.l.v).add T3_6.r.v).add T4_0.l.v).add T5_9.r.v) T1_6.r T2_6.l T3_6.r T4_0.l T5_9.r suffix387 = some suffix389 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_6.l.v).add T3_6.r.v).add T4_0.l.v).add T5_9.r.v) T1_6.r T2_6.l T3_6.r T4_0.l T5_9.r ([0, 2046556090526602522] ++ tail) = some tail from by
      intro tail
      rfl) suffix389
  | decide +kernel

theorem ok_root_6_0_9_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_6.l.v).add T3_6.r.v).add T4_0.r.v).add T5_9.l.v) T1_6.r T2_6.l T3_6.r T4_0.r T5_9.l suffix389 = some suffix389 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_6.l.v).add T3_6.r.v).add T4_0.r.v).add T5_9.l.v) T1_6.r T2_6.l T3_6.r T4_0.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix389
  | decide +kernel

theorem ok_root_6_0_9_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_6.l.v).add T3_6.r.v).add T4_0.r.v).add T5_9.r.v) T1_6.r T2_6.l T3_6.r T4_0.r T5_9.r suffix389 = some suffix389 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_6.l.v).add T3_6.r.v).add T4_0.r.v).add T5_9.r.v) T1_6.r T2_6.l T3_6.r T4_0.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix389
  | decide +kernel

theorem ok_root_6_0_9_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_6.r.v).add T3_6.l.v).add T4_0.l.v).add T5_9.l.v) T1_6.r T2_6.r T3_6.l T4_0.l T5_9.l suffix389 = some suffix507 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_6.r.v).add T3_6.l.v).add T4_0.l.v).add T5_9.l.v) T1_6.r T2_6.r T3_6.l T4_0.l T5_9.l ([0, 4607682900486750222, 4608122134351421542, 1, 1, 4039737135805309766, 4472082580284908166, 17, 3805549483675378038, 21, 21, 4607277314570166614, 4454067429661615538, 17, 4301992184710479878, 0, 1, 1, 4607278229104255062, 4490905390550130694, 1, 1, 21, 21, 1, 1, 21, 21, 4201865696213008974, 4535131794188312734, 1, 1, 1591, 1591, 1, 1, 4609013356164174550, 4609522992965243510, 1, 1, 4608156690534810746, 4609110882371392070, 4535272367889838086, 4283791518997934086, 1, 3608661314788696070, 0, 13, 3580370008106034538, 13, 3188556617765757894, 13, 13, 13, 17, 4003707925932566298, 3580369432689878410, 17, 17, 3625406106905773354, 3643420617310741618, 3215578266692485998, 3107491918929199718, 13, 13, 13, 13, 4093779986671363842, 4228887932626560730, 3643419852874098002, 3652426996495566042, 17, 3643420290599168122, 17, 3269621307400210106, 0, 3679449286109217986, 3949665384488158118, 3152527855467119326, 3188556695959847278, 13, 3215605316872615666, 2828268914098398554, 2774225830612116674, 4165837486907246314, 4481089400902985378, 3625405390535263506, 3751506111683986538, 3652427430176966770, 3787535479320176778, 17, 3314657304235402898, 1591, 1591, 3008412762019438766, 2801800964097966086, 2963535678615717618, 2891759559923103426, 2585074714659562634, 2422945300447241086, 4517118231594460810, 1591, 3724484496320996386, 4454604022042796038, 3715477944908949658, 3913636388843636938, 3233592527787460218, 3251606935197025826, 3350686350246265158, 3508347247306399750, 4607910880790528934, 4608327991329080310, 4544139318963515582, 4607593552828018910, 4201866257662248394, 4607268929803560386, 17, 3841577657370829874] ++ tail) = some tail from by
      intro tail
      rfl) suffix507
  | decide +kernel

theorem ok_root_6_0_9_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_6.r.v).add T3_6.l.v).add T4_0.l.v).add T5_9.r.v) T1_6.r T2_6.r T3_6.l T4_0.l T5_9.r suffix507 = some suffix634 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_6.r.v).add T3_6.l.v).add T4_0.l.v).add T5_9.r.v) T1_6.r T2_6.r T3_6.l T4_0.l T5_9.r ([0, 4608627326037180622, 1, 4607779405376017094, 4210873231770222622, 21, 21, 4607663801857712526, 4607523665219044826, 4183851014855656474, 0, 1, 4374598466796150790, 4375354346973675526, 1, 1, 21, 21, 1, 21, 21, 4553664698685906950, 4464265109289828358, 1, 1, 1595, 3845138112851992582, 1, 1, 21, 21, 1, 1, 4609589857639551590, 4609927502177870814, 4122351867687567366, 4050971027632209926, 4610129890704236718, 1, 1, 0, 4607217499610714494, 4167178725529490102, 3233856412385550342, 3162581133839229046, 3305941192591742650, 5, 2792240384285238230, 2819675201238414166, 4607585718587401842, 21, 4012714770244125542, 4562153693559234974, 4075765915860875426, 5, 3422743712790603314, 3661434502079444386, 1591, 3961437259521069262, 2658428517894774790, 2641117265904091142, 2919168186291205738, 2848028942256838314, 2279111570847220310, 2253017230752092910, 1591, 4609480113409844254, 4409031108283637886, 4427968332550701062, 4382010836299004186, 4094808860311689450, 3377707708044510594, 3733492019269211234, 4303296959336158094, 3590009449670180870, 3680903052750528678, 0, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 4609311698818270378, 4608120502860210494, 4608678260671791518, 0, 21, 21, 21, 21, 21, 21, 3823563688222672818, 4084772398158727058, 21, 21, 21, 21, 21, 21, 4607461697104627034, 4608041741329564978, 4607436244288207458, 4607981224358107754, 3976685929415460778, 4391016889335326586, 21, 21, 21, 21, 21, 21, 21, 21, 4608824486648051486, 4273922612362888070, 4607663081187558222] ++ tail) = some tail from by
      intro tail
      rfl) suffix634
  | decide +kernel

theorem ok_root_6_0_9_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_6.r.v).add T3_6.l.v).add T4_0.r.v).add T5_9.l.v) T1_6.r T2_6.r T3_6.l T4_0.r T5_9.l suffix634 = some suffix635 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_6.r.v).add T3_6.l.v).add T4_0.r.v).add T5_9.l.v) T1_6.r T2_6.r T3_6.l T4_0.r T5_9.l ([3662331234600263686] ++ tail) = some tail from by
      intro tail
      rfl) suffix635
  | decide +kernel

theorem ok_root_6_0_9_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_6.r.v).add T3_6.l.v).add T4_0.r.v).add T5_9.r.v) T1_6.r T2_6.r T3_6.l T4_0.r T5_9.r suffix635 = some suffix636 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_6.r.v).add T3_6.l.v).add T4_0.r.v).add T5_9.r.v) T1_6.r T2_6.r T3_6.l T4_0.r T5_9.r ([4058629319552442374] ++ tail) = some tail from by
      intro tail
      rfl) suffix636
  | decide +kernel

theorem ok_root_6_0_9_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_6.r.v).add T3_6.r.v).add T4_0.l.v).add T5_9.l.v) T1_6.r T2_6.r T3_6.r T4_0.l T5_9.l suffix636 = some suffix644 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_6.r.v).add T3_6.r.v).add T4_0.l.v).add T5_9.l.v) T1_6.r T2_6.r T3_6.r T4_0.l T5_9.l ([0, 3035434848247301690, 3161544528932071010, 17, 2738196724125426850, 17, 3661434268755396682, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix644
  | decide +kernel

theorem ok_root_6_0_9_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_6.r.v).add T3_6.r.v).add T4_0.l.v).add T5_9.r.v) T1_6.r T2_6.r T3_6.r T4_0.l T5_9.r suffix644 = some suffix653 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_6.r.v).add T3_6.r.v).add T4_0.l.v).add T5_9.r.v) T1_6.r T2_6.r T3_6.r T4_0.l T5_9.r ([0, 3351275921171551978, 3064359379726768082, 2855290220773385222, 2937295496274515122, 4138815593586211058, 4166724944446626162, 3386714129893820114, 3823562856487585482] ++ tail) = some tail from by
      intro tail
      rfl) suffix653
  | decide +kernel

theorem ok_root_6_0_9_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_6.r.v).add T3_6.r.v).add T4_0.r.v).add T5_9.l.v) T1_6.r T2_6.r T3_6.r T4_0.r T5_9.l suffix653 = some suffix654 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_6.r.v).add T3_6.r.v).add T4_0.r.v).add T5_9.l.v) T1_6.r T2_6.r T3_6.r T4_0.r T5_9.l ([2891318479953659194] ++ tail) = some tail from by
      intro tail
      rfl) suffix654
  | decide +kernel

theorem ok_root_6_0_9_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_6.r.v).add T3_6.r.v).add T4_0.r.v).add T5_9.r.v) T1_6.r T2_6.r T3_6.r T4_0.r T5_9.r suffix654 = some suffix655 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_6.r.v).add T3_6.r.v).add T4_0.r.v).add T5_9.r.v) T1_6.r T2_6.r T3_6.r T4_0.r T5_9.r ([3107490498397406762] ++ tail) = some tail from by
      intro tail
      rfl) suffix655
  | decide +kernel

theorem ok_root_6_0_9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_6.v).add T2_6.v).add T3_6.v).add T4_0.v).add T5_9.v) T1_6 T2_6 T3_6 T4_0 T5_9 suffix287 = some suffix655 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_6 T2_6 T3_6 T4_0 T5_9 suffix288 = some suffix655
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix291)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix289)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix289)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix289)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix289)
            · exact ok_root_6_0_9_b0
            · exact ok_root_6_0_9_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix289)
            · exact ok_root_6_0_9_b2
            · exact ok_root_6_0_9_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix289)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix289)
            · exact ok_root_6_0_9_b4
            · exact ok_root_6_0_9_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix289)
            · exact ok_root_6_0_9_b6
            · exact ok_root_6_0_9_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix291)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix291)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix290)
            · exact ok_root_6_0_9_b8
            · exact ok_root_6_0_9_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix291)
            · exact ok_root_6_0_9_b10
            · exact ok_root_6_0_9_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix291)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix291)
            · exact ok_root_6_0_9_b12
            · exact ok_root_6_0_9_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix291)
            · exact ok_root_6_0_9_b14
            · exact ok_root_6_0_9_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix389)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix382)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix381)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix359)
            · exact ok_root_6_0_9_b16
            · exact ok_root_6_0_9_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix382)
            · exact ok_root_6_0_9_b18
            · exact ok_root_6_0_9_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix389)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix387)
            · exact ok_root_6_0_9_b20
            · exact ok_root_6_0_9_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix389)
            · exact ok_root_6_0_9_b22
            · exact ok_root_6_0_9_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix636)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix634)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix507)
            · exact ok_root_6_0_9_b24
            · exact ok_root_6_0_9_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix635)
            · exact ok_root_6_0_9_b26
            · exact ok_root_6_0_9_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix653)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix644)
            · exact ok_root_6_0_9_b28
            · exact ok_root_6_0_9_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix654)
            · exact ok_root_6_0_9_b30
            · exact ok_root_6_0_9_b31

theorem ok_root_6_0_10 : run_root_6_0 T5_10 suffix655 = some suffix660 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_0 T5_10 ([0, 4213038578622330210, 4059089710736335454, 3118313446723033570, 3171305251799336938] ++ tail) = some tail from by
      intro tail
      rfl) suffix660
  | decide +kernel

theorem ok_root_6_0_11 : run_root_6_0 T5_11 suffix660 = some suffix660 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_0 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix660
  | decide +kernel

theorem ok_root_6_0 : run_root_6 T4_0 suffix271 = some suffix660 := by
  have h12 : allH [] run_root_6_0 suffix660 = some suffix660 := rfl
  have h11 := prepend (f := run_root_6_0) ok_root_6_0_11 h12
  have h10 := prepend (f := run_root_6_0) ok_root_6_0_10 h11
  have h9 := prepend (f := run_root_6_0) ok_root_6_0_9 h10
  have h8 := prepend (f := run_root_6_0) ok_root_6_0_8 h9
  have h7 := prepend (f := run_root_6_0) ok_root_6_0_7 h8
  have h6 := prepend (f := run_root_6_0) ok_root_6_0_6 h7
  have h5 := prepend (f := run_root_6_0) ok_root_6_0_5 h6
  have h4 := prepend (f := run_root_6_0) ok_root_6_0_4 h5
  have h3 := prepend (f := run_root_6_0) ok_root_6_0_3 h4
  have h2 := prepend (f := run_root_6_0) ok_root_6_0_2 h3
  have h1 := prepend (f := run_root_6_0) ok_root_6_0_1 h2
  have h0 := prepend (f := run_root_6_0) ok_root_6_0_0 h1
  exact h0

theorem ok_root_6_1 : run_root_6 T4_1 suffix660 = some suffix662 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_1 ([1855490256866661242, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix662
  | decide +kernel

theorem ok_root_6_2 : run_root_6 T4_2 suffix662 = some suffix662 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix662
  | decide +kernel

theorem ok_root_6_3 : run_root_6 T4_3 suffix662 = some suffix662 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix662
  | decide +kernel

theorem ok_root_6_4 : run_root_6 T4_4 suffix662 = some suffix662 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix662
  | decide +kernel

theorem ok_root_6_5 : run_root_6 T4_5 suffix662 = some suffix662 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix662
  | decide +kernel

theorem ok_root_6_6 : run_root_6 T4_6 suffix662 = some suffix663 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_6 ([2909331503846632662] ++ tail) = some tail from by
      intro tail
      rfl) suffix663
  | decide +kernel

theorem ok_root_6_7 : run_root_6 T4_7 suffix663 = some suffix665 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_7 ([17, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix665
  | decide +kernel

theorem ok_root_6_8 : run_root_6 T4_8 suffix665 = some suffix667 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_8 ([1, 2211219044928306886] ++ tail) = some tail from by
      intro tail
      rfl) suffix667
  | decide +kernel

theorem ok_root_6_9 : run_root_6 T4_9 suffix667 = some suffix669 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_9 ([2337366188017433774, 2643223300158790934] ++ tail) = some tail from by
      intro tail
      rfl) suffix669
  | decide +kernel

theorem ok_root_6_10 : run_root_6 T4_10 suffix669 = some suffix671 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_10 ([0, 3138444745282427346] ++ tail) = some tail from by
      intro tail
      rfl) suffix671
  | decide +kernel

noncomputable def run_root_6_11 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_6.v).add T2_6.v).add T3_6.v).add T4_11.v).add v.v) T1_6 T2_6 T3_6 T4_11 v

theorem ok_root_6_11_0 : run_root_6_11 T5_0 suffix671 = some suffix671 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_11 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix671
  | decide +kernel

theorem ok_root_6_11_1 : run_root_6_11 T5_1 suffix671 = some suffix671 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_11 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix671
  | decide +kernel

theorem ok_root_6_11_2 : run_root_6_11 T5_2 suffix671 = some suffix671 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_11 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix671
  | decide +kernel

theorem ok_root_6_11_3 : run_root_6_11 T5_3 suffix671 = some suffix671 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_11 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix671
  | decide +kernel

theorem ok_root_6_11_4 : run_root_6_11 T5_4 suffix671 = some suffix671 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_11 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix671
  | decide +kernel

theorem ok_root_6_11_5 : run_root_6_11 T5_5 suffix671 = some suffix671 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_11 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix671
  | decide +kernel

theorem ok_root_6_11_6 : run_root_6_11 T5_6 suffix671 = some suffix671 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_11 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix671
  | decide +kernel

theorem ok_root_6_11_7 : run_root_6_11 T5_7 suffix671 = some suffix671 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_11 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix671
  | decide +kernel

theorem ok_root_6_11_8 : run_root_6_11 T5_8 suffix671 = some suffix710 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_11 T5_8 ([0, 4241242954603525086, 3690519571348791462, 4141064183575085062, 4608593793042301670, 9, 3547670658975462762, 3154767137233568358, 0, 13, 13, 13, 13, 13, 13, 4294195434640106438, 13, 4140219827339911262, 13, 13, 13, 2939491556481459030, 13, 2749680666091274270, 13, 13, 3529058023061972298, 3482993348290519550, 3645422002105491710, 13, 13, 13, 9, 0, 21, 4608131895046390542, 9, 4338483290469507974, 3824479669468636618] ++ tail) = some tail from by
      intro tail
      rfl) suffix710
  | decide +kernel

theorem ok_root_6_11_9_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_6.l.v).add T3_6.l.v).add T4_11.l.v).add T5_9.l.v) T1_6.l T2_6.l T3_6.l T4_11.l T5_9.l suffix711 = some suffix712 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_6.l.v).add T3_6.l.v).add T4_11.l.v).add T5_9.l.v) T1_6.l T2_6.l T3_6.l T4_11.l T5_9.l ([3718873090042631674] ++ tail) = some tail from by
      intro tail
      rfl) suffix712
  | decide +kernel

theorem ok_root_6_11_9_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_6.l.v).add T3_6.l.v).add T4_11.l.v).add T5_9.r.v) T1_6.l T2_6.l T3_6.l T4_11.l T5_9.r suffix712 = some suffix712 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_6.l.v).add T3_6.l.v).add T4_11.l.v).add T5_9.r.v) T1_6.l T2_6.l T3_6.l T4_11.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix712
  | decide +kernel

theorem ok_root_6_11_9_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_6.l.v).add T3_6.l.v).add T4_11.r.v).add T5_9.l.v) T1_6.l T2_6.l T3_6.l T4_11.r T5_9.l suffix712 = some suffix713 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_6.l.v).add T3_6.l.v).add T4_11.r.v).add T5_9.l.v) T1_6.l T2_6.l T3_6.l T4_11.r T5_9.l ([4447678368808603654] ++ tail) = some tail from by
      intro tail
      rfl) suffix713
  | decide +kernel

theorem ok_root_6_11_9_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_6.l.v).add T3_6.l.v).add T4_11.r.v).add T5_9.r.v) T1_6.l T2_6.l T3_6.l T4_11.r T5_9.r suffix713 = some suffix713 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_6.l.v).add T3_6.l.v).add T4_11.r.v).add T5_9.r.v) T1_6.l T2_6.l T3_6.l T4_11.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix713
  | decide +kernel

theorem ok_root_6_11_9_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_6.l.v).add T3_6.r.v).add T4_11.l.v).add T5_9.l.v) T1_6.l T2_6.l T3_6.r T4_11.l T5_9.l suffix713 = some suffix713 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_6.l.v).add T3_6.r.v).add T4_11.l.v).add T5_9.l.v) T1_6.l T2_6.l T3_6.r T4_11.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix713
  | decide +kernel

theorem ok_root_6_11_9_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_6.l.v).add T3_6.r.v).add T4_11.l.v).add T5_9.r.v) T1_6.l T2_6.l T3_6.r T4_11.l T5_9.r suffix713 = some suffix713 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_6.l.v).add T3_6.r.v).add T4_11.l.v).add T5_9.r.v) T1_6.l T2_6.l T3_6.r T4_11.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix713
  | decide +kernel

theorem ok_root_6_11_9_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_6.l.v).add T3_6.r.v).add T4_11.r.v).add T5_9.l.v) T1_6.l T2_6.l T3_6.r T4_11.r T5_9.l suffix713 = some suffix713 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_6.l.v).add T3_6.r.v).add T4_11.r.v).add T5_9.l.v) T1_6.l T2_6.l T3_6.r T4_11.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix713
  | decide +kernel

theorem ok_root_6_11_9_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_6.l.v).add T3_6.r.v).add T4_11.r.v).add T5_9.r.v) T1_6.l T2_6.l T3_6.r T4_11.r T5_9.r suffix713 = some suffix713 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_6.l.v).add T3_6.r.v).add T4_11.r.v).add T5_9.r.v) T1_6.l T2_6.l T3_6.r T4_11.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix713
  | decide +kernel

theorem ok_root_6_11_9_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_6.r.v).add T3_6.l.v).add T4_11.l.v).add T5_9.l.v) T1_6.l T2_6.r T3_6.l T4_11.l T5_9.l suffix713 = some suffix713 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_6.r.v).add T3_6.l.v).add T4_11.l.v).add T5_9.l.v) T1_6.l T2_6.r T3_6.l T4_11.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix713
  | decide +kernel

theorem ok_root_6_11_9_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_6.r.v).add T3_6.l.v).add T4_11.l.v).add T5_9.r.v) T1_6.l T2_6.r T3_6.l T4_11.l T5_9.r suffix713 = some suffix713 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_6.r.v).add T3_6.l.v).add T4_11.l.v).add T5_9.r.v) T1_6.l T2_6.r T3_6.l T4_11.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix713
  | decide +kernel

theorem ok_root_6_11_9_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_6.r.v).add T3_6.l.v).add T4_11.r.v).add T5_9.l.v) T1_6.l T2_6.r T3_6.l T4_11.r T5_9.l suffix713 = some suffix714 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_6.r.v).add T3_6.l.v).add T4_11.r.v).add T5_9.l.v) T1_6.l T2_6.r T3_6.l T4_11.r T5_9.l ([4608839483042923526] ++ tail) = some tail from by
      intro tail
      rfl) suffix714
  | decide +kernel

theorem ok_root_6_11_9_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_6.r.v).add T3_6.l.v).add T4_11.r.v).add T5_9.r.v) T1_6.l T2_6.r T3_6.l T4_11.r T5_9.r suffix714 = some suffix715 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_6.r.v).add T3_6.l.v).add T4_11.r.v).add T5_9.r.v) T1_6.l T2_6.r T3_6.l T4_11.r T5_9.r ([4609217187633198498] ++ tail) = some tail from by
      intro tail
      rfl) suffix715
  | decide +kernel

theorem ok_root_6_11_9_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_6.r.v).add T3_6.r.v).add T4_11.l.v).add T5_9.l.v) T1_6.l T2_6.r T3_6.r T4_11.l T5_9.l suffix715 = some suffix715 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_6.r.v).add T3_6.r.v).add T4_11.l.v).add T5_9.l.v) T1_6.l T2_6.r T3_6.r T4_11.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix715
  | decide +kernel

theorem ok_root_6_11_9_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_6.r.v).add T3_6.r.v).add T4_11.l.v).add T5_9.r.v) T1_6.l T2_6.r T3_6.r T4_11.l T5_9.r suffix715 = some suffix715 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_6.r.v).add T3_6.r.v).add T4_11.l.v).add T5_9.r.v) T1_6.l T2_6.r T3_6.r T4_11.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix715
  | decide +kernel

theorem ok_root_6_11_9_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_6.r.v).add T3_6.r.v).add T4_11.r.v).add T5_9.l.v) T1_6.l T2_6.r T3_6.r T4_11.r T5_9.l suffix715 = some suffix715 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_6.r.v).add T3_6.r.v).add T4_11.r.v).add T5_9.l.v) T1_6.l T2_6.r T3_6.r T4_11.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix715
  | decide +kernel

theorem ok_root_6_11_9_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_6.r.v).add T3_6.r.v).add T4_11.r.v).add T5_9.r.v) T1_6.l T2_6.r T3_6.r T4_11.r T5_9.r suffix715 = some suffix715 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_6.r.v).add T3_6.r.v).add T4_11.r.v).add T5_9.r.v) T1_6.l T2_6.r T3_6.r T4_11.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix715
  | decide +kernel

theorem ok_root_6_11_9_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_6.l.v).add T3_6.l.v).add T4_11.l.v).add T5_9.l.v) T1_6.r T2_6.l T3_6.l T4_11.l T5_9.l suffix715 = some suffix716 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_6.l.v).add T3_6.l.v).add T4_11.l.v).add T5_9.l.v) T1_6.r T2_6.l T3_6.l T4_11.l T5_9.l ([3746370096864433642] ++ tail) = some tail from by
      intro tail
      rfl) suffix716
  | decide +kernel


end MUB6Joint.Seed0Native.Slab06_06
