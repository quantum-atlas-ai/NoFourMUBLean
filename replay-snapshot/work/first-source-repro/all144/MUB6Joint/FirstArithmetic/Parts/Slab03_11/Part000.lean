import MUB6Joint.FirstArithmetic.Parts.Slab03_11.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab03_11
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_3.v).add T2_11.v).add v.v) T1_3 T2_11 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix0 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix0
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix0 = some suffix12 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([7937541211121690, 1467794225524382594, 0, 21, 0, 7655471781997002, 8724368106883194, 918733469617744322, 207163162353035994, 1796934122745182930, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix12
  | decide +kernel

noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_3.v).add T2_11.v).add T3_2.v).add v.v) T1_3 T2_11 T3_2 v L5

theorem ok_root_2_0 : run_root_2 T4_0 suffix12 = some suffix12 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12
  | decide +kernel

theorem ok_root_2_1 : run_root_2 T4_1 suffix12 = some suffix12 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12
  | decide +kernel

theorem ok_root_2_2 : run_root_2 T4_2 suffix12 = some suffix12 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12
  | decide +kernel

theorem ok_root_2_3 : run_root_2 T4_3 suffix12 = some suffix17 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_3 ([0, 0, 0, 21, 5224594045127442] ++ tail) = some tail from by
      intro tail
      rfl) suffix17
  | decide +kernel

noncomputable def run_root_2_4 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_3.v).add T2_11.v).add T3_2.v).add T4_4.v).add v.v) T1_3 T2_11 T3_2 T4_4 v

theorem ok_root_2_4_0_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_2.l.v).add T4_4.l.v).add T5_0.l.v) T1_3.l T2_11.l T3_2.l T4_4.l T5_0.l suffix18 = some suffix19 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_2.l.v).add T4_4.l.v).add T5_0.l.v) T1_3.l T2_11.l T3_2.l T4_4.l T5_0.l ([2064570547173334086] ++ tail) = some tail from by
      intro tail
      rfl) suffix19
  | decide +kernel

theorem ok_root_2_4_0_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_2.l.v).add T4_4.l.v).add T5_0.r.v) T1_3.l T2_11.l T3_2.l T4_4.l T5_0.r suffix19 = some suffix19 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_2.l.v).add T4_4.l.v).add T5_0.r.v) T1_3.l T2_11.l T3_2.l T4_4.l T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix19
  | decide +kernel

theorem ok_root_2_4_0_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_2.l.v).add T4_4.r.v).add T5_0.l.v) T1_3.l T2_11.l T3_2.l T4_4.r T5_0.l suffix19 = some suffix20 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_2.l.v).add T4_4.r.v).add T5_0.l.v) T1_3.l T2_11.l T3_2.l T4_4.r T5_0.l ([2422390692438350314] ++ tail) = some tail from by
      intro tail
      rfl) suffix20
  | decide +kernel

theorem ok_root_2_4_0_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_2.l.v).add T4_4.r.v).add T5_0.r.v) T1_3.l T2_11.l T3_2.l T4_4.r T5_0.r suffix20 = some suffix20 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_2.l.v).add T4_4.r.v).add T5_0.r.v) T1_3.l T2_11.l T3_2.l T4_4.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix20
  | decide +kernel

theorem ok_root_2_4_0_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_2.r.v).add T4_4.l.v).add T5_0.l.v) T1_3.l T2_11.l T3_2.r T4_4.l T5_0.l suffix20 = some suffix107 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_2.r.v).add T4_4.l.v).add T5_0.l.v) T1_3.l T2_11.l T3_2.r T4_4.l T5_0.l ([0, 969355837364436070, 0, 13, 13, 13, 13, 1452344906428840650, 13, 386187917380295982, 6592197772770734, 178028522693139894, 791036766122417510, 13, 13, 13, 13, 5, 13, 13, 5, 2505650657197898902, 1702369015593732970, 2350887645116710142, 0, 806223497101675638, 1113391860862680318, 1855782111845616114, 2072953249770158858, 17, 17, 17, 2576066990990666066, 5321094354447838, 5871150442012430, 212144170575134174, 618501677150010998, 17, 17, 17, 1378109507981634654, 13, 13, 13, 13, 17, 17, 17, 2828401302228055770, 302831890044599266, 753803034668047346, 1077657733710592458, 1371007340953737842, 17, 17, 1657332960352012434, 1666630928665360826, 0, 1452036949060623686, 2299056820221713394, 17, 2019015341354523998, 2837522849542675290, 2992030526182792270, 1236400402103016878, 17, 1198370915801448326, 1740345974636682750, 13, 13, 5, 2910336908116973562, 13, 5, 1226104791491419106, 1874733174488046186, 5, 114652672686292502, 806152991027395990, 2000283924453924390, 13, 2125874944910440826, 2738628376851470154, 3297514285709662410, 5, 1766281857923553578, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix107
  | decide +kernel

theorem ok_root_2_4_0_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_2.r.v).add T4_4.l.v).add T5_0.r.v) T1_3.l T2_11.l T3_2.r T4_4.l T5_0.r suffix107 = some suffix109 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_2.r.v).add T4_4.l.v).add T5_0.r.v) T1_3.l T2_11.l T3_2.r T4_4.l T5_0.r ([0, 3644458212251409566] ++ tail) = some tail from by
      intro tail
      rfl) suffix109
  | decide +kernel

theorem ok_root_2_4_0_b6_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.r.l.v).add T5_0.l.l.v) T1_3.l.l T2_11.l.l T3_2.r.l T4_4.r.l T5_0.l.l suffix110 = some suffix137 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.r.l.v).add T5_0.l.l.v) T1_3.l.l T2_11.l.l T3_2.r.l T4_4.r.l T5_0.l.l ([0, 13, 2913071726114924370, 663, 2723503483260303762, 3520481634796520866, 3327020132937615194, 1210887625196444594, 1625262470597712834, 2310055792315144514, 2445110789829712370, 663, 1669744493617748998, 663, 2787006198229490050, 13, 13, 13, 13, 13, 13, 13, 13, 1714310132013209690, 13, 2741698211411457418, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix137
  | decide +kernel

theorem ok_root_2_4_0_b6_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.r.l.v).add T5_0.l.r.v) T1_3.l.l T2_11.l.l T3_2.r.l T4_4.r.l T5_0.l.r suffix137 = some suffix138 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.r.l.v).add T5_0.l.r.v) T1_3.l.l T2_11.l.l T3_2.r.l T4_4.r.l T5_0.l.r ([3397917536157825938] ++ tail) = some tail from by
      intro tail
      rfl) suffix138
  | decide +kernel

theorem ok_root_2_4_0_b6_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.r.r.v).add T5_0.l.l.v) T1_3.l.l T2_11.l.l T3_2.r.l T4_4.r.r T5_0.l.l suffix138 = some suffix150 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.r.r.v).add T5_0.l.l.v) T1_3.l.l T2_11.l.l T3_2.r.l T4_4.r.r T5_0.l.l ([0, 3862895321195234418, 3030402377146550090, 3592974004078945738, 3381366325523990378, 3935264712679031970, 13, 13, 4044038947091960270, 3710675473995560154, 4359149298706833718, 3980714851173307374] ++ tail) = some tail from by
      intro tail
      rfl) suffix150
  | decide +kernel

theorem ok_root_2_4_0_b6_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.r.r.v).add T5_0.l.r.v) T1_3.l.l T2_11.l.l T3_2.r.l T4_4.r.r T5_0.l.r suffix150 = some suffix151 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.r.r.v).add T5_0.l.r.v) T1_3.l.l T2_11.l.l T3_2.r.l T4_4.r.r T5_0.l.r ([3610192678292072674] ++ tail) = some tail from by
      intro tail
      rfl) suffix151
  | decide +kernel

theorem ok_root_2_4_0_b6_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.r.l.v).add T5_0.l.l.v) T1_3.l.l T2_11.l.l T3_2.r.r T4_4.r.l T5_0.l.l suffix151 = some suffix184 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.r.l.v).add T5_0.l.l.v) T1_3.l.l T2_11.l.l T3_2.r.r T4_4.r.l T5_0.l.l ([0, 663, 663, 663, 4195300170425460106, 663, 663, 4607330511028683390, 4608069562496582706, 663, 663, 663, 663, 663, 663, 663, 663, 13, 13, 4330013126630170718, 13, 3634413273125511910, 3860015887311537110, 4508735856472801286, 4608329868195135862, 663, 2218018399131277394, 663, 663, 2409606119666304518, 2756704348054050514, 975, 663] ++ tail) = some tail from by
      intro tail
      rfl) suffix184
  | decide +kernel

theorem ok_root_2_4_0_b6_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.r.l.v).add T5_0.l.r.v) T1_3.l.l T2_11.l.l T3_2.r.r T4_4.r.l T5_0.l.r suffix184 = some suffix214 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.r.l.v).add T5_0.l.r.v) T1_3.l.l T2_11.l.l T3_2.r.r T4_4.r.l T5_0.l.r ([0, 3389429143073855922, 3236842844971162170, 3763455725801801570, 4472654968348788826, 4068900674472524242, 4608927309659678162, 4204430046830897018, 2209635334612851822, 2408285929832717358, 3335948167354595778, 3192145012947671634, 667, 2848600909175332086, 663, 3907412442468809226, 13, 13, 3824879893062645130, 13, 4609042479928251182, 4609799012009530570, 2371624175996508450, 5, 3236763973139306298, 3155958380930013274, 2829716308864538698, 2803556246618118434, 663, 3763218859327231794] ++ tail) = some tail from by
      intro tail
      rfl) suffix214
  | decide +kernel

theorem ok_root_2_4_0_b6_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.r.r.v).add T5_0.l.l.v) T1_3.l.l T2_11.l.l T3_2.r.r T4_4.r.r T5_0.l.l suffix214 = some suffix244 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.r.r.v).add T5_0.l.l.v) T1_3.l.l T2_11.l.l T3_2.r.r T4_4.r.r T5_0.l.l ([0, 4609613069942096454, 4321787348135117930, 21, 4608477954021646862, 4608944275259401062, 21, 21, 663, 4159859994379535834, 4610131455272911534, 21, 695, 663, 4609066785330512478, 21, 4519735249191182342, 4610220855083090294, 4536684853095292934, 4609094470747431214, 21, 21, 4510939431188905990, 4610586245104865790, 4610334539025891350, 4610664546612552134, 975, 4609041793216414102, 4600271397093343238, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix244
  | decide +kernel

theorem ok_root_2_4_0_b6_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.r.r.v).add T5_0.l.r.v) T1_3.l.l T2_11.l.l T3_2.r.r T4_4.r.r T5_0.l.r suffix244 = some suffix263 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.r.r.v).add T5_0.l.r.v) T1_3.l.l T2_11.l.l T3_2.r.r T4_4.r.r T5_0.l.r ([0, 21, 9, 3754826256035948426, 9, 4609568762907960858, 4132785345179109306, 21, 9, 21, 21, 21, 4259639545022321858, 3881451233474721466, 21, 4609657682302825302, 4610335092496594178, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix263
  | decide +kernel

theorem ok_root_2_4_0_b6_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.r.l.v).add T5_0.l.l.v) T1_3.l.l T2_11.l.r T3_2.r.l T4_4.r.l T5_0.l.l suffix263 = some suffix289 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.r.l.v).add T5_0.l.l.v) T1_3.l.l T2_11.l.r T3_2.r.l T4_4.r.l T5_0.l.l ([0, 548708586348354830, 1481578144950393738, 1805775547809143746, 124644724693802558, 863542599967841662, 663, 1868465320117672982, 71203640580251142, 918363974490135766, 5, 7383339137130014, 269014424067513982, 671, 1143183131503762806, 5, 1760273582937610498, 5, 980240633228696154, 5, 1858895515769378866, 2057150432748247322, 5, 412795636123966410, 1210284493118642714, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix289
  | decide +kernel

theorem ok_root_2_4_0_b6_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.r.l.v).add T5_0.l.r.v) T1_3.l.l T2_11.l.r T3_2.r.l T4_4.r.l T5_0.l.r suffix289 = some suffix290 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.r.l.v).add T5_0.l.r.v) T1_3.l.l T2_11.l.r T3_2.r.l T4_4.r.l T5_0.l.r ([2695785990471031810] ++ tail) = some tail from by
      intro tail
      rfl) suffix290
  | decide +kernel

theorem ok_root_2_4_0_b6_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.r.r.v).add T5_0.l.l.v) T1_3.l.l T2_11.l.r T3_2.r.l T4_4.r.r T5_0.l.l suffix290 = some suffix321 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.r.r.v).add T5_0.l.l.v) T1_3.l.l T2_11.l.r T3_2.r.l T4_4.r.r T5_0.l.l ([0, 2607503868363929850, 2652434242801818050, 3228727439841781554, 671, 2994470182531561810, 3773425233954366938, 3521206139944765290, 2022114944665041618, 2175237340426058594, 2976877609973790882, 2940752098847586682, 671, 2328359598848785410, 3539704014332577714, 3309915034839046418, 2580482842467243794, 2625413139495131194, 17, 3012520672556487994, 2940410078420801322, 4062245966420906638, 3819007554361849090, 2048793903590545594, 5, 17, 17, 2192601228788111338, 2291680317242611962, 3409223793372189954, 3283105419957901042] ++ tail) = some tail from by
      intro tail
      rfl) suffix321
  | decide +kernel

theorem ok_root_2_4_0_b6_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.r.r.v).add T5_0.l.r.v) T1_3.l.l T2_11.l.r T3_2.r.l T4_4.r.r T5_0.l.r suffix321 = some suffix322 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.r.r.v).add T5_0.l.r.v) T1_3.l.l T2_11.l.r T3_2.r.l T4_4.r.r T5_0.l.r ([3844889573108751042] ++ tail) = some tail from by
      intro tail
      rfl) suffix322
  | decide +kernel

theorem ok_root_2_4_0_b6_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.r.l.v).add T5_0.l.l.v) T1_3.l.l T2_11.l.r T3_2.r.r T4_4.r.l T5_0.l.l suffix322 = some suffix355 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.r.l.v).add T5_0.l.l.v) T1_3.l.l T2_11.l.r T3_2.r.r T4_4.r.l T5_0.l.l ([0, 663, 663, 663, 663, 675, 675, 675, 663, 6274735814925878, 6873114512482166, 671, 671, 184821844427869726, 5249914255630334, 671, 671, 834982289027897882, 1335453206423018114, 975, 663, 1378206583821908162, 1387768391791581778, 675, 663, 15555469045144654, 664530953825164294, 671, 671, 554715899816196906, 338917423992282318, 675, 675] ++ tail) = some tail from by
      intro tail
      rfl) suffix355
  | decide +kernel

theorem ok_root_2_4_0_b6_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.r.l.v).add T5_0.l.r.v) T1_3.l.l T2_11.l.r T3_2.r.r T4_4.r.l T5_0.l.r suffix355 = some suffix381 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.r.l.v).add T5_0.l.r.v) T1_3.l.l T2_11.l.r T3_2.r.r T4_4.r.l T5_0.l.r ([0, 1227894184862555646, 2363394871475051718, 2498810530119031942, 667, 1650801309432946318, 663, 2957390338823560606, 502840784639237894, 1435529855960620598, 1778084816407764358, 375552312867160062, 1, 667, 1786427713465098006, 1669115136285088426, 2399041288583256378, 5, 1758175793554397858, 2002029570592611002, 663, 2776956534784006490, 1759494717092928170, 961258278732438598, 979, 2029385127733238498] ++ tail) = some tail from by
      intro tail
      rfl) suffix381
  | decide +kernel

theorem ok_root_2_4_0_b6_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.r.r.v).add T5_0.l.l.v) T1_3.l.l T2_11.l.r T3_2.r.r T4_4.r.r T5_0.l.l suffix381 = some suffix414 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.r.r.v).add T5_0.l.l.v) T1_3.l.l T2_11.l.r T3_2.r.r T4_4.r.r T5_0.l.l ([0, 671, 663, 4610333430429950926, 4241350728168990218, 675, 663, 679, 679, 671, 671, 671, 671, 671, 671, 679, 679, 695, 663, 4610611607499882614, 4611069214152356494, 975, 663, 695, 695, 671, 671, 695, 695, 975, 975, 679, 679] ++ tail) = some tail from by
      intro tail
      rfl) suffix414
  | decide +kernel

theorem ok_root_2_4_0_b6_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.r.r.v).add T5_0.l.r.v) T1_3.l.l T2_11.l.r T3_2.r.r T4_4.r.r T5_0.l.r suffix414 = some suffix447 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.r.r.v).add T5_0.l.r.v) T1_3.l.l T2_11.l.r T3_2.r.r T4_4.r.r T5_0.l.r ([0, 3444434071974623666, 3264457178287356490, 3836158823359776674, 9, 663, 3907895497440827922, 4610087062364694122, 21, 2787401004683894030, 2778508180341136598, 3665373657901836674, 3435760583088921138, 667, 3390487100968148558, 679, 4043332643965815298, 3372359724023420738, 3237392300732586098, 4277996346914796810, 3908701061506266850, 663, 3871841356590618458, 4610176028920325038, 21, 2588565937359690042, 5, 3692598588510050090, 3467436147670521986, 979, 2921484739632175482, 979, 4187624948396726122] ++ tail) = some tail from by
      intro tail
      rfl) suffix447
  | decide +kernel

theorem ok_root_2_4_0_b6_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.r.l.v).add T5_0.l.l.v) T1_3.l.r T2_11.l.l T3_2.r.l T4_4.r.l T5_0.l.l suffix447 = some suffix448 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.r.l.v).add T5_0.l.l.v) T1_3.l.r T2_11.l.l T3_2.r.l T4_4.r.l T5_0.l.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix448
  | decide +kernel

theorem ok_root_2_4_0_b6_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.r.l.v).add T5_0.l.r.v) T1_3.l.r T2_11.l.l T3_2.r.l T4_4.r.l T5_0.l.r suffix448 = some suffix449 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.r.l.v).add T5_0.l.r.v) T1_3.l.r T2_11.l.l T3_2.r.l T4_4.r.l T5_0.l.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix449
  | decide +kernel

theorem ok_root_2_4_0_b6_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.r.r.v).add T5_0.l.l.v) T1_3.l.r T2_11.l.l T3_2.r.l T4_4.r.r T5_0.l.l suffix449 = some suffix450 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.r.r.v).add T5_0.l.l.v) T1_3.l.r T2_11.l.l T3_2.r.l T4_4.r.r T5_0.l.l ([3916939802188018070] ++ tail) = some tail from by
      intro tail
      rfl) suffix450
  | decide +kernel

theorem ok_root_2_4_0_b6_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.r.r.v).add T5_0.l.r.v) T1_3.l.r T2_11.l.l T3_2.r.l T4_4.r.r T5_0.l.r suffix450 = some suffix450 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.r.r.v).add T5_0.l.r.v) T1_3.l.r T2_11.l.l T3_2.r.l T4_4.r.r T5_0.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix450
  | decide +kernel

theorem ok_root_2_4_0_b6_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.r.l.v).add T5_0.l.l.v) T1_3.l.r T2_11.l.l T3_2.r.r T4_4.r.l T5_0.l.l suffix450 = some suffix451 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.r.l.v).add T5_0.l.l.v) T1_3.l.r T2_11.l.l T3_2.r.r T4_4.r.l T5_0.l.l ([3626303696105141190] ++ tail) = some tail from by
      intro tail
      rfl) suffix451
  | decide +kernel

theorem ok_root_2_4_0_b6_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.r.l.v).add T5_0.l.r.v) T1_3.l.r T2_11.l.l T3_2.r.r T4_4.r.l T5_0.l.r suffix451 = some suffix452 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.r.l.v).add T5_0.l.r.v) T1_3.l.r T2_11.l.l T3_2.r.r T4_4.r.l T5_0.l.r ([3968898075459589810] ++ tail) = some tail from by
      intro tail
      rfl) suffix452
  | decide +kernel

theorem ok_root_2_4_0_b6_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.r.r.v).add T5_0.l.l.v) T1_3.l.r T2_11.l.l T3_2.r.r T4_4.r.r T5_0.l.l suffix452 = some suffix453 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.r.r.v).add T5_0.l.l.v) T1_3.l.r T2_11.l.l T3_2.r.r T4_4.r.r T5_0.l.l ([4347868741171515398] ++ tail) = some tail from by
      intro tail
      rfl) suffix453
  | decide +kernel

theorem ok_root_2_4_0_b6_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.r.r.v).add T5_0.l.r.v) T1_3.l.r T2_11.l.l T3_2.r.r T4_4.r.r T5_0.l.r suffix453 = some suffix454 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.r.r.v).add T5_0.l.r.v) T1_3.l.r T2_11.l.l T3_2.r.r T4_4.r.r T5_0.l.r ([4609121525105431502] ++ tail) = some tail from by
      intro tail
      rfl) suffix454
  | decide +kernel

theorem ok_root_2_4_0_b6_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.r.l.v).add T5_0.l.l.v) T1_3.l.r T2_11.l.r T3_2.r.l T4_4.r.l T5_0.l.l suffix454 = some suffix455 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.r.l.v).add T5_0.l.l.v) T1_3.l.r T2_11.l.r T3_2.r.l T4_4.r.l T5_0.l.l ([2398592637213874082] ++ tail) = some tail from by
      intro tail
      rfl) suffix455
  | decide +kernel

theorem ok_root_2_4_0_b6_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.r.l.v).add T5_0.l.r.v) T1_3.l.r T2_11.l.r T3_2.r.l T4_4.r.l T5_0.l.r suffix455 = some suffix455 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.r.l.v).add T5_0.l.r.v) T1_3.l.r T2_11.l.r T3_2.r.l T4_4.r.l T5_0.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix455
  | decide +kernel

theorem ok_root_2_4_0_b6_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.r.r.v).add T5_0.l.l.v) T1_3.l.r T2_11.l.r T3_2.r.l T4_4.r.r T5_0.l.l suffix455 = some suffix456 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.r.r.v).add T5_0.l.l.v) T1_3.l.r T2_11.l.r T3_2.r.l T4_4.r.r T5_0.l.l ([3308891206922016026] ++ tail) = some tail from by
      intro tail
      rfl) suffix456
  | decide +kernel

theorem ok_root_2_4_0_b6_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.r.r.v).add T5_0.l.r.v) T1_3.l.r T2_11.l.r T3_2.r.l T4_4.r.r T5_0.l.r suffix456 = some suffix457 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.r.r.v).add T5_0.l.r.v) T1_3.l.r T2_11.l.r T3_2.r.l T4_4.r.r T5_0.l.r ([3466200366700304258] ++ tail) = some tail from by
      intro tail
      rfl) suffix457
  | decide +kernel

theorem ok_root_2_4_0_b6_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.r.l.v).add T5_0.l.l.v) T1_3.l.r T2_11.l.r T3_2.r.r T4_4.r.l T5_0.l.l suffix457 = some suffix483 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.r.l.v).add T5_0.l.l.v) T1_3.l.r T2_11.l.r T3_2.r.r T4_4.r.l T5_0.l.l ([0, 1497407086487672722, 5, 2335428469082559722, 2398707304124913290, 1748267468549535266, 1920015436154410866, 2865454844884619870, 2839022472991347866, 862522435432356218, 1614896191617636194, 5, 906476590396078298, 1163665493580585346, 1766778648821511618, 1956510082380339042, 5, 13, 5, 13, 5, 2884128950160789950, 13, 5, 2100643069178156186, 2190978737837708818] ++ tail) = some tail from by
      intro tail
      rfl) suffix483
  | decide +kernel

theorem ok_root_2_4_0_b6_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.r.l.v).add T5_0.l.r.v) T1_3.l.r T2_11.l.r T3_2.r.r T4_4.r.l T5_0.l.r suffix483 = some suffix484 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.r.l.v).add T5_0.l.r.v) T1_3.l.r T2_11.l.r T3_2.r.r T4_4.r.l T5_0.l.r ([3262368783125190698] ++ tail) = some tail from by
      intro tail
      rfl) suffix484
  | decide +kernel

theorem ok_root_2_4_0_b6_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.r.r.v).add T5_0.l.l.v) T1_3.l.r T2_11.l.r T3_2.r.r T4_4.r.r T5_0.l.l suffix484 = some suffix517 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.r.r.v).add T5_0.l.l.v) T1_3.l.r T2_11.l.r T3_2.r.r T4_4.r.r T5_0.l.l ([0, 3407812979775770958, 3218775877919708186, 4016070980702744582, 4286757943895920822, 3798350285085962246, 4086959442573136022, 4060094975903670278, 4420699978692644870, 2534035058134619306, 2534149252305655402, 3701061028579119350, 3435348504157885414, 3172306292307923238, 2965659377387705474, 3970067075976515590, 4330804157591064662, 13, 13, 13, 13, 3510542293264764934, 13, 1, 3970437022489284614, 2561047911454479358, 5, 3318052870741299518, 3182922762528232302, 2965659652815065462, 2866782564469707734, 3592011363096481798, 3682312337261334758] ++ tail) = some tail from by
      intro tail
      rfl) suffix517
  | decide +kernel

theorem ok_root_2_4_0_b6_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.r.r.v).add T5_0.l.r.v) T1_3.l.r T2_11.l.r T3_2.r.r T4_4.r.r T5_0.l.r suffix517 = some suffix534 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.r.r.v).add T5_0.l.r.v) T1_3.l.r T2_11.l.r T3_2.r.r T4_4.r.r T5_0.l.r ([0, 3110812425721484762, 3926460971232531350, 3673085303754593246, 3434719729476965834, 4610308859972800790, 21, 5, 3264237994659288514, 2848935016270927458, 5, 3844679082537128894, 3556650870168884674, 13, 13, 5, 3452751729383183182] ++ tail) = some tail from by
      intro tail
      rfl) suffix534
  | decide +kernel

theorem ok_root_2_4_0_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_2.r.v).add T4_4.r.v).add T5_0.l.v) T1_3.l T2_11.l T3_2.r T4_4.r T5_0.l suffix109 = some suffix534 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_3.l T2_11.l T3_2.r T4_4.r T5_0.l suffix110 = some suffix534
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix447)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix263)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix151)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix138)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix137)
            · exact ok_root_2_4_0_b6_b0
            · exact ok_root_2_4_0_b6_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix150)
            · exact ok_root_2_4_0_b6_b2
            · exact ok_root_2_4_0_b6_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix214)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix184)
            · exact ok_root_2_4_0_b6_b4
            · exact ok_root_2_4_0_b6_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix244)
            · exact ok_root_2_4_0_b6_b6
            · exact ok_root_2_4_0_b6_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix322)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix290)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix289)
            · exact ok_root_2_4_0_b6_b8
            · exact ok_root_2_4_0_b6_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix321)
            · exact ok_root_2_4_0_b6_b10
            · exact ok_root_2_4_0_b6_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix381)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix355)
            · exact ok_root_2_4_0_b6_b12
            · exact ok_root_2_4_0_b6_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix414)
            · exact ok_root_2_4_0_b6_b14
            · exact ok_root_2_4_0_b6_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix454)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix450)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix449)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix448)
            · exact ok_root_2_4_0_b6_b16
            · exact ok_root_2_4_0_b6_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix450)
            · exact ok_root_2_4_0_b6_b18
            · exact ok_root_2_4_0_b6_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix452)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix451)
            · exact ok_root_2_4_0_b6_b20
            · exact ok_root_2_4_0_b6_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix453)
            · exact ok_root_2_4_0_b6_b22
            · exact ok_root_2_4_0_b6_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix457)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix455)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix455)
            · exact ok_root_2_4_0_b6_b24
            · exact ok_root_2_4_0_b6_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix456)
            · exact ok_root_2_4_0_b6_b26
            · exact ok_root_2_4_0_b6_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix484)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix483)
            · exact ok_root_2_4_0_b6_b28
            · exact ok_root_2_4_0_b6_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix517)
            · exact ok_root_2_4_0_b6_b30
            · exact ok_root_2_4_0_b6_b31

theorem ok_root_2_4_0_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_2.r.v).add T4_4.r.v).add T5_0.r.v) T1_3.l T2_11.l T3_2.r T4_4.r T5_0.r suffix534 = some suffix541 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_2.r.v).add T4_4.r.v).add T5_0.r.v) T1_3.l T2_11.l T3_2.r T4_4.r T5_0.r ([0, 4590456059889458222, 4537195102083078618, 3645297427512040486, 4609524722898705218, 3897385271859091586, 3960989249364301850] ++ tail) = some tail from by
      intro tail
      rfl) suffix541
  | decide +kernel

theorem ok_root_2_4_0_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_2.l.v).add T4_4.l.v).add T5_0.l.v) T1_3.l T2_11.r T3_2.l T4_4.l T5_0.l suffix541 = some suffix541 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_2.l.v).add T4_4.l.v).add T5_0.l.v) T1_3.l T2_11.r T3_2.l T4_4.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix541
  | decide +kernel

theorem ok_root_2_4_0_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_2.l.v).add T4_4.l.v).add T5_0.r.v) T1_3.l T2_11.r T3_2.l T4_4.l T5_0.r suffix541 = some suffix541 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_2.l.v).add T4_4.l.v).add T5_0.r.v) T1_3.l T2_11.r T3_2.l T4_4.l T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix541
  | decide +kernel

theorem ok_root_2_4_0_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_2.l.v).add T4_4.r.v).add T5_0.l.v) T1_3.l T2_11.r T3_2.l T4_4.r T5_0.l suffix541 = some suffix543 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_2.l.v).add T4_4.r.v).add T5_0.l.v) T1_3.l T2_11.r T3_2.l T4_4.r T5_0.l ([0, 2589233482467121930] ++ tail) = some tail from by
      intro tail
      rfl) suffix543
  | decide +kernel

theorem ok_root_2_4_0_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_2.l.v).add T4_4.r.v).add T5_0.r.v) T1_3.l T2_11.r T3_2.l T4_4.r T5_0.r suffix543 = some suffix543 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_2.l.v).add T4_4.r.v).add T5_0.r.v) T1_3.l T2_11.r T3_2.l T4_4.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix543
  | decide +kernel

theorem ok_root_2_4_0_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_2.r.v).add T4_4.l.v).add T5_0.l.v) T1_3.l T2_11.r T3_2.r T4_4.l T5_0.l suffix543 = some suffix544 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_2.r.v).add T4_4.l.v).add T5_0.l.v) T1_3.l T2_11.r T3_2.r T4_4.l T5_0.l ([754004717822024998] ++ tail) = some tail from by
      intro tail
      rfl) suffix544
  | decide +kernel

theorem ok_root_2_4_0_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_2.r.v).add T4_4.l.v).add T5_0.r.v) T1_3.l T2_11.r T3_2.r T4_4.l T5_0.r suffix544 = some suffix544 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_2.r.v).add T4_4.l.v).add T5_0.r.v) T1_3.l T2_11.r T3_2.r T4_4.l T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix544
  | decide +kernel

theorem ok_root_2_4_0_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_2.r.v).add T4_4.r.v).add T5_0.l.v) T1_3.l T2_11.r T3_2.r T4_4.r T5_0.l suffix544 = some suffix740 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_2.r.v).add T4_4.r.v).add T5_0.l.v) T1_3.l T2_11.r T3_2.r T4_4.r T5_0.l ([0, 0, 548848658477489574, 7286260251606494, 16966377407520574, 656635810740706910, 7690588464054030, 764339946109541226, 0, 1490681229853334654, 5, 2598575044133722658, 2625596744817621706, 671, 1661518708125736286, 671, 2895812344494390042, 1220139556842511670, 2283322864470096786, 5, 855057321405980374, 1264929047922613798, 2400415785022700694, 2436444942520949998, 5, 17, 5, 1633943490100468154, 5, 2733454850833520498, 2697329313744689338, 5, 1282486574344313586, 2237741958141319490, 5, 3344962828481076026, 0, 6503133619465718, 6925517601717942, 6687636832591726, 268556336294420478, 5416507590381110, 5913666898702070, 446408107491012222, 420130062483816446, 6740190178377494, 34280980370186238, 95593443586756382, 105194627775029246, 6706049591950502, 5, 421318741750455274, 917040035293830106, 32707107963640982, 6107950053891446, 735259681941658394, 636682215039704214, 7004932238490926, 5, 303204156855565430, 51398745413131782, 0, 809436934685335334, 727289836176089086, 998271202122285054, 1, 1132755339192572990, 5, 0, 671, 671, 671, 671, 671, 671, 679, 671, 671, 998604818178260990, 711, 671, 1834355256235851642, 1159220764810981374, 679, 671, 671, 671, 711, 671, 983, 671, 679, 671, 983, 1372184630085557130, 711, 671, 1199516835998513882, 1200080086104022078, 983, 671, 0, 1904396128099507822, 2102704148116938182, 3364186293155478654, 3184033786820312206, 671, 2219313472582197166, 671, 3827695916719488414, 1345720904792940342, 2679559710834695846, 2661554469019328014, 1344704381287170046, 1516518731956740094, 671, 2967437749419892734, 2011986219252062874, 2949231679769680154, 5, 671, 2227859814061447922, 671, 3264158035102144898, 2435601214293940850, 1506861498914315294, 671, 2615472374585236210, 2723874162916465562, 745567199615262558, 0, 529499892663050238, 773178417809178622, 2029979947040874470, 2084468134735151102, 771374296702971742, 826068776164261886, 2366360137420025354, 2272109999873552270, 13, 1822863524125442046, 13, 13, 754865768864160902, 5, 2281826521960160226, 2011967888918846242, 843890614722018358, 736253116197903758, 2254105270521715390, 2461328267920022834, 1687365239483407314, 5, 1686335547750554586, 1659789290726497542, 3520056787900308494, 5, 2966573015254439730, 2208807701394233426, 5, 0, 1894453259129591570, 5, 2903721206865728578, 2804668351408772650, 2100616225917769050, 2173087089485158186, 3645887227398983838, 3290393041180824626, 1462045907728996546, 2345111863668250258, 5, 1398159919462488090, 1605668501974948106, 2659563334017225914, 983, 5, 2768477110707164086, 5, 2263150578391585890, 5, 3182245473184387374, 3020221318973887398, 5, 1740759186649650826, 2569702872568566790, 5, 0, 5, 2227446832168966202, 3083473683990189626, 5, 2524947950929451010, 5, 1921134769450523102, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix740
  | decide +kernel

theorem ok_root_2_4_0_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_2.r.v).add T4_4.r.v).add T5_0.r.v) T1_3.l T2_11.r T3_2.r T4_4.r T5_0.r suffix740 = some suffix742 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_2.r.v).add T4_4.r.v).add T5_0.r.v) T1_3.l T2_11.r T3_2.r T4_4.r T5_0.r ([0, 4051306449966472106] ++ tail) = some tail from by
      intro tail
      rfl) suffix742
  | decide +kernel

theorem ok_root_2_4_0_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_2.l.v).add T4_4.l.v).add T5_0.l.v) T1_3.r T2_11.l T3_2.l T4_4.l T5_0.l suffix742 = some suffix742 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_2.l.v).add T4_4.l.v).add T5_0.l.v) T1_3.r T2_11.l T3_2.l T4_4.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix742
  | decide +kernel

theorem ok_root_2_4_0_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_2.l.v).add T4_4.l.v).add T5_0.r.v) T1_3.r T2_11.l T3_2.l T4_4.l T5_0.r suffix742 = some suffix742 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_2.l.v).add T4_4.l.v).add T5_0.r.v) T1_3.r T2_11.l T3_2.l T4_4.l T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix742
  | decide +kernel

theorem ok_root_2_4_0_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_2.l.v).add T4_4.r.v).add T5_0.l.v) T1_3.r T2_11.l T3_2.l T4_4.r T5_0.l suffix742 = some suffix742 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_2.l.v).add T4_4.r.v).add T5_0.l.v) T1_3.r T2_11.l T3_2.l T4_4.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix742
  | decide +kernel

theorem ok_root_2_4_0_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_2.l.v).add T4_4.r.v).add T5_0.r.v) T1_3.r T2_11.l T3_2.l T4_4.r T5_0.r suffix742 = some suffix742 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_2.l.v).add T4_4.r.v).add T5_0.r.v) T1_3.r T2_11.l T3_2.l T4_4.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix742
  | decide +kernel

theorem ok_root_2_4_0_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_2.r.v).add T4_4.l.v).add T5_0.l.v) T1_3.r T2_11.l T3_2.r T4_4.l T5_0.l suffix742 = some suffix743 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_2.r.v).add T4_4.l.v).add T5_0.l.v) T1_3.r T2_11.l T3_2.r T4_4.l T5_0.l ([3307431017723205402] ++ tail) = some tail from by
      intro tail
      rfl) suffix743
  | decide +kernel

theorem ok_root_2_4_0_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_2.r.v).add T4_4.l.v).add T5_0.r.v) T1_3.r T2_11.l T3_2.r T4_4.l T5_0.r suffix743 = some suffix743 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_2.r.v).add T4_4.l.v).add T5_0.r.v) T1_3.r T2_11.l T3_2.r T4_4.l T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix743
  | decide +kernel

theorem ok_root_2_4_0_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_2.r.v).add T4_4.r.v).add T5_0.l.v) T1_3.r T2_11.l T3_2.r T4_4.r T5_0.l suffix743 = some suffix749 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_2.r.v).add T4_4.r.v).add T5_0.l.v) T1_3.r T2_11.l T3_2.r T4_4.r T5_0.l ([0, 13, 13, 3118526472210355282, 3772014447799832926, 3708849492846449826] ++ tail) = some tail from by
      intro tail
      rfl) suffix749
  | decide +kernel

theorem ok_root_2_4_0_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_2.r.v).add T4_4.r.v).add T5_0.r.v) T1_3.r T2_11.l T3_2.r T4_4.r T5_0.r suffix749 = some suffix750 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_2.r.v).add T4_4.r.v).add T5_0.r.v) T1_3.r T2_11.l T3_2.r T4_4.r T5_0.r ([4050744145138948106] ++ tail) = some tail from by
      intro tail
      rfl) suffix750
  | decide +kernel

theorem ok_root_2_4_0_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_2.l.v).add T4_4.l.v).add T5_0.l.v) T1_3.r T2_11.r T3_2.l T4_4.l T5_0.l suffix750 = some suffix750 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_2.l.v).add T4_4.l.v).add T5_0.l.v) T1_3.r T2_11.r T3_2.l T4_4.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix750
  | decide +kernel

theorem ok_root_2_4_0_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_2.l.v).add T4_4.l.v).add T5_0.r.v) T1_3.r T2_11.r T3_2.l T4_4.l T5_0.r suffix750 = some suffix750 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_2.l.v).add T4_4.l.v).add T5_0.r.v) T1_3.r T2_11.r T3_2.l T4_4.l T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix750
  | decide +kernel

theorem ok_root_2_4_0_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_2.l.v).add T4_4.r.v).add T5_0.l.v) T1_3.r T2_11.r T3_2.l T4_4.r T5_0.l suffix750 = some suffix750 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_2.l.v).add T4_4.r.v).add T5_0.l.v) T1_3.r T2_11.r T3_2.l T4_4.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix750
  | decide +kernel

theorem ok_root_2_4_0_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_2.l.v).add T4_4.r.v).add T5_0.r.v) T1_3.r T2_11.r T3_2.l T4_4.r T5_0.r suffix750 = some suffix750 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_2.l.v).add T4_4.r.v).add T5_0.r.v) T1_3.r T2_11.r T3_2.l T4_4.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix750
  | decide +kernel

theorem ok_root_2_4_0_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_2.r.v).add T4_4.l.v).add T5_0.l.v) T1_3.r T2_11.r T3_2.r T4_4.l T5_0.l suffix750 = some suffix750 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_2.r.v).add T4_4.l.v).add T5_0.l.v) T1_3.r T2_11.r T3_2.r T4_4.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix750
  | decide +kernel

theorem ok_root_2_4_0_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_2.r.v).add T4_4.l.v).add T5_0.r.v) T1_3.r T2_11.r T3_2.r T4_4.l T5_0.r suffix750 = some suffix750 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_2.r.v).add T4_4.l.v).add T5_0.r.v) T1_3.r T2_11.r T3_2.r T4_4.l T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix750
  | decide +kernel

theorem ok_root_2_4_0_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_2.r.v).add T4_4.r.v).add T5_0.l.v) T1_3.r T2_11.r T3_2.r T4_4.r T5_0.l suffix750 = some suffix753 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_2.r.v).add T4_4.r.v).add T5_0.l.v) T1_3.r T2_11.r T3_2.r T4_4.r T5_0.l ([0, 3398285579354379274, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix753
  | decide +kernel

theorem ok_root_2_4_0_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_2.r.v).add T4_4.r.v).add T5_0.r.v) T1_3.r T2_11.r T3_2.r T4_4.r T5_0.r suffix753 = some suffix753 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_2.r.v).add T4_4.r.v).add T5_0.r.v) T1_3.r T2_11.r T3_2.r T4_4.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix753
  | decide +kernel

theorem ok_root_2_4_0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_3.v).add T2_11.v).add T3_2.v).add T4_4.v).add T5_0.v) T1_3 T2_11 T3_2 T4_4 T5_0 suffix17 = some suffix753 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_3 T2_11 T3_2 T4_4 T5_0 suffix18 = some suffix753
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix742)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix541)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix20)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix19)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix19)
            · exact ok_root_2_4_0_b0
            · exact ok_root_2_4_0_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix20)
            · exact ok_root_2_4_0_b2
            · exact ok_root_2_4_0_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix109)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix107)
            · exact ok_root_2_4_0_b4
            · exact ok_root_2_4_0_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix534)
            · exact ok_root_2_4_0_b6
            · exact ok_root_2_4_0_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix543)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix541)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix541)
            · exact ok_root_2_4_0_b8
            · exact ok_root_2_4_0_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix543)
            · exact ok_root_2_4_0_b10
            · exact ok_root_2_4_0_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix544)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix544)
            · exact ok_root_2_4_0_b12
            · exact ok_root_2_4_0_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix740)
            · exact ok_root_2_4_0_b14
            · exact ok_root_2_4_0_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix750)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix742)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix742)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix742)
            · exact ok_root_2_4_0_b16
            · exact ok_root_2_4_0_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix742)
            · exact ok_root_2_4_0_b18
            · exact ok_root_2_4_0_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix743)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix743)
            · exact ok_root_2_4_0_b20
            · exact ok_root_2_4_0_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix749)
            · exact ok_root_2_4_0_b22
            · exact ok_root_2_4_0_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix750)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix750)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix750)
            · exact ok_root_2_4_0_b24
            · exact ok_root_2_4_0_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix750)
            · exact ok_root_2_4_0_b26
            · exact ok_root_2_4_0_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix750)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix750)
            · exact ok_root_2_4_0_b28
            · exact ok_root_2_4_0_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix753)
            · exact ok_root_2_4_0_b30
            · exact ok_root_2_4_0_b31


end MUB6Joint.Seed0Native.Slab03_11
