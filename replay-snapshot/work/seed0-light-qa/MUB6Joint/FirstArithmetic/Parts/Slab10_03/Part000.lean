import MUB6Joint.FirstArithmetic.Parts.Slab10_03.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab10_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_10.v).add T2_3.v).add v.v) T1_10 T2_3 v L4 L5

noncomputable def run_root_0 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_10.v).add T2_3.v).add T3_0.v).add v.v) T1_10 T2_3 T3_0 v L5

theorem ok_root_0_0 : run_root_0 T4_0 suffix0 = some suffix0 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix0
  | decide +kernel

theorem ok_root_0_1 : run_root_0 T4_1 suffix0 = some suffix0 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix0
  | decide +kernel

theorem ok_root_0_2 : run_root_0 T4_2 suffix0 = some suffix0 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix0
  | decide +kernel

theorem ok_root_0_3 : run_root_0 T4_3 suffix0 = some suffix0 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix0
  | decide +kernel

theorem ok_root_0_4 : run_root_0 T4_4 suffix0 = some suffix12 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_4 ([0, 13, 13, 0, 13, 13, 2011956751936932522, 13, 13, 13, 3465748618535864650, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix12
  | decide +kernel

noncomputable def run_root_0_5 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_10.v).add T2_3.v).add T3_0.v).add T4_5.v).add v.v) T1_10 T2_3 T3_0 T4_5 v

theorem ok_root_0_5_0 : run_root_0_5 T5_0 suffix12 = some suffix12 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_5 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12
  | decide +kernel

theorem ok_root_0_5_1 : run_root_0_5 T5_1 suffix12 = some suffix12 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_5 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12
  | decide +kernel

theorem ok_root_0_5_2 : run_root_0_5 T5_2 suffix12 = some suffix12 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_5 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12
  | decide +kernel

theorem ok_root_0_5_3 : run_root_0_5 T5_3 suffix12 = some suffix13 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_5 T5_3 ([1604268132997778834] ++ tail) = some tail from by
      intro tail
      rfl) suffix13
  | decide +kernel

theorem ok_root_0_5_4 : run_root_0_5 T5_4 suffix13 = some suffix100 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_5 T5_4 ([0, 0, 13, 350757411676859486, 13, 8088642440187022, 13, 738040591217093870, 13, 8299448133742014, 7811102056172990, 0, 21, 8168550222302194, 7768319576304554, 0, 21, 21, 13, 21, 21, 21, 0, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 7030280462494362, 0, 13, 1192895357370637686, 13, 143644605123972886, 13, 1237368403842378998, 13, 386183676198104678, 13, 1741806746295016774, 971664821652196982, 1583180135501142698, 0, 8000878759505422, 7600407721135694, 21, 88911010673995774, 0, 7922491248241822, 7931759795825602, 21, 21, 7583747374967950, 7619464272448394, 21, 21, 8142290552815070, 7768276450119126, 7768955012725910, 7434368198503766, 7470007845268598, 0, 13, 1831276206613474510, 13, 0, 214713360813284942, 574235348820053718, 0, 7055887606590646, 7162084841876330, 21, 21, 7222691410447926, 7285101454093462, 6915218627972558, 7003763623144598, 267393307953155742, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix100
  | decide +kernel

theorem ok_root_0_5_5_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_0.l.v).add T4_5.l.v).add T5_5.l.v) T1_10.l T2_3.l T3_0.l T4_5.l T5_5.l suffix101 = some suffix246 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_0.l.v).add T4_5.l.v).add T5_5.l.v) T1_10.l T2_3.l T3_0.l T4_5.l T5_5.l ([0, 13, 13, 1625021019013663138, 2543693769931147026, 13, 13, 746889460370631482, 1913225006270408834, 13, 13, 13, 13, 13, 13, 935411724329519730, 13, 13, 13, 2003279407062805090, 2849876971731167282, 13, 13, 0, 13, 13, 7882574404848926, 8625075717455222, 13, 13, 7653927341649214, 8132700289699270, 13, 13, 13, 13, 13, 13, 7284362778946838, 7494777756790118, 13, 13, 8168318511595054, 270211922576875238, 13, 13, 7886903471877678, 8616167426842550, 13, 13, 7697620362489310, 53317526407290566, 13, 13, 7486548305448438, 7855091043749678, 0, 13, 13, 1571751973845305882, 17, 13, 13, 1107590846457908218, 3156816636441421682, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 2022112090638809946, 17, 13, 13, 1589678316197137734, 3512759336186890562, 13, 13, 13, 13, 13, 13, 2555, 13, 13, 13, 2128804052763109802, 3047476803680593690, 13, 13, 0, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 0, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix246
  | decide +kernel

theorem ok_root_0_5_5_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_0.l.v).add T4_5.l.v).add T5_5.r.v) T1_10.l T2_3.l T3_0.l T4_5.l T5_5.r suffix246 = some suffix261 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_0.l.v).add T4_5.l.v).add T5_5.r.v) T1_10.l T2_3.l T3_0.l T4_5.l T5_5.r ([0, 13, 3381486445505315822, 13, 2904113680736732522, 13, 13, 3584060467571533234, 13, 3183240100350060306, 4187868271873926038, 13, 3844719490430755874, 13, 3389776762910680578] ++ tail) = some tail from by
      intro tail
      rfl) suffix261
  | decide +kernel

theorem ok_root_0_5_5_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_0.l.v).add T4_5.r.v).add T5_5.l.v) T1_10.l T2_3.l T3_0.l T4_5.r T5_5.l suffix261 = some suffix371 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_0.l.v).add T4_5.r.v).add T5_5.l.v) T1_10.l T2_3.l T3_0.l T4_5.r T5_5.l ([0, 810644204623554458, 2157220544227295990, 8687111907166594, 1193450309609817338, 8617821115582282, 1008804189504618942, 8088986574719050, 1116642405482528910, 1265507680911923474, 2589565953600599306, 0, 7984373618801586, 8661526920002226, 17, 7777622332427258, 8239271220575090, 21, 8363077897230810, 8045663263660578, 8248789304014922, 21, 7733332940311314, 21, 7940736810043762, 8221807941819534, 144103664003324934, 17, 7966678135495870, 8599782067567822, 8063856031783866, 17, 7821482789862462, 8397360879672210, 8530212673550714, 7627908463144078, 8001476254280782, 7769092569160578, 8160578938591866, 0, 17, 17, 17, 17, 17, 17, 17, 17, 657478485636175250, 2922613415389822982, 603480721960948542, 1, 8722305389045834, 2535523212765274398, 8899760317298010, 17, 17, 17, 17, 17, 17, 17, 17, 17, 1202457968793614290, 3301135531291837030, 1008804533335389530, 17, 2555, 2555, 423336349857625914, 17, 8978332163700914, 1418631592130151442, 1318891144139032474, 3075795826343518358, 0, 7205413042588346, 7505218788337922, 106733188592855762, 7284749342592102, 7416364597267442, 7681071870274050, 141864543606278994, 0, 1070433122926822658, 2885375155966959622, 547821687033546578, 2624192048796839942, 233129574988809322, 2120001675797250054, 1006247752971871890, 2731029489503580166, 709574231324812278, 1165434994900133506, 3462314908599681030, 792139145023148886, 2687688479719448582, 2555, 2555, 188498087324390858, 2417657005324500998, 1515488878363051426, 3370936851214614534, 1096433768310826994, 3406595143207956486, 745743654162646282, 2560624166120579078, 8362691912714050, 1436329469447528454] ++ tail) = some tail from by
      intro tail
      rfl) suffix371
  | decide +kernel

theorem ok_root_0_5_5_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_0.l.v).add T4_5.r.v).add T5_5.r.v) T1_10.l T2_3.l T3_0.l T4_5.r T5_5.r suffix371 = some suffix378 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_0.l.v).add T4_5.r.v).add T5_5.r.v) T1_10.l T2_3.l T3_0.l T4_5.r T5_5.r ([0, 2670525824245424134, 3674933729384988854, 3102976670653473390, 17, 1, 3426356277967151110] ++ tail) = some tail from by
      intro tail
      rfl) suffix378
  | decide +kernel

theorem ok_root_0_5_5_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_0.r.v).add T4_5.l.v).add T5_5.l.v) T1_10.l T2_3.l T3_0.r T4_5.l T5_5.l suffix378 = some suffix458 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_0.r.v).add T4_5.l.v).add T5_5.l.v) T1_10.l T2_3.l T3_0.r T4_5.l T5_5.l ([0, 13, 13, 8114901489126438, 990171800353417722, 21, 8282172154026818, 7573710272416746, 1327128134221428938, 21, 7494493037132402, 13, 13, 35426272073051646, 0, 13, 13, 602950193446391222, 2796291171338012986, 13, 13, 8264013400477574, 2435880055204928258, 13, 13, 2555, 2696072886312130666, 13, 13, 385453599644220902, 2398597816025455066, 13, 13, 1161607652910378710, 3228821452994267866, 13, 13, 773999232207032318, 2967419271617571942, 13, 13, 2555, 2555, 13, 13, 908091058224254670, 2831136893787364146, 7794436237315358, 170833326288215590, 13, 13, 439910211959336206, 0, 13, 13, 13, 13, 13, 735898742132473006, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 1159439416795676030, 2794219692111739458, 13, 13, 13, 13, 13, 13, 13, 7222432920988974, 854012678073064502] ++ tail) = some tail from by
      intro tail
      rfl) suffix458
  | decide +kernel

theorem ok_root_0_5_5_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_0.r.v).add T4_5.l.v).add T5_5.r.v) T1_10.l T2_3.l T3_0.r T4_5.l T5_5.r suffix458 = some suffix467 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_0.r.v).add T4_5.l.v).add T5_5.r.v) T1_10.l T2_3.l T3_0.r T4_5.l T5_5.r ([0, 2381924821751854650, 1679319994174797626, 2678295982583125218, 13, 2850158445140477994, 2363796673688861018, 3074472011975743250, 2705036353199929346] ++ tail) = some tail from by
      intro tail
      rfl) suffix467
  | decide +kernel

theorem ok_root_0_5_5_b6_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_0.r.l.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_10.l.l T2_3.l.l T3_0.r.l T4_5.r.l T5_5.l.l suffix468 = some suffix469 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_0.r.l.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_10.l.l T2_3.l.l T3_0.r.l T4_5.r.l T5_5.l.l ([8027992766843434] ++ tail) = some tail from by
      intro tail
      rfl) suffix469
  | decide +kernel

theorem ok_root_0_5_5_b6_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_0.r.l.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_10.l.l T2_3.l.l T3_0.r.l T4_5.r.l T5_5.l.r suffix469 = some suffix470 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_0.r.l.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_10.l.l T2_3.l.l T3_0.r.l T4_5.r.l T5_5.l.r ([45032752166774474] ++ tail) = some tail from by
      intro tail
      rfl) suffix470
  | decide +kernel

theorem ok_root_0_5_5_b6_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_0.r.l.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_10.l.l T2_3.l.l T3_0.r.l T4_5.r.r T5_5.l.l suffix470 = some suffix471 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_0.r.l.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_10.l.l T2_3.l.l T3_0.r.l T4_5.r.r T5_5.l.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix471
  | decide +kernel

theorem ok_root_0_5_5_b6_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_0.r.l.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_10.l.l T2_3.l.l T3_0.r.l T4_5.r.r T5_5.l.r suffix471 = some suffix472 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_0.r.l.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_10.l.l T2_3.l.l T3_0.r.l T4_5.r.r T5_5.l.r ([8935012441326462] ++ tail) = some tail from by
      intro tail
      rfl) suffix472
  | decide +kernel

theorem ok_root_0_5_5_b6_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_0.r.r.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_10.l.l T2_3.l.l T3_0.r.r T4_5.r.l T5_5.l.l suffix472 = some suffix473 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_0.r.r.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_10.l.l T2_3.l.l T3_0.r.r T4_5.r.l T5_5.l.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix473
  | decide +kernel

theorem ok_root_0_5_5_b6_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_0.r.r.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_10.l.l T2_3.l.l T3_0.r.r T4_5.r.l T5_5.l.r suffix473 = some suffix474 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_0.r.r.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_10.l.l T2_3.l.l T3_0.r.r T4_5.r.l T5_5.l.r ([8160311281223786] ++ tail) = some tail from by
      intro tail
      rfl) suffix474
  | decide +kernel

theorem ok_root_0_5_5_b6_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_0.r.r.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_10.l.l T2_3.l.l T3_0.r.r T4_5.r.r T5_5.l.l suffix474 = some suffix475 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_0.r.r.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_10.l.l T2_3.l.l T3_0.r.r T4_5.r.r T5_5.l.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix475
  | decide +kernel

theorem ok_root_0_5_5_b6_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_0.r.r.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_10.l.l T2_3.l.l T3_0.r.r T4_5.r.r T5_5.l.r suffix475 = some suffix476 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_0.r.r.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_10.l.l T2_3.l.l T3_0.r.r T4_5.r.r T5_5.l.r ([8169923610584618] ++ tail) = some tail from by
      intro tail
      rfl) suffix476
  | decide +kernel

theorem ok_root_0_5_5_b6_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_0.r.l.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_10.l.l T2_3.l.r T3_0.r.l T4_5.r.l T5_5.l.l suffix476 = some suffix477 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_0.r.l.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_10.l.l T2_3.l.r T3_0.r.l T4_5.r.l T5_5.l.l ([7583773179070850] ++ tail) = some tail from by
      intro tail
      rfl) suffix477
  | decide +kernel

theorem ok_root_0_5_5_b6_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_0.r.l.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_10.l.l T2_3.l.r T3_0.r.l T4_5.r.l T5_5.l.r suffix477 = some suffix478 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_0.r.l.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_10.l.l T2_3.l.r T3_0.r.l T4_5.r.l T5_5.l.r ([8273755624494114] ++ tail) = some tail from by
      intro tail
      rfl) suffix478
  | decide +kernel

theorem ok_root_0_5_5_b6_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_0.r.l.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_10.l.l T2_3.l.r T3_0.r.l T4_5.r.r T5_5.l.l suffix478 = some suffix479 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_0.r.l.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_10.l.l T2_3.l.r T3_0.r.l T4_5.r.r T5_5.l.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix479
  | decide +kernel

theorem ok_root_0_5_5_b6_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_0.r.l.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_10.l.l T2_3.l.r T3_0.r.l T4_5.r.r T5_5.l.r suffix479 = some suffix480 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_0.r.l.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_10.l.l T2_3.l.r T3_0.r.l T4_5.r.r T5_5.l.r ([8301917640532046] ++ tail) = some tail from by
      intro tail
      rfl) suffix480
  | decide +kernel

theorem ok_root_0_5_5_b6_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_0.r.r.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_10.l.l T2_3.l.r T3_0.r.r T4_5.r.l T5_5.l.l suffix480 = some suffix481 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_0.r.r.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_10.l.l T2_3.l.r T3_0.r.r T4_5.r.l T5_5.l.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix481
  | decide +kernel

theorem ok_root_0_5_5_b6_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_0.r.r.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_10.l.l T2_3.l.r T3_0.r.r T4_5.r.l T5_5.l.r suffix481 = some suffix482 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_0.r.r.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_10.l.l T2_3.l.r T3_0.r.r T4_5.r.l T5_5.l.r ([7531365372540658] ++ tail) = some tail from by
      intro tail
      rfl) suffix482
  | decide +kernel

theorem ok_root_0_5_5_b6_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_0.r.r.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_10.l.l T2_3.l.r T3_0.r.r T4_5.r.r T5_5.l.l suffix482 = some suffix483 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_0.r.r.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_10.l.l T2_3.l.r T3_0.r.r T4_5.r.r T5_5.l.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix483
  | decide +kernel

theorem ok_root_0_5_5_b6_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_0.r.r.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_10.l.l T2_3.l.r T3_0.r.r T4_5.r.r T5_5.l.r suffix483 = some suffix484 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_0.r.r.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_10.l.l T2_3.l.r T3_0.r.r T4_5.r.r T5_5.l.r ([7637897833194570] ++ tail) = some tail from by
      intro tail
      rfl) suffix484
  | decide +kernel

theorem ok_root_0_5_5_b6_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_0.r.l.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_10.l.r T2_3.l.l T3_0.r.l T4_5.r.l T5_5.l.l suffix484 = some suffix517 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_0.r.l.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_10.l.r T2_3.l.l T3_0.r.l T4_5.r.l T5_5.l.l ([0, 21, 7922646005386210, 21, 8072720735586946, 21, 21, 21, 21, 21, 7487059280980898, 21, 7707545654651450, 21, 21, 21, 21, 21, 8212805283986702, 21, 8310172200713082, 21, 7913823819607342, 21, 8037467379788754, 21, 7706832664956094, 21, 7887805356288802, 21, 7469423843273974, 21, 7663479046941586] ++ tail) = some tail from by
      intro tail
      rfl) suffix517
  | decide +kernel

theorem ok_root_0_5_5_b6_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_0.r.l.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_10.l.r T2_3.l.l T3_0.r.l T4_5.r.l T5_5.l.r suffix517 = some suffix550 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_0.r.l.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_10.l.r T2_3.l.l T3_0.r.l T4_5.r.l T5_5.l.r ([0, 2555, 17, 17, 17, 472875041917884554, 1634803891266856866, 8512713883085170, 17, 2555, 1941047649283924782, 8327816275109770, 1436646522813595902, 2559, 2559, 8872812746523542, 1085364948217889206, 2555, 17, 17, 17, 8969036416347630, 2193250193042565498, 8952475298814714, 17, 2555, 2555, 2555, 2555, 2555, 2555, 2555, 2555] ++ tail) = some tail from by
      intro tail
      rfl) suffix550
  | decide +kernel

theorem ok_root_0_5_5_b6_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_0.r.l.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_10.l.r T2_3.l.l T3_0.r.l T4_5.r.r T5_5.l.l suffix550 = some suffix551 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_0.r.l.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_10.l.r T2_3.l.l T3_0.r.l T4_5.r.r T5_5.l.l ([8222108099733946] ++ tail) = some tail from by
      intro tail
      rfl) suffix551
  | decide +kernel

theorem ok_root_0_5_5_b6_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_0.r.l.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_10.l.r T2_3.l.l T3_0.r.l T4_5.r.r T5_5.l.r suffix551 = some suffix577 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_0.r.l.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_10.l.r T2_3.l.l T3_0.r.l T4_5.r.r T5_5.l.r ([0, 17, 17, 17, 17, 17, 8574871349917098, 17, 8187645412026170, 17, 17, 17, 17, 17, 17, 17, 17, 17, 8917944612845282, 17, 17, 17, 8451536637048922, 17, 8671958712014546, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix577
  | decide +kernel

theorem ok_root_0_5_5_b6_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_0.r.r.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_10.l.r T2_3.l.l T3_0.r.r T4_5.r.l T5_5.l.l suffix577 = some suffix606 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_0.r.r.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_10.l.r T2_3.l.l T3_0.r.r T4_5.r.l T5_5.l.l ([0, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix606
  | decide +kernel

theorem ok_root_0_5_5_b6_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_0.r.r.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_10.l.r T2_3.l.l T3_0.r.r T4_5.r.l T5_5.l.r suffix606 = some suffix639 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_0.r.r.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_10.l.r T2_3.l.l T3_0.r.r T4_5.r.l T5_5.l.r ([0, 7966711418481686, 1098875740988664170, 21, 17, 21, 981114051041000066, 21, 297236459275167738, 7781606240471330, 872674619130116234, 21, 8944047828534346, 21, 854040701304830442, 21, 8222862212224714, 8406369595747870, 1886785755978869474, 8495121143376794, 17, 8002032466185782, 1787012042195479322, 21, 999797871767021994, 2559, 2559, 2559, 2559, 7275977447656910, 1507264853519768530, 21, 144008269167266090] ++ tail) = some tail from by
      intro tail
      rfl) suffix639
  | decide +kernel

theorem ok_root_0_5_5_b6_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_0.r.r.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_10.l.r T2_3.l.l T3_0.r.r T4_5.r.r T5_5.l.l suffix639 = some suffix640 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_0.r.r.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_10.l.r T2_3.l.l T3_0.r.r T4_5.r.r T5_5.l.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix640
  | decide +kernel

theorem ok_root_0_5_5_b6_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_0.r.r.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_10.l.r T2_3.l.l T3_0.r.r T4_5.r.r T5_5.l.r suffix640 = some suffix672 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_0.r.r.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_10.l.r T2_3.l.l T3_0.r.r T4_5.r.r T5_5.l.r ([0, 17, 17, 17, 17, 21, 17, 21, 21, 171136139550016094, 21, 17, 21, 21, 21, 21, 17, 17, 17, 17, 21, 17, 17, 17, 8108394277022042, 729582329597912210, 21, 17, 21, 162129076626941426, 21, 333266206650999874] ++ tail) = some tail from by
      intro tail
      rfl) suffix672
  | decide +kernel

theorem ok_root_0_5_5_b6_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_0.r.l.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_10.l.r T2_3.l.r T3_0.r.l T4_5.r.l T5_5.l.l suffix672 = some suffix702 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_0.r.l.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_10.l.r T2_3.l.r T3_0.r.l T4_5.r.l T5_5.l.l ([0, 21, 7029490930715498, 21, 7320388947872234, 21, 21, 21, 21, 6510341364558642, 21, 21, 21, 9, 21, 21, 7196470601911422, 21, 7461057657785042, 21, 7011821141658838, 21, 7276296570350426, 21, 6606939440270414, 6977143978142330, 21, 6483841139518654, 21, 6836346159123234] ++ tail) = some tail from by
      intro tail
      rfl) suffix702
  | decide +kernel

theorem ok_root_0_5_5_b6_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_0.r.l.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_10.l.r T2_3.l.r T3_0.r.l T4_5.r.l T5_5.l.r suffix702 = some suffix735 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_0.r.l.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_10.l.r T2_3.l.r T3_0.r.l T4_5.r.l T5_5.l.r ([0, 7151996669413746, 2074549871129391486, 7645913377826474, 1606661532495093766, 6861922673486522, 2559, 7337972435454026, 746522279138283526, 573690816224155762, 2334439768298877630, 277052496129009106, 1902834583384150022, 96036387861043754, 2028063206420772202, 6642866817058706, 1290045735181348870, 2555, 2555, 2555, 2555, 2555, 2555, 2555, 2555, 618779168149064226, 2856856817953141758, 2555, 1916955877696430086, 50964708999035974, 2559, 2559, 2559] ++ tail) = some tail from by
      intro tail
      rfl) suffix735
  | decide +kernel

theorem ok_root_0_5_5_b6_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_0.r.l.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_10.l.r T2_3.l.r T3_0.r.l T4_5.r.r T5_5.l.l suffix735 = some suffix736 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_0.r.l.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_10.l.r T2_3.l.r T3_0.r.l T4_5.r.r T5_5.l.l ([7742764252670186] ++ tail) = some tail from by
      intro tail
      rfl) suffix736
  | decide +kernel

theorem ok_root_0_5_5_b6_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_0.r.l.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_10.l.r T2_3.l.r T3_0.r.l T4_5.r.r T5_5.l.r suffix736 = some suffix761 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_0.r.l.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_10.l.r T2_3.l.r T3_0.r.l T4_5.r.r T5_5.l.r ([0, 8029402299778218, 1, 7708121247737474, 944875246045995014, 21, 1, 70450782345806702, 7162652205958546, 1335751307854249990, 8275684221752786, 1670227490520825862, 8601839709246438, 1, 7884025818933146, 1008418445107830790, 8205671615960546, 1143465307953889286, 43561117386613874, 1948425626488750086, 8021323784708654, 7232986531415706, 1479963338722492422, 7682274402714794, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix761
  | decide +kernel

theorem ok_root_0_5_5_b6_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_0.r.r.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_10.l.r T2_3.l.r T3_0.r.r T4_5.r.l T5_5.l.l suffix761 = some suffix787 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_0.r.r.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_10.l.r T2_3.l.r T3_0.r.r T4_5.r.l T5_5.l.l ([0, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix787
  | decide +kernel

theorem ok_root_0_5_5_b6_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_0.r.r.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_10.l.r T2_3.l.r T3_0.r.r T4_5.r.l T5_5.l.r suffix787 = some suffix816 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_0.r.r.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_10.l.r T2_3.l.r T3_0.r.r T4_5.r.l T5_5.l.r ([0, 6633451502467954, 1461234372697913234, 21, 7602103526609486, 21, 5, 21, 151163274535105946, 21, 21, 1060098262305862454, 21, 5, 2559, 2559, 2559, 2559, 21, 1740273015301601890, 21, 2559, 5744294924827942, 2181018450049103954, 2559, 2559, 21, 21, 2559] ++ tail) = some tail from by
      intro tail
      rfl) suffix816
  | decide +kernel

theorem ok_root_0_5_5_b6_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_0.r.r.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_10.l.r T2_3.l.r T3_0.r.r T4_5.r.r T5_5.l.l suffix816 = some suffix817 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_0.r.r.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_10.l.r T2_3.l.r T3_0.r.r T4_5.r.r T5_5.l.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix817
  | decide +kernel

theorem ok_root_0_5_5_b6_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_0.r.r.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_10.l.r T2_3.l.r T3_0.r.r T4_5.r.r T5_5.l.r suffix817 = some suffix850 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_0.r.r.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_10.l.r T2_3.l.r T3_0.r.r T4_5.r.r T5_5.l.r ([0, 21, 44269944592498694, 21, 494735838335025158, 21, 21, 21, 21, 21, 682579922861109254, 21, 1, 21, 21, 21, 21, 2559, 2559, 7897606258001730, 441124037642821638, 21, 8065301932123134, 21, 35571398170444238, 6995362852317202, 777651695008919558, 7418142219044450, 1016401140253876230, 21, 6679677678645582, 21, 313751980942688262] ++ tail) = some tail from by
      intro tail
      rfl) suffix850
  | decide +kernel

theorem ok_root_0_5_5_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_0.r.v).add T4_5.r.v).add T5_5.l.v) T1_10.l T2_3.l T3_0.r T4_5.r T5_5.l suffix467 = some suffix850 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_10.l T2_3.l T3_0.r T4_5.r T5_5.l suffix468 = some suffix850
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix484)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix476)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix472)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix470)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix469)
            · exact ok_root_0_5_5_b6_b0
            · exact ok_root_0_5_5_b6_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix471)
            · exact ok_root_0_5_5_b6_b2
            · exact ok_root_0_5_5_b6_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix474)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix473)
            · exact ok_root_0_5_5_b6_b4
            · exact ok_root_0_5_5_b6_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix475)
            · exact ok_root_0_5_5_b6_b6
            · exact ok_root_0_5_5_b6_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix480)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix478)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix477)
            · exact ok_root_0_5_5_b6_b8
            · exact ok_root_0_5_5_b6_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix479)
            · exact ok_root_0_5_5_b6_b10
            · exact ok_root_0_5_5_b6_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix482)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix481)
            · exact ok_root_0_5_5_b6_b12
            · exact ok_root_0_5_5_b6_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix483)
            · exact ok_root_0_5_5_b6_b14
            · exact ok_root_0_5_5_b6_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix672)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix577)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix550)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix517)
            · exact ok_root_0_5_5_b6_b16
            · exact ok_root_0_5_5_b6_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix551)
            · exact ok_root_0_5_5_b6_b18
            · exact ok_root_0_5_5_b6_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix639)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix606)
            · exact ok_root_0_5_5_b6_b20
            · exact ok_root_0_5_5_b6_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix640)
            · exact ok_root_0_5_5_b6_b22
            · exact ok_root_0_5_5_b6_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix761)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix735)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix702)
            · exact ok_root_0_5_5_b6_b24
            · exact ok_root_0_5_5_b6_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix736)
            · exact ok_root_0_5_5_b6_b26
            · exact ok_root_0_5_5_b6_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix816)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix787)
            · exact ok_root_0_5_5_b6_b28
            · exact ok_root_0_5_5_b6_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix817)
            · exact ok_root_0_5_5_b6_b30
            · exact ok_root_0_5_5_b6_b31

theorem ok_root_0_5_5_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_0.r.v).add T4_5.r.v).add T5_5.r.v) T1_10.l T2_3.l T3_0.r T4_5.r T5_5.r suffix850 = some suffix969 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_0.r.v).add T4_5.r.v).add T5_5.r.v) T1_10.l T2_3.l T3_0.r T4_5.r T5_5.r ([0, 1923034190743458022, 1, 1017811403341214214, 1201941140302987270, 2282139233054756870, 1570395110615544054, 1660318531972100102, 0, 17, 17, 17, 17, 4070459477876330502, 17, 17, 4142516959390232686, 4547300550247780526, 17, 17, 17, 17, 17, 17, 17, 17, 17, 4611146321626866126, 17, 17, 17, 4088245168521602098, 4421120570073981726, 17, 17, 3710594295081734150, 2166185981540114438, 0, 17, 17, 17, 3475382060124451766, 2985198997677903878, 3074174991612925346, 2696537681419367030, 17, 17, 9, 3583389320703211018, 4042563269296088218, 3309326048795689710, 17, 3254310172024248106, 2984587522915214586, 9, 3110930016061428542, 1481683594981892294, 0, 3907313797277700102, 1, 3780984205802991942, 3074342514165026822, 3825422128845262854, 5, 3109676239899938822, 4610068547609481406, 4609893316978397470, 3565481138282004486, 1, 4546745361703629374, 4609743757250015750, 3637494725586395142, 4204728496174301190, 4563976917811720214, 4609303884689002622, 3528686944192962566, 4032385156038783734, 4609136672716337534, 3591543721540587526, 1, 3619506320366006278, 2426149984495230982, 0, 5, 2993172244579536902, 2812799706562818334, 5, 3951927528184083634, 4501481538486629150, 3718454076618969094, 4411806211972059142, 5, 3317237988441469638, 4015251984578040374, 5, 3636280624412618830, 4285054288855109638, 3289318829393441478, 3538310134457176070, 0, 2516081608468635654, 2353890650659819526, 2137938054758187014, 1, 2497293025033981958, 2894551226977402886, 3682408306399920134, 2534404338317533190, 2822432351671308294, 3790433296067796998, 2417310988113305606, 1, 2974815262826520582, 1, 1, 2929585915270991878, 3735818080202461190, 2551706124519391238, 2993190575415435270] ++ tail) = some tail from by
      intro tail
      rfl) suffix969
  | decide +kernel

theorem ok_root_0_5_5_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_0.l.v).add T4_5.l.v).add T5_5.l.v) T1_10.l T2_3.r T3_0.l T4_5.l T5_5.l suffix969 = some suffix973 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_0.l.v).add T4_5.l.v).add T5_5.l.v) T1_10.l T2_3.r T3_0.l T4_5.l T5_5.l ([0, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix973
  | decide +kernel

theorem ok_root_0_5_5_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_0.l.v).add T4_5.l.v).add T5_5.r.v) T1_10.l T2_3.r T3_0.l T4_5.l T5_5.r suffix973 = some suffix975 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_0.l.v).add T4_5.l.v).add T5_5.r.v) T1_10.l T2_3.r T3_0.l T4_5.l T5_5.r ([0, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix975
  | decide +kernel

theorem ok_root_0_5_5_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_0.l.v).add T4_5.r.v).add T5_5.l.v) T1_10.l T2_3.r T3_0.l T4_5.r T5_5.l suffix975 = some suffix977 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_0.l.v).add T4_5.r.v).add T5_5.l.v) T1_10.l T2_3.r T3_0.l T4_5.r T5_5.l ([0, 2569400868422967630] ++ tail) = some tail from by
      intro tail
      rfl) suffix977
  | decide +kernel

theorem ok_root_0_5_5_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_0.l.v).add T4_5.r.v).add T5_5.r.v) T1_10.l T2_3.r T3_0.l T4_5.r T5_5.r suffix977 = some suffix978 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_0.l.v).add T4_5.r.v).add T5_5.r.v) T1_10.l T2_3.r T3_0.l T4_5.r T5_5.r ([3308519980779724806] ++ tail) = some tail from by
      intro tail
      rfl) suffix978
  | decide +kernel

theorem ok_root_0_5_5_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_0.r.v).add T4_5.l.v).add T5_5.l.v) T1_10.l T2_3.r T3_0.r T4_5.l T5_5.l suffix978 = some suffix981 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_0.r.v).add T4_5.l.v).add T5_5.l.v) T1_10.l T2_3.r T3_0.r T4_5.l T5_5.l ([0, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix981
  | decide +kernel

theorem ok_root_0_5_5_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_0.r.v).add T4_5.l.v).add T5_5.r.v) T1_10.l T2_3.r T3_0.r T4_5.l T5_5.r suffix981 = some suffix983 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_0.r.v).add T4_5.l.v).add T5_5.r.v) T1_10.l T2_3.r T3_0.r T4_5.l T5_5.r ([0, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix983
  | decide +kernel

theorem ok_root_0_5_5_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_0.r.v).add T4_5.r.v).add T5_5.l.v) T1_10.l T2_3.r T3_0.r T4_5.r T5_5.l suffix983 = some suffix992 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_0.r.v).add T4_5.r.v).add T5_5.l.v) T1_10.l T2_3.r T3_0.r T4_5.r T5_5.l ([0, 6765393576798786, 1244911595188786022, 7021639671924650, 1114758129744986118, 6563649743964866, 510447709514102458, 21, 6442149431767510] ++ tail) = some tail from by
      intro tail
      rfl) suffix992
  | decide +kernel

theorem ok_root_0_5_5_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_0.r.v).add T4_5.r.v).add T5_5.r.v) T1_10.l T2_3.r T3_0.r T4_5.r T5_5.r suffix992 = some suffix997 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_0.r.v).add T4_5.r.v).add T5_5.r.v) T1_10.l T2_3.r T3_0.r T4_5.r T5_5.r ([0, 3271734719392845830, 1, 2694896301430010318, 2388960532669632518] ++ tail) = some tail from by
      intro tail
      rfl) suffix997
  | decide +kernel

theorem ok_root_0_5_5_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_0.l.v).add T4_5.l.v).add T5_5.l.v) T1_10.r T2_3.l T3_0.l T4_5.l T5_5.l suffix997 = some suffix1215 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_0.l.v).add T4_5.l.v).add T5_5.l.v) T1_10.r T2_3.l T3_0.l T4_5.l T5_5.l ([0, 13, 13, 2435580990652947202, 3219128160508774674, 13, 13, 0, 13, 13, 8546391513431918, 864687244630466286, 13, 13, 8203421002522430, 522184905695231998, 13, 13, 8018523063115510, 494969356557016982, 13, 13, 7759081084464886, 359439258073796606, 13, 13, 5, 1346572550343286478, 13, 161615976134565886, 1017704086898057214, 13, 13, 80445398246146046, 963598864118693886, 13, 13, 44126355768311806, 855037638427369470, 0, 13, 13, 2391407422838725654, 17, 13, 13, 2058140775325973990, 17, 13, 13, 2291773665379953626, 3962600329934628906, 13, 13, 2555, 3601960515823208890, 13, 13, 17, 17, 13, 13, 2436443341224287750, 17, 13, 13, 2625330308430118094, 4188044193673972106, 13, 13, 2345764083729616326, 3854434773440801490, 13, 13, 2525120819761670746, 3353712782013564978, 13, 13, 0, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 0, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 2966988154311646106, 3673965334375651794, 13, 13, 2291483394360511710, 3219119363853773570, 13, 13, 2957492772054043362, 3691509142118598914, 13, 13, 0, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 1652508809014575086, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 0, 13, 13, 2813944931130846358, 4214494045551446458, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 3075479164582337846, 4376949087238515362, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1215
  | decide +kernel

theorem ok_root_0_5_5_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_0.l.v).add T4_5.l.v).add T5_5.r.v) T1_10.r T2_3.l T3_0.l T4_5.l T5_5.r suffix1215 = some suffix1239 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_0.l.v).add T4_5.l.v).add T5_5.r.v) T1_10.r T2_3.l T3_0.l T4_5.l T5_5.r ([0, 13, 3872238066938283778, 13, 3520957295575959634, 21, 13, 21, 4051849888665699794, 21, 13, 3637448353885005682, 4448316188474967210, 21, 21, 13, 3944278068052035930, 21, 21, 21, 21, 13, 3898674724206585978, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1239
  | decide +kernel

theorem ok_root_0_5_5_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_0.l.v).add T4_5.r.v).add T5_5.l.v) T1_10.r T2_3.l T3_0.l T4_5.r T5_5.l suffix1239 = some suffix1416 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_0.l.v).add T4_5.r.v).add T5_5.l.v) T1_10.r T2_3.l T3_0.l T4_5.r T5_5.l ([0, 1877882906559388226, 3175033784668329682, 756600939821390934, 0, 17, 17, 17, 17, 17, 17, 17, 17, 1688846736522721658, 3512804670350046466, 1427551191247623962, 17, 2555, 2555, 936746586619394250, 17, 17, 17, 17, 17, 17, 17, 2094170728260754058, 17, 17, 17, 1742889652240841830, 3530818763195472034, 1418578866657565154, 17, 522415052016384530, 1968070660492531210, 1877513101965023570, 3674537081717830690, 0, 7654185349635278, 35110777820658806, 8292555179694602, 7478177430768934, 7750431364222294, 7628217742552058, 7940479237520162, 430508413438790434, 7073445692632326, 88076207141874886, 7355419128482458, 7948759909129654, 143724732401851934, 5, 377737171928357618, 7733160990187006, 8229552027975446, 7839263794928814, 8327395568565358, 7478074653285734, 376913556660919494, 152055719313898106, 7310828467711438, 7433291297951390, 7478529668213878, 7689541738355682, 0, 1319445229279238314, 4440545382553018478, 1080703634909435202, 3111607369433083910, 2555, 2555, 2555, 2555, 2563, 4132396546440716294, 1282208854960976862, 3083376197512093702, 2555, 2555, 2555, 2555, 3102347640264725966, 4404516748020896914, 1634470303264413538, 3467769816931283438, 2555, 2555, 2555, 2555, 2563, 4610323180620079710, 1408982408203638066, 3601804657154867206, 2563, 2563, 2563, 2563, 116844701247846682, 2085164191568122374, 3656488219312134242, 1634574314386758902, 3175033826778987114, 2652248401936127954, 2624776705755060802, 4331939490139477666, 0, 5, 846277619207904718, 8054089460621038, 350907640521613310, 5, 359827999773695254, 7829789449272926, 305563652973477638, 476605068678798194, 7618554208722614, 206106031301566462, 7733538997419326, 8159969413422430, 5, 900513989056798670, 5, 981262123541733014, 8001008085639110, 737865098424950782, 5, 503793379499318710, 0, 2364289523778591570, 4341466490214995738, 2003677399614494882, 3566796042777138338, 2031119315528556014, 4323451532911376722, 1652589842044820074, 3467769317976946242, 3466479331558037142, 4610982828287840942, 1931417393007957898, 4386328030151184494, 2563, 2563, 2563, 2563, 2661465689281272738, 4287423406066129058, 5, 2472472327598767574, 4287422976158685810, 2066850604239559402, 3620891601909389290, 2760447480343567366, 4611110515711424354, 2273717266476439762, 4134020682642101338, 2563, 4611009206257269038, 2563, 2563, 1318813237004737066, 0, 5, 1544284381944748106, 17, 1787188757527532978, 3372728972717592590, 1363964544283580202, 3327895157549830310, 1408930751512057234, 2787279102963355718, 5, 5, 1805290704222558314, 3390821989965894674, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1416
  | decide +kernel

theorem ok_root_0_5_5_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_0.l.v).add T4_5.r.v).add T5_5.r.v) T1_10.r T2_3.l T3_0.l T4_5.r T5_5.r suffix1416 = some suffix1486 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_0.l.v).add T4_5.r.v).add T5_5.r.v) T1_10.r T2_3.l T3_0.l T4_5.r T5_5.r ([0, 17, 3647912079124792514, 17, 17, 4611040113883349006, 0, 4610482561429356758, 1, 1, 4610350293289747006, 4610078095178285550, 4016162201262727174, 1, 4546596564040810502, 4609470632976994638, 4609532703416443190, 3880222896213581830, 4610610035781526270, 21, 17, 4610499809418216538, 21, 4611077061687541910, 17, 4609857970248114678, 21, 4159754082293964806, 4609708092801270630, 21, 4465972227822682118, 4609911631083077638, 4430492301754130438, 3363254485082857478, 17, 4386502357396805338, 17, 4610741200953074622, 0, 21, 21, 17, 4610662511134107130, 21, 4611156080243860238, 17, 21, 21, 4610456997791703190, 21, 4609971949549126930, 21, 4610333568719888878, 21, 21, 17, 21, 21, 17, 21, 21, 21, 21, 21, 21, 21, 4610553341940229094, 21, 21, 4548255151567843334] ++ tail) = some tail from by
      intro tail
      rfl) suffix1486
  | decide +kernel

theorem ok_root_0_5_5_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_0.r.v).add T4_5.l.v).add T5_5.l.v) T1_10.r T2_3.l T3_0.r T4_5.l T5_5.l suffix1486 = some suffix1617 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_0.r.v).add T4_5.l.v).add T5_5.l.v) T1_10.r T2_3.l T3_0.r T4_5.l T5_5.l ([0, 13, 13, 0, 13, 7930857915535110, 404686909643714558, 1, 1, 287285679213654014, 13, 13, 7539273089093334, 296032844610285566, 13, 7354679547309742, 205679608809205758, 864212435291922430, 1, 13, 7846964445229022, 746608371348803582, 638245109344309246, 0, 13, 13, 1670778293073383358, 3629879313854843958, 13, 13, 1427126894039003134, 3228487733422967950, 13, 13, 2555, 3381051037327944450, 13, 13, 1390266488927293318, 3227735135489903694, 13, 13, 2175234433652498342, 3773933221211147422, 1940686896427749374, 3381557601893133446, 13, 13, 2093325009867550414, 3674070885718813690, 13, 13, 1840938729676345342, 3592838966155799862, 8062330292326206, 1247088083429265270, 13, 13, 1124413374514457958, 0, 13, 13, 13, 13, 13, 13, 1542526859662323230, 3118742747644894010, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 1903140284874002078, 3407289782746573830, 13, 13, 13, 13, 13, 13, 13, 13, 7362517498695630, 1786178635597684030, 1471968999390940918, 2840948935929580742, 2390835468534255614, 13, 13, 1768454509171633550, 0, 13, 13, 13, 13, 13, 13, 2245765699872050942, 3664346804849732774, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 2561360721046441782, 3898885828841229614, 13, 13, 13, 13, 13, 13, 935139155927838718, 2614893743104970198] ++ tail) = some tail from by
      intro tail
      rfl) suffix1617
  | decide +kernel


end MUB6Joint.Seed0Native.Slab10_03
