import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell11_07
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay11_07
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_11.v).add T2_7.v).add v.v) T1_11 T2_7 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix22 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([2210018378810048278, 2002668077696028606, 3083100980151331934, 2866936993837411454, 4141033476684553034, 3681877420452088586, 4312241653420136714, 4609865397796264346, 4240738371783104538, 7436306078971858, 1228154496377612634, 7232419109284394, 7268642711775602, 7621401519413498, 1133353855745005770, 0, 7153116942363098, 21, 7348292598966674, 7674366548515402, 827709177564233726, 611145149456953342] ++ tail) = some tail from by
      intro tail
      rfl) suffix22
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix22 = some suffix77 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([2426548037783535614, 0, 2813034535889235254, 0, 0, 3352885949386804010, 13, 3538036445144946642, 4609030096354236050, 4492393412708783874, 4185833495559672806, 3501348663039366754, 4375521344134058998, 4610103841902711518, 4012978018160254982, 3490296646919799826, 0, 3009230490069483526, 7425589609236634, 0, 161081378339570054, 674090852201940242, 0, 7339892259329666, 13, 2253923021554917382, 655972622631608326, 1740302605190824502, 9, 1150875068651164834, 1838550567363024114, 0, 13, 2136944826506377418, 0, 0, 7296159925082434, 7708863534761554, 0, 1163780279086975178, 13, 7155618730789730, 13, 7656395107043642, 7523798455879610, 367003786344257706, 7401214674414146, 177615106909464714, 0, 13, 637712342944639394, 1793668501043992994, 745297357621058354, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix77
  | decide +kernel

noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_11.v).add T2_7.v).add T3_2.v).add v.v) T1_11 T2_7 T3_2 v L5

theorem ok_root_2_0 : run_root_2 T4_0 suffix77 = some suffix77 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix77
  | decide +kernel

theorem ok_root_2_1 : run_root_2 T4_1 suffix77 = some suffix78 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_1 ([3309120988067331102] ++ tail) = some tail from by
      intro tail
      rfl) suffix78
  | decide +kernel

theorem ok_root_2_2 : run_root_2 T4_2 suffix78 = some suffix79 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_2 ([3155097001555389018] ++ tail) = some tail from by
      intro tail
      rfl) suffix79
  | decide +kernel

theorem ok_root_2_3 : run_root_2 T4_3 suffix79 = some suffix81 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_3 ([3969809598488248958, 3825193484081239250] ++ tail) = some tail from by
      intro tail
      rfl) suffix81
  | decide +kernel

theorem ok_root_2_4 : run_root_2 T4_4 suffix81 = some suffix84 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_4 ([4240897097840586758, 3406183827031416838, 3715617229000433870] ++ tail) = some tail from by
      intro tail
      rfl) suffix84
  | decide +kernel

theorem ok_root_2_5 : run_root_2 T4_5 suffix84 = some suffix86 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_5 ([2848309502340816902, 2946773320045150214] ++ tail) = some tail from by
      intro tail
      rfl) suffix86
  | decide +kernel

theorem ok_root_2_6 : run_root_2 T4_6 suffix86 = some suffix114 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_6 ([0, 1822631781596389382, 1615448083194110366, 2390084432903421958, 0, 0, 2578313667525369862, 1, 2533137496081006598, 1, 2848072008508252166, 0, 9, 2686065412974870974, 2741250567067410438, 3163754226218352646, 9, 9, 9, 9, 2847250729290629126, 2686750974892359686, 3037179314843156486, 1803527595550171142, 2621648938689724422, 0, 2982618716738453510, 3233593198472791058] ++ tail) = some tail from by
      intro tail
      rfl) suffix114
  | decide +kernel

noncomputable def run_root_2_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_7.v).add T3_2.v).add T4_7.v).add v.v) T1_11 T2_7 T3_2 T4_7 v

theorem ok_root_2_7_0 : run_root_2_7 T5_0 suffix114 = some suffix115 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_7 T5_0 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix115
  | decide +kernel

theorem ok_root_2_7_1 : run_root_2_7 T5_1 suffix115 = some suffix115 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_7 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix115
  | decide +kernel

theorem ok_root_2_7_2 : run_root_2_7 T5_2 suffix115 = some suffix115 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_7 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix115
  | decide +kernel

theorem ok_root_2_7_3 : run_root_2_7 T5_3 suffix115 = some suffix115 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_7 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix115
  | decide +kernel

theorem ok_root_2_7_4 : run_root_2_7 T5_4 suffix115 = some suffix115 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_7 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix115
  | decide +kernel

theorem ok_root_2_7_5 : run_root_2_7 T5_5 suffix115 = some suffix115 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_7 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix115
  | decide +kernel

theorem ok_root_2_7_6 : run_root_2_7 T5_6 suffix115 = some suffix115 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_7 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix115
  | decide +kernel

theorem ok_root_2_7_7 : run_root_2_7 T5_7 suffix115 = some suffix115 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_7 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix115
  | decide +kernel

theorem ok_root_2_7_8 : run_root_2_7 T5_8 suffix115 = some suffix115 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_7 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix115
  | decide +kernel

theorem ok_root_2_7_9 : run_root_2_7 T5_9 suffix115 = some suffix120 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_7 T5_9 ([0, 8626686239793350, 152407004690940934, 1508121458967756878, 8897651423597650] ++ tail) = some tail from by
      intro tail
      rfl) suffix120
  | decide +kernel

theorem ok_root_2_7_10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_2.l.v).add T4_7.l.v).add T5_10.l.v) T1_11.l T2_7.l T3_2.l T4_7.l T5_10.l suffix121 = some suffix128 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_2.l.v).add T4_7.l.v).add T5_10.l.v) T1_11.l T2_7.l T3_2.l T4_7.l T5_10.l ([0, 270213241058673006, 539551476983717894, 8179071177893762, 1949342902801768454, 2335954142866751494, 576458615342731454] ++ tail) = some tail from by
      intro tail
      rfl) suffix128
  | decide +kernel

theorem ok_root_2_7_10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_2.l.v).add T4_7.l.v).add T5_10.r.v) T1_11.l T2_7.l T3_2.l T4_7.l T5_10.r suffix128 = some suffix167 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_2.l.v).add T4_7.l.v).add T5_10.r.v) T1_11.l T2_7.l T3_2.l T4_7.l T5_10.r ([0, 1938812830474920470, 13, 719076202524911106, 13, 1615608766789357574, 2299030431115539014, 956751036710875574, 13, 241382382951969618, 1236224901453280346, 1582706850202980358, 3333569719103512830, 1192217874836000774, 0, 13, 13, 13, 1, 1, 13, 807, 13, 807, 13, 807, 13, 807, 807, 13, 13, 13, 13, 807, 13, 799534065725720706, 13, 1380621562607309898, 2154343497210816010] ++ tail) = some tail from by
      intro tail
      rfl) suffix167
  | decide +kernel

theorem ok_root_2_7_10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_2.l.v).add T4_7.r.v).add T5_10.l.v) T1_11.l T2_7.l T3_2.l T4_7.r T5_10.l suffix167 = some suffix171 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_2.l.v).add T4_7.r.v).add T5_10.l.v) T1_11.l T2_7.l T3_2.l T4_7.r T5_10.l ([0, 21, 8662254529615642, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix171
  | decide +kernel

theorem ok_root_2_7_10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_2.l.v).add T4_7.r.v).add T5_10.r.v) T1_11.l T2_7.l T3_2.l T4_7.r T5_10.r suffix171 = some suffix213 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_2.l.v).add T4_7.r.v).add T5_10.r.v) T1_11.l T2_7.l T3_2.l T4_7.r T5_10.r ([0, 7933676615534882, 754841056329844986, 665661197210072466, 1443917861179520506, 854332985899538514, 7726694280817266, 592430055408437946, 21, 7551021100633042, 8100640810066606, 0, 1371420471080183978, 13, 907936531395537354, 13, 1821859340956784202, 2145547128858064546, 1299793464693815274, 1632558760464513026, 807, 13, 547613617351723850, 1015372595683904322, 807, 2100185952104048578, 1025030070167689490, 1461228718275766578, 13, 13, 907646492253801186, 13, 1731444584249018378, 13, 1263448257433880914, 13, 8143988715284954, 313883739076512282, 13, 547947851707144298, 1335286404412680338, 808831080163224106] ++ tail) = some tail from by
      intro tail
      rfl) suffix213
  | decide +kernel

theorem ok_root_2_7_10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_2.r.v).add T4_7.l.v).add T5_10.l.v) T1_11.l T2_7.l T3_2.r T4_7.l T5_10.l suffix213 = some suffix216 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_2.r.v).add T4_7.l.v).add T5_10.l.v) T1_11.l T2_7.l T3_2.r T4_7.l T5_10.l ([0, 1, 2192423293371543558] ++ tail) = some tail from by
      intro tail
      rfl) suffix216
  | decide +kernel

theorem ok_root_2_7_10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_2.r.v).add T4_7.l.v).add T5_10.r.v) T1_11.l T2_7.l T3_2.r T4_7.l T5_10.r suffix216 = some suffix225 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_2.r.v).add T4_7.l.v).add T5_10.r.v) T1_11.l T2_7.l T3_2.r T4_7.l T5_10.r ([0, 1, 1, 2579016932639617030, 3073420036349857798, 1, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix225
  | decide +kernel

theorem ok_root_2_7_10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_2.r.v).add T4_7.r.v).add T5_10.l.v) T1_11.l T2_7.l T3_2.r T4_7.r T5_10.l suffix225 = some suffix226 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_2.r.v).add T4_7.r.v).add T5_10.l.v) T1_11.l T2_7.l T3_2.r T4_7.r T5_10.l ([495393805121769590] ++ tail) = some tail from by
      intro tail
      rfl) suffix226
  | decide +kernel

theorem ok_root_2_7_10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_2.r.v).add T4_7.r.v).add T5_10.r.v) T1_11.l T2_7.l T3_2.r T4_7.r T5_10.r suffix226 = some suffix243 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_2.r.v).add T4_7.r.v).add T5_10.r.v) T1_11.l T2_7.l T3_2.r T4_7.r T5_10.r ([0, 1607132764803428558, 2164686997778305454, 1453373034113430946, 1202028477629329694, 2011309832987660846, 8891372593272450, 1079548031381329634, 2444466877107834886, 2849057279766474758, 1364350779556622894, 1903983311856857630, 1246154932394497234, 1920798061558461898, 683327935296583778, 1317711217849047130, 1822184504340878850] ++ tail) = some tail from by
      intro tail
      rfl) suffix243
  | decide +kernel

theorem ok_root_2_7_10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_2.l.v).add T4_7.l.v).add T5_10.l.v) T1_11.l T2_7.r T3_2.l T4_7.l T5_10.l suffix243 = some suffix350 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_2.l.v).add T4_7.l.v).add T5_10.l.v) T1_11.l T2_7.r T3_2.l T4_7.l T5_10.l ([0, 665984161560585394, 863268777017541722, 7194000517871122, 1796466029709697118, 0, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 558442616365605978, 0, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 9, 519575022862153250, 21, 1913005603599221758, 0, 807, 807, 807, 9, 807, 807, 807, 807, 807, 807, 807, 807, 807, 1135, 807, 807, 807, 21, 0, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 255, 255, 807, 807, 807, 807, 807, 807, 807, 807, 1135, 807, 807, 807, 7296049183589246, 21, 2029375563657560070, 8372482263266362, 1006662797134419770, 2038135880880538054, 6507750908290382] ++ tail) = some tail from by
      intro tail
      rfl) suffix350
  | decide +kernel

theorem ok_root_2_7_10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_2.l.v).add T4_7.l.v).add T5_10.r.v) T1_11.l T2_7.r T3_2.l T4_7.l T5_10.r suffix350 = some suffix588 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_2.l.v).add T4_7.l.v).add T5_10.r.v) T1_11.l T2_7.r T3_2.l T4_7.l T5_10.r ([0, 740046091820184350, 2675613165685966850, 6693731320923514, 1105202698402559474, 0, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 3553463249361732446, 0, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 0, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 856760857887385054, 2900326808958482922, 700119852077030502, 1838225110390119542, 0, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 3499305138408904322, 0, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 0, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 1856718895383717554, 13, 78439158143767886, 13, 924359424564252746, 3107941137057555626, 168427587783143978, 1271541215177089970, 1946126784269801642, 348611154832800830, 1730314640414485370, 3206571678659625414, 3251607518959961722, 0, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 0, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807] ++ tail) = some tail from by
      intro tail
      rfl) suffix588
  | decide +kernel

theorem ok_root_2_7_10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_2.l.v).add T4_7.r.v).add T5_10.l.v) T1_11.l T2_7.r T3_2.l T4_7.r T5_10.l suffix588 = some suffix595 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_2.l.v).add T4_7.r.v).add T5_10.l.v) T1_11.l T2_7.r T3_2.l T4_7.r T5_10.l ([0, 8512318009239682, 21, 8415175226788314, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix595
  | decide +kernel

theorem ok_root_2_7_10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_2.l.v).add T4_7.r.v).add T5_10.r.v) T1_11.l T2_7.r T3_2.l T4_7.r T5_10.r suffix595 = some suffix843 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_2.l.v).add T4_7.r.v).add T5_10.r.v) T1_11.l T2_7.r T3_2.l T4_7.r T5_10.r ([0, 7532957637733314, 556058211486387342, 21, 7313458481294598, 0, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 0, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 13, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 7967844149349106, 0, 7489225094352158, 196078103441829334, 21, 7357429652352390, 807, 619381129298299918, 7823090032184342, 97464683537681606, 807, 807, 21, 7207853540265590, 807, 807, 7699846373010678, 7225574223302174, 21, 13, 21, 21, 574679015192505194, 979493100318174050, 21, 565548765124611058, 807, 492999019692207606, 21, 21, 807, 807, 21, 223196303484865934, 7374439806016814, 609705583725330054, 21, 7084752138894950, 0, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 255, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 0, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 7822511691303950, 0, 807, 807, 21, 7049515699015558, 807, 807, 807, 807, 807, 807, 807, 205031849096667134, 807, 807, 807, 807, 807, 807, 21, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 21, 781123843147074514, 21, 7489671645637130, 709123424959993178, 21, 358348332900854754, 21, 753829567148576038, 0, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 0, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 21, 150954146598464894] ++ tail) = some tail from by
      intro tail
      rfl) suffix843
  | decide +kernel

theorem ok_root_2_7_10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_2.r.v).add T4_7.l.v).add T5_10.l.v) T1_11.l T2_7.r T3_2.r T4_7.l T5_10.l suffix843 = some suffix982 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_2.r.v).add T4_7.l.v).add T5_10.l.v) T1_11.l T2_7.r T3_2.r T4_7.l T5_10.l ([0, 2561629485265559558, 2885269328027623430, 1697773504569561286, 0, 807, 807, 807, 807, 807, 2301018359349973310, 807, 807, 807, 807, 807, 1135, 807, 1135, 807, 807, 807, 1135, 1135, 807, 1135, 807, 807, 1135, 807, 1, 2471917754357157894, 2714637849154555910, 2525635392160809206, 0, 807, 807, 807, 1135, 807, 9, 1135, 807, 1135, 807, 1135, 807, 1135, 1135, 807, 1135, 1135, 1706402472067031918, 0, 807, 807, 807, 807, 1135, 807, 807, 807, 255, 255, 255, 255, 255, 255, 255, 255, 1135, 807, 807, 807, 1135, 807, 1135, 807, 1135, 807, 1135, 255, 1135, 807, 255, 255, 2876810686886535174, 3164465622992707590, 2354674527569150446, 0, 1135, 1135, 1135, 807, 1, 2696842545755718110, 2976012946086334582, 1135, 255, 255, 255, 2957813829849538982, 3326963863834697742, 2660716991847490238, 255, 1135, 1135, 1135, 1135, 1135, 1135, 1135, 255, 1135, 1135, 1135, 1, 1652018155661807622, 2525324610815381510, 798344964646707206, 1017809220397908462, 0, 1135, 807, 1135, 1135, 1135, 807, 1135, 1135, 1135, 3038136688668647430, 2048764004426493966, 0, 1135, 1135, 1135, 1135, 1135] ++ tail) = some tail from by
      intro tail
      rfl) suffix982
  | decide +kernel

theorem ok_root_2_7_10_b13_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_11.l.l T2_7.r.l T3_2.r.l T4_7.l.l T5_10.r.l suffix983 = some suffix984 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_11.l.l T2_7.r.l T3_2.r.l T4_7.l.l T5_10.r.l ([3307737815695597574] ++ tail) = some tail from by
      intro tail
      rfl) suffix984
  | decide +kernel

theorem ok_root_2_7_10_b13_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_11.l.l T2_7.r.l T3_2.r.l T4_7.l.l T5_10.r.r suffix984 = some suffix985 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_11.l.l T2_7.r.l T3_2.r.l T4_7.l.l T5_10.r.r ([3887432312906334214] ++ tail) = some tail from by
      intro tail
      rfl) suffix985
  | decide +kernel

theorem ok_root_2_7_10_b13_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_11.l.l T2_7.r.l T3_2.r.l T4_7.l.r T5_10.r.l suffix985 = some suffix1018 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_11.l.l T2_7.r.l T3_2.r.l T4_7.l.r T5_10.r.l ([0, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807] ++ tail) = some tail from by
      intro tail
      rfl) suffix1018
  | decide +kernel

theorem ok_root_2_7_10_b13_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_11.l.l T2_7.r.l T3_2.r.l T4_7.l.r T5_10.r.r suffix1018 = some suffix1050 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_11.l.l T2_7.r.l T3_2.r.l T4_7.l.r T5_10.r.r ([0, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807] ++ tail) = some tail from by
      intro tail
      rfl) suffix1050
  | decide +kernel

theorem ok_root_2_7_10_b13_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_11.l.l T2_7.r.l T3_2.r.r T4_7.l.l T5_10.r.l suffix1050 = some suffix1051 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_11.l.l T2_7.r.l T3_2.r.r T4_7.l.l T5_10.r.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1051
  | decide +kernel

theorem ok_root_2_7_10_b13_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_11.l.l T2_7.r.l T3_2.r.r T4_7.l.l T5_10.r.r suffix1051 = some suffix1052 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_11.l.l T2_7.r.l T3_2.r.r T4_7.l.l T5_10.r.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1052
  | decide +kernel

theorem ok_root_2_7_10_b13_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_11.l.l T2_7.r.l T3_2.r.r T4_7.l.r T5_10.r.l suffix1052 = some suffix1053 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_11.l.l T2_7.r.l T3_2.r.r T4_7.l.r T5_10.r.l ([3038260091140677638] ++ tail) = some tail from by
      intro tail
      rfl) suffix1053
  | decide +kernel

theorem ok_root_2_7_10_b13_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_11.l.l T2_7.r.l T3_2.r.r T4_7.l.r T5_10.r.r suffix1053 = some suffix1054 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_11.l.l T2_7.r.l T3_2.r.r T4_7.l.r T5_10.r.r ([3474186618283163654] ++ tail) = some tail from by
      intro tail
      rfl) suffix1054
  | decide +kernel

theorem ok_root_2_7_10_b13_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_11.l.l T2_7.r.r T3_2.r.l T4_7.l.l T5_10.r.l suffix1054 = some suffix1075 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_11.l.l T2_7.r.r T3_2.r.l T4_7.l.l T5_10.r.l ([0, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807] ++ tail) = some tail from by
      intro tail
      rfl) suffix1075
  | decide +kernel

theorem ok_root_2_7_10_b13_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_11.l.l T2_7.r.r T3_2.r.l T4_7.l.l T5_10.r.r suffix1075 = some suffix1076 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_11.l.l T2_7.r.r T3_2.r.l T4_7.l.l T5_10.r.r ([4219880657999643134] ++ tail) = some tail from by
      intro tail
      rfl) suffix1076
  | decide +kernel

theorem ok_root_2_7_10_b13_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_11.l.l T2_7.r.r T3_2.r.l T4_7.l.r T5_10.r.l suffix1076 = some suffix1109 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_11.l.l T2_7.r.r T3_2.r.l T4_7.l.r T5_10.r.l ([0, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 255, 807, 255, 807, 255, 255, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 255, 807] ++ tail) = some tail from by
      intro tail
      rfl) suffix1109
  | decide +kernel

theorem ok_root_2_7_10_b13_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_11.l.l T2_7.r.r T3_2.r.l T4_7.l.r T5_10.r.r suffix1109 = some suffix1142 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_11.l.l T2_7.r.r T3_2.r.l T4_7.l.r T5_10.r.r ([0, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807] ++ tail) = some tail from by
      intro tail
      rfl) suffix1142
  | decide +kernel

theorem ok_root_2_7_10_b13_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_11.l.l T2_7.r.r T3_2.r.r T4_7.l.l T5_10.r.l suffix1142 = some suffix1143 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_11.l.l T2_7.r.r T3_2.r.r T4_7.l.l T5_10.r.l ([3537464733293158406] ++ tail) = some tail from by
      intro tail
      rfl) suffix1143
  | decide +kernel

theorem ok_root_2_7_10_b13_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_11.l.l T2_7.r.r T3_2.r.r T4_7.l.l T5_10.r.r suffix1143 = some suffix1144 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_11.l.l T2_7.r.r T3_2.r.r T4_7.l.l T5_10.r.r ([4094720221274144774] ++ tail) = some tail from by
      intro tail
      rfl) suffix1144
  | decide +kernel

theorem ok_root_2_7_10_b13_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_11.l.l T2_7.r.r T3_2.r.r T4_7.l.r T5_10.r.l suffix1144 = some suffix1177 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_11.l.l T2_7.r.r T3_2.r.r T4_7.l.r T5_10.r.l ([0, 807, 807, 807, 807, 1, 1, 1135, 807, 807, 807, 255, 255, 1135, 1135, 255, 807, 807, 807, 807, 807, 1135, 1135, 1135, 807, 807, 807, 255, 807, 1135, 1135, 1135, 807] ++ tail) = some tail from by
      intro tail
      rfl) suffix1177
  | decide +kernel

theorem ok_root_2_7_10_b13_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_11.l.l T2_7.r.r T3_2.r.r T4_7.l.r T5_10.r.r suffix1177 = some suffix1209 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_11.l.l T2_7.r.r T3_2.r.r T4_7.l.r T5_10.r.r ([0, 807, 807, 807, 807, 1, 1, 807, 807, 807, 807, 807, 807, 807, 4607699535700385926, 807, 807, 807, 807, 807, 807, 1135, 807, 807, 807, 807, 807, 807, 1135, 1, 807, 807] ++ tail) = some tail from by
      intro tail
      rfl) suffix1209
  | decide +kernel

theorem ok_root_2_7_10_b13_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_11.l.r T2_7.r.l T3_2.r.l T4_7.l.l T5_10.r.l suffix1209 = some suffix1210 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_11.l.r T2_7.r.l T3_2.r.l T4_7.l.l T5_10.r.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1210
  | decide +kernel

theorem ok_root_2_7_10_b13_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_11.l.r T2_7.r.l T3_2.r.l T4_7.l.l T5_10.r.r suffix1210 = some suffix1211 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_11.l.r T2_7.r.l T3_2.r.l T4_7.l.l T5_10.r.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1211
  | decide +kernel

theorem ok_root_2_7_10_b13_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_11.l.r T2_7.r.l T3_2.r.l T4_7.l.r T5_10.r.l suffix1211 = some suffix1221 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_11.l.r T2_7.r.l T3_2.r.l T4_7.l.r T5_10.r.l ([0, 807, 807, 807, 807, 807, 1135, 807, 807, 807] ++ tail) = some tail from by
      intro tail
      rfl) suffix1221
  | decide +kernel

theorem ok_root_2_7_10_b13_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_11.l.r T2_7.r.l T3_2.r.l T4_7.l.r T5_10.r.r suffix1221 = some suffix1222 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_11.l.r T2_7.r.l T3_2.r.l T4_7.l.r T5_10.r.r ([2928395285462770486] ++ tail) = some tail from by
      intro tail
      rfl) suffix1222
  | decide +kernel

theorem ok_root_2_7_10_b13_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_11.l.r T2_7.r.l T3_2.r.r T4_7.l.l T5_10.r.l suffix1222 = some suffix1222 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_11.l.r T2_7.r.l T3_2.r.r T4_7.l.l T5_10.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1222
  | decide +kernel

theorem ok_root_2_7_10_b13_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_11.l.r T2_7.r.l T3_2.r.r T4_7.l.l T5_10.r.r suffix1222 = some suffix1222 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_11.l.r T2_7.r.l T3_2.r.r T4_7.l.l T5_10.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1222
  | decide +kernel

theorem ok_root_2_7_10_b13_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_11.l.r T2_7.r.l T3_2.r.r T4_7.l.r T5_10.r.l suffix1222 = some suffix1223 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_11.l.r T2_7.r.l T3_2.r.r T4_7.l.r T5_10.r.l ([2902889017654931462] ++ tail) = some tail from by
      intro tail
      rfl) suffix1223
  | decide +kernel

theorem ok_root_2_7_10_b13_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_11.l.r T2_7.r.l T3_2.r.r T4_7.l.r T5_10.r.r suffix1223 = some suffix1224 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_11.l.r T2_7.r.l T3_2.r.r T4_7.l.r T5_10.r.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1224
  | decide +kernel

theorem ok_root_2_7_10_b13_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_11.l.r T2_7.r.r T3_2.r.l T4_7.l.l T5_10.r.l suffix1224 = some suffix1225 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_11.l.r T2_7.r.r T3_2.r.l T4_7.l.l T5_10.r.l ([1540801993565847558] ++ tail) = some tail from by
      intro tail
      rfl) suffix1225
  | decide +kernel

theorem ok_root_2_7_10_b13_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_11.l.r T2_7.r.r T3_2.r.l T4_7.l.l T5_10.r.r suffix1225 = some suffix1226 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_11.l.r T2_7.r.r T3_2.r.l T4_7.l.l T5_10.r.r ([3841578786669978302] ++ tail) = some tail from by
      intro tail
      rfl) suffix1226
  | decide +kernel

theorem ok_root_2_7_10_b13_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_11.l.r T2_7.r.r T3_2.r.l T4_7.l.r T5_10.r.l suffix1226 = some suffix1253 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_11.l.r T2_7.r.r T3_2.r.l T4_7.l.r T5_10.r.l ([0, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 1135, 807, 1135, 807, 1135, 1135, 807, 1135, 1135, 807] ++ tail) = some tail from by
      intro tail
      rfl) suffix1253
  | decide +kernel

theorem ok_root_2_7_10_b13_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_11.l.r T2_7.r.r T3_2.r.l T4_7.l.r T5_10.r.r suffix1253 = some suffix1278 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_11.l.r T2_7.r.r T3_2.r.l T4_7.l.r T5_10.r.r ([0, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807] ++ tail) = some tail from by
      intro tail
      rfl) suffix1278
  | decide +kernel

theorem ok_root_2_7_10_b13_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_11.l.r T2_7.r.r T3_2.r.r T4_7.l.l T5_10.r.l suffix1278 = some suffix1279 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_11.l.r T2_7.r.r T3_2.r.r T4_7.l.l T5_10.r.l ([3451606678706642950] ++ tail) = some tail from by
      intro tail
      rfl) suffix1279
  | decide +kernel

theorem ok_root_2_7_10_b13_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_11.l.r T2_7.r.r T3_2.r.r T4_7.l.l T5_10.r.r suffix1279 = some suffix1279 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_11.l.r T2_7.r.r T3_2.r.r T4_7.l.l T5_10.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1279
  | decide +kernel

theorem ok_root_2_7_10_b13_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_11.l.r T2_7.r.r T3_2.r.r T4_7.l.r T5_10.r.l suffix1279 = some suffix1299 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_11.l.r T2_7.r.r T3_2.r.r T4_7.l.r T5_10.r.l ([0, 1135, 1135, 1135, 807, 1135, 1135, 1135, 807, 807, 807, 1135, 1135, 1135, 1135, 1135, 1135, 1135, 1135, 1135] ++ tail) = some tail from by
      intro tail
      rfl) suffix1299
  | decide +kernel

theorem ok_root_2_7_10_b13_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_11.l.r T2_7.r.r T3_2.r.r T4_7.l.r T5_10.r.r suffix1299 = some suffix1315 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_11.l.r T2_7.r.r T3_2.r.r T4_7.l.r T5_10.r.r ([0, 807, 807, 807, 1135, 1135, 807, 807, 807, 807, 807, 807, 1135, 807, 807, 1135] ++ tail) = some tail from by
      intro tail
      rfl) suffix1315
  | decide +kernel

theorem ok_root_2_7_10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_2.r.v).add T4_7.l.v).add T5_10.r.v) T1_11.l T2_7.r T3_2.r T4_7.l T5_10.r suffix982 = some suffix1315 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_7.r T3_2.r T4_7.l T5_10.r suffix983 = some suffix1315
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1209)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1054)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1050)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix985)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix984)
            · exact ok_root_2_7_10_b13_b0
            · exact ok_root_2_7_10_b13_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1018)
            · exact ok_root_2_7_10_b13_b2
            · exact ok_root_2_7_10_b13_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1052)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1051)
            · exact ok_root_2_7_10_b13_b4
            · exact ok_root_2_7_10_b13_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1053)
            · exact ok_root_2_7_10_b13_b6
            · exact ok_root_2_7_10_b13_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1142)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1076)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1075)
            · exact ok_root_2_7_10_b13_b8
            · exact ok_root_2_7_10_b13_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1109)
            · exact ok_root_2_7_10_b13_b10
            · exact ok_root_2_7_10_b13_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1144)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1143)
            · exact ok_root_2_7_10_b13_b12
            · exact ok_root_2_7_10_b13_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1177)
            · exact ok_root_2_7_10_b13_b14
            · exact ok_root_2_7_10_b13_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1224)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1222)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1211)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1210)
            · exact ok_root_2_7_10_b13_b16
            · exact ok_root_2_7_10_b13_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1221)
            · exact ok_root_2_7_10_b13_b18
            · exact ok_root_2_7_10_b13_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1222)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1222)
            · exact ok_root_2_7_10_b13_b20
            · exact ok_root_2_7_10_b13_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1223)
            · exact ok_root_2_7_10_b13_b22
            · exact ok_root_2_7_10_b13_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1278)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1226)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1225)
            · exact ok_root_2_7_10_b13_b24
            · exact ok_root_2_7_10_b13_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1253)
            · exact ok_root_2_7_10_b13_b26
            · exact ok_root_2_7_10_b13_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1279)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1279)
            · exact ok_root_2_7_10_b13_b28
            · exact ok_root_2_7_10_b13_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1299)
            · exact ok_root_2_7_10_b13_b30
            · exact ok_root_2_7_10_b13_b31

theorem ok_root_2_7_10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_2.r.v).add T4_7.r.v).add T5_10.l.v) T1_11.l T2_7.r T3_2.r T4_7.r T5_10.l suffix1315 = some suffix1398 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_2.r.v).add T4_7.r.v).add T5_10.l.v) T1_11.l T2_7.r T3_2.r T4_7.r T5_10.l ([0, 774615243269616818, 0, 21, 807, 807, 1715867118378332838, 807, 1193450230896940106, 807, 807, 21, 807, 1679671144379085806, 807, 1107881349063177626, 807, 807, 21, 1580645758443450878, 837666550956578002, 1135, 807, 807, 1135, 807, 738587076168562122, 8854910010415138, 1751746330896822758, 1922962573271502854, 945752311789417578, 675535648297969154, 0, 807, 807, 21, 807, 1135, 255, 21, 807, 255, 255, 255, 255, 255, 255, 255, 1135, 807, 807, 1135, 807, 21, 807, 255, 255, 255, 255, 255, 255, 255, 8731447525927250, 1706437655936140262, 1814691172710343238, 810643542256846338, 774615131382363626, 8899637133685994, 21, 1391424613606486150, 180141589224412610, 0, 807, 1135, 1135, 807, 1135, 1135, 1135, 1135, 21, 1080860300870963606, 8969155855816474] ++ tail) = some tail from by
      intro tail
      rfl) suffix1398
  | decide +kernel

theorem ok_root_2_7_10_b15_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_11.l.l T2_7.r.l T3_2.r.l T4_7.r.l T5_10.r.l suffix1399 = some suffix1432 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_11.l.l T2_7.r.l T3_2.r.l T4_7.r.l T5_10.r.l ([0, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 1026413818831434938, 807, 807, 807, 807, 807, 807, 807, 807, 807] ++ tail) = some tail from by
      intro tail
      rfl) suffix1432
  | decide +kernel

theorem ok_root_2_7_10_b15_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_11.l.l T2_7.r.l T3_2.r.l T4_7.r.l T5_10.r.r suffix1432 = some suffix1465 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_11.l.l T2_7.r.l T3_2.r.l T4_7.r.l T5_10.r.r ([0, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807] ++ tail) = some tail from by
      intro tail
      rfl) suffix1465
  | decide +kernel

theorem ok_root_2_7_10_b15_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_11.l.l T2_7.r.l T3_2.r.l T4_7.r.r T5_10.r.l suffix1465 = some suffix1497 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_11.l.l T2_7.r.l T3_2.r.l T4_7.r.r T5_10.r.l ([0, 8837737812900098, 807, 21, 8372163089316458, 576457849928562242, 477308950019044858, 90069356284196930, 8890771540965490, 807, 807, 21, 8266464388352834, 807, 807, 8969181474199858, 39, 21, 476223766174841274, 21, 225028437750798146, 845681328333084554, 21, 404460532015741226, 807, 807, 21, 21, 8925775700588626, 807, 21, 8302060197173842] ++ tail) = some tail from by
      intro tail
      rfl) suffix1497
  | decide +kernel

theorem ok_root_2_7_10_b15_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_11.l.l T2_7.r.l T3_2.r.l T4_7.r.r T5_10.r.r suffix1497 = some suffix1530 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_11.l.l T2_7.r.l T3_2.r.l T4_7.r.r T5_10.r.r ([0, 807, 1123801596282399170, 8064922108902130, 565821203490384610, 1052776585397737074, 1632795988688443138, 440559672009152666, 179, 807, 807, 39, 39, 39, 39, 39, 39, 944000349577931202, 1335268485809121738, 529959343260396210, 916802984571898530, 1308870835124369354, 1695600238895675394, 863269489992751402, 1236567182409767210, 807, 807, 142685105707322390, 646490473244486658, 807, 807, 539045595683306066, 1033799835040205402] ++ tail) = some tail from by
      intro tail
      rfl) suffix1530
  | decide +kernel

theorem ok_root_2_7_10_b15_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_11.l.l T2_7.r.l T3_2.r.r T4_7.r.l T5_10.r.l suffix1530 = some suffix1562 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_11.l.l T2_7.r.l T3_2.r.r T4_7.r.l T5_10.r.l ([0, 2642914419905540102, 807, 1968016461330903214, 2291678251350749334, 1, 1, 2517050935855525894, 2750772494452084742, 807, 807, 807, 807, 2894957369219198982, 3146662544344952838, 2454211200988917766, 2741870517919813638, 2480697511568732166, 1, 1769401663644234326, 2066059418021130846, 1, 5, 2579486870031298670, 807, 807, 1135, 807, 1135, 1135, 2210911962974384222, 2534538585793622110] ++ tail) = some tail from by
      intro tail
      rfl) suffix1562
  | decide +kernel

theorem ok_root_2_7_10_b15_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_11.l.l T2_7.r.l T3_2.r.r T4_7.r.l T5_10.r.r suffix1562 = some suffix1595 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_11.l.l T2_7.r.l T3_2.r.r T4_7.r.l T5_10.r.r ([0, 807, 1, 2678236620469039230, 3154660411333144702, 1, 1, 3029455338366242822, 3353055491419467782, 807, 807, 807, 807, 807, 3807338443587194886, 3101468754647289862, 3537439184970649606, 1, 1, 2416641706561630838, 2740118624377951094, 1, 1, 1, 1, 807, 807, 807, 807, 1, 1, 2930077765879197798, 3397485539937480830] ++ tail) = some tail from by
      intro tail
      rfl) suffix1595
  | decide +kernel

theorem ok_root_2_7_10_b15_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_11.l.l T2_7.r.l T3_2.r.r T4_7.r.r T5_10.r.l suffix1595 = some suffix1627 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_11.l.l T2_7.r.l T3_2.r.r T4_7.r.r T5_10.r.l ([0, 1283522463535018886, 1472366363942056718, 729580039820703194, 666530099687830898, 1914025947904823558, 2165805906883768526, 1346572738151363462, 1472506835293434614, 1166428624542749842, 807, 621493430114424530, 39, 1805939308117013006, 2021980517758398654, 1229478933451789426, 1265508056402047926, 1044559875419403426, 1309762749617665202, 306207288371181274, 737928879573612290, 1697493405694685822, 1940222202141995654, 1282943144349922450, 729580262811170114, 990226915275044186, 144112646025361346, 287841492641044466, 1481575354035335862, 1778250713470595782, 819652083710833970, 999427268017124642] ++ tail) = some tail from by
      intro tail
      rfl) suffix1627
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay11_07
