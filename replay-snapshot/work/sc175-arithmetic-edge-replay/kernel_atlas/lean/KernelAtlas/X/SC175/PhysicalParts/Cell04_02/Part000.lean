import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell04_02
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay04_02
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_4.v).add T2_2.v).add v.v) T1_4 T2_2 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix10 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([1361885139973446670, 0, 9, 9, 9, 2956974688254827082, 7285152584378202, 9, 9, 2182583477949458906] ++ tail) = some tail from by
      intro tail
      rfl) suffix10
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix10 = some suffix48 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([2631495189285313314, 1586260305116142622, 843366590058056998, 1234380700448647634, 9, 3225444341062593154, 3217575651168356954, 7144750015015026, 9, 7802983957223290, 0, 0, 1209981766672227266, 0, 0, 1777987347438284806, 13, 0, 1552053028296232190, 1660148215303564550, 269094576532074494, 1939292227522530414, 836411695993229022, 0, 2687191636562108422, 0, 13, 0, 1885266623719009630, 701400935585116158, 2155421029062061214, 1088683643484106710, 2524575460741139790, 1777558944951144446, 0, 0, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix48
  | decide +kernel

noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_4.v).add T2_2.v).add T3_2.v).add v.v) T1_4 T2_2 T3_2 v L5

theorem ok_root_2_0 : run_root_2 T4_0 suffix48 = some suffix48 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix48
  | decide +kernel

theorem ok_root_2_1 : run_root_2 T4_1 suffix48 = some suffix48 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix48
  | decide +kernel

theorem ok_root_2_2 : run_root_2 T4_2 suffix48 = some suffix48 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix48
  | decide +kernel

theorem ok_root_2_3 : run_root_2 T4_3 suffix48 = some suffix50 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_3 ([2693158945620683378, 3242974370047536182] ++ tail) = some tail from by
      intro tail
      rfl) suffix50
  | decide +kernel

theorem ok_root_2_4 : run_root_2 T4_4 suffix50 = some suffix50 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix50
  | decide +kernel

theorem ok_root_2_5 : run_root_2 T4_5 suffix50 = some suffix51 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_5 ([7452320995207194] ++ tail) = some tail from by
      intro tail
      rfl) suffix51
  | decide +kernel

theorem ok_root_2_6 : run_root_2 T4_6 suffix51 = some suffix57 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_6 ([0, 7804704884242082, 0, 7822074285904970, 7698937724376234, 8353482569937662] ++ tail) = some tail from by
      intro tail
      rfl) suffix57
  | decide +kernel

theorem ok_root_2_7 : run_root_2 T4_7 suffix57 = some suffix68 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_7 ([8221214169741162, 0, 8715850844255022, 0, 602733318210490374, 1813955395693187078, 7924246491189998, 260389395326758918, 7822906989417318, 0, 2011587316097469018] ++ tail) = some tail from by
      intro tail
      rfl) suffix68
  | decide +kernel

theorem ok_root_2_8 : run_root_2 T4_8 suffix68 = some suffix126 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_8 ([0, 1254885821726346494, 1443931452749983046, 7811649820855990, 0, 349495204194951166, 7601467014663214, 1858359375206214686, 881584030904303110, 8369590958472758, 0, 13, 1696396914706844602, 2479583445302200794, 1489292904541088610, 13, 2110560954481646186, 1966771222400756130, 13, 1831821563396761746, 13, 8114497007742590, 0, 2479530668769417530, 1106610081559206594, 224208037026462074, 2065551346462054850, 2605983302417196794, 1588886668447704794, 1053503670881473430, 2299984818125915994, 2255142335966090618, 0, 7931329310731082, 21, 116508656144178286, 21, 8282386533718586, 8704905265498090, 21, 8520865799530010, 972368508093650858, 8547004425234674, 513406301430666490, 21, 2065463385623677794, 1282303243106466902, 2038564933170326114, 566938987658967682, 0, 21, 8318511368812930, 2327303931345055750, 1, 0, 2290212358702361570, 13, 2497281184798280250] ++ tail) = some tail from by
      intro tail
      rfl) suffix126
  | decide +kernel

noncomputable def run_root_2_9 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_2.v).add T3_2.v).add T4_9.v).add v.v) T1_4 T2_2 T3_2 T4_9 v

theorem ok_root_2_9_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_2.l.v).add T4_9.l.v).add T5_0.l.v) T1_4.l T2_2.l T3_2.l T4_9.l T5_0.l suffix127 = some suffix136 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_2.l.v).add T4_9.l.v).add T5_0.l.v) T1_4.l T2_2.l T3_2.l T4_9.l T5_0.l ([0, 2605209245182868686, 1677766917427961854, 2181634132070637566, 2685966175119318310, 1587387405113262078, 3189555694138834830, 2190237084624723966, 2191036408439283254] ++ tail) = some tail from by
      intro tail
      rfl) suffix136
  | decide +kernel

theorem ok_root_2_9_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_2.l.v).add T4_9.l.v).add T5_0.r.v) T1_4.l T2_2.l T3_2.l T4_9.l T5_0.r suffix136 = some suffix137 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_2.l.v).add T4_9.l.v).add T5_0.r.v) T1_4.l T2_2.l T3_2.l T4_9.l T5_0.r ([340937567315714046] ++ tail) = some tail from by
      intro tail
      rfl) suffix137
  | decide +kernel

theorem ok_root_2_9_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_2.l.v).add T4_9.r.v).add T5_0.l.v) T1_4.l T2_2.l T3_2.l T4_9.r T5_0.l suffix137 = some suffix138 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_2.l.v).add T4_9.r.v).add T5_0.l.v) T1_4.l T2_2.l T3_2.l T4_9.r T5_0.l ([2559689849362972670] ++ tail) = some tail from by
      intro tail
      rfl) suffix138
  | decide +kernel

theorem ok_root_2_9_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_2.l.v).add T4_9.r.v).add T5_0.r.v) T1_4.l T2_2.l T3_2.l T4_9.r T5_0.r suffix138 = some suffix139 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_2.l.v).add T4_9.r.v).add T5_0.r.v) T1_4.l T2_2.l T3_2.l T4_9.r T5_0.r ([1560745485641084710] ++ tail) = some tail from by
      intro tail
      rfl) suffix139
  | decide +kernel

theorem ok_root_2_9_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_2.r.v).add T4_9.l.v).add T5_0.l.v) T1_4.l T2_2.l T3_2.r T4_9.l T5_0.l suffix139 = some suffix144 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_2.r.v).add T4_9.l.v).add T5_0.l.v) T1_4.l T2_2.l T3_2.r T4_9.l T5_0.l ([0, 2784570377722478014, 1442876830774738942, 2180750927671336958, 2190702156569345774] ++ tail) = some tail from by
      intro tail
      rfl) suffix144
  | decide +kernel

theorem ok_root_2_9_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_2.r.v).add T4_9.l.v).add T5_0.r.v) T1_4.l T2_2.l T3_2.r T4_9.l T5_0.r suffix144 = some suffix145 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_2.r.v).add T4_9.l.v).add T5_0.r.v) T1_4.l T2_2.l T3_2.r T4_9.l T5_0.r ([7241152515571406] ++ tail) = some tail from by
      intro tail
      rfl) suffix145
  | decide +kernel

theorem ok_root_2_9_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_2.r.v).add T4_9.r.v).add T5_0.l.v) T1_4.l T2_2.l T3_2.r T4_9.r T5_0.l suffix145 = some suffix146 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_2.r.v).add T4_9.r.v).add T5_0.l.v) T1_4.l T2_2.l T3_2.r T4_9.r T5_0.l ([2783230557486161910] ++ tail) = some tail from by
      intro tail
      rfl) suffix146
  | decide +kernel

theorem ok_root_2_9_0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_2.r.v).add T4_9.r.v).add T5_0.r.v) T1_4.l T2_2.l T3_2.r T4_9.r T5_0.r suffix146 = some suffix147 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_2.r.v).add T4_9.r.v).add T5_0.r.v) T1_4.l T2_2.l T3_2.r T4_9.r T5_0.r ([1577977890865217030] ++ tail) = some tail from by
      intro tail
      rfl) suffix147
  | decide +kernel

theorem ok_root_2_9_0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_2.l.v).add T4_9.l.v).add T5_0.l.v) T1_4.l T2_2.r T3_2.l T4_9.l T5_0.l suffix147 = some suffix148 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_2.l.v).add T4_9.l.v).add T5_0.l.v) T1_4.l T2_2.r T3_2.l T4_9.l T5_0.l ([2137503386804812894] ++ tail) = some tail from by
      intro tail
      rfl) suffix148
  | decide +kernel

theorem ok_root_2_9_0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_2.l.v).add T4_9.l.v).add T5_0.r.v) T1_4.l T2_2.r T3_2.l T4_9.l T5_0.r suffix148 = some suffix149 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_2.l.v).add T4_9.l.v).add T5_0.r.v) T1_4.l T2_2.r T3_2.l T4_9.l T5_0.r ([1142959933679820710] ++ tail) = some tail from by
      intro tail
      rfl) suffix149
  | decide +kernel

theorem ok_root_2_9_0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_2.l.v).add T4_9.r.v).add T5_0.l.v) T1_4.l T2_2.r T3_2.l T4_9.r T5_0.l suffix149 = some suffix149 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_2.l.v).add T4_9.r.v).add T5_0.l.v) T1_4.l T2_2.r T3_2.l T4_9.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix149
  | decide +kernel

theorem ok_root_2_9_0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_2.l.v).add T4_9.r.v).add T5_0.r.v) T1_4.l T2_2.r T3_2.l T4_9.r T5_0.r suffix149 = some suffix149 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_2.l.v).add T4_9.r.v).add T5_0.r.v) T1_4.l T2_2.r T3_2.l T4_9.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix149
  | decide +kernel

theorem ok_root_2_9_0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_2.r.v).add T4_9.l.v).add T5_0.l.v) T1_4.l T2_2.r T3_2.r T4_9.l T5_0.l suffix149 = some suffix149 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_2.r.v).add T4_9.l.v).add T5_0.l.v) T1_4.l T2_2.r T3_2.r T4_9.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix149
  | decide +kernel

theorem ok_root_2_9_0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_2.r.v).add T4_9.l.v).add T5_0.r.v) T1_4.l T2_2.r T3_2.r T4_9.l T5_0.r suffix149 = some suffix150 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_2.r.v).add T4_9.l.v).add T5_0.r.v) T1_4.l T2_2.r T3_2.r T4_9.l T5_0.r ([1160592767177211350] ++ tail) = some tail from by
      intro tail
      rfl) suffix150
  | decide +kernel

theorem ok_root_2_9_0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_2.r.v).add T4_9.r.v).add T5_0.l.v) T1_4.l T2_2.r T3_2.r T4_9.r T5_0.l suffix150 = some suffix150 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_2.r.v).add T4_9.r.v).add T5_0.l.v) T1_4.l T2_2.r T3_2.r T4_9.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix150
  | decide +kernel

theorem ok_root_2_9_0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_2.r.v).add T4_9.r.v).add T5_0.r.v) T1_4.l T2_2.r T3_2.r T4_9.r T5_0.r suffix150 = some suffix150 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_2.r.v).add T4_9.r.v).add T5_0.r.v) T1_4.l T2_2.r T3_2.r T4_9.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix150
  | decide +kernel

theorem ok_root_2_9_0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_2.l.v).add T4_9.l.v).add T5_0.l.v) T1_4.r T2_2.l T3_2.l T4_9.l T5_0.l suffix150 = some suffix273 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_2.l.v).add T4_9.l.v).add T5_0.l.v) T1_4.r T2_2.l T3_2.l T4_9.l T5_0.l ([0, 13, 1939283430934867262, 2938370064558951534, 2290080416149671830, 2740422787514403578, 1813068292109110630, 3100147807348096174, 0, 1447, 1447, 1, 1, 387, 2333908894493708286, 3306061307042815998, 2549835609223663614, 3743401690703666910, 2892424684764446718, 1, 3896233806813716294, 2919270502360252414, 3868913742947057662, 3027128598633037822, 387, 1447, 1447, 1447, 387, 387, 387, 387, 1447, 1447, 1447, 1447, 387, 387, 387, 1447, 13, 2614471530715929862, 13, 2371479461405268866, 13, 2731318830280547638, 13, 2164683315140365034, 13, 2434538652582792374, 2794773846659115314, 0, 387, 1447, 387, 1447, 387, 387, 387, 387, 13, 13, 1447, 1447, 387, 387, 387, 387, 387, 2165734449393001350, 387, 1447, 387, 387, 387, 387, 13, 1447, 1447, 387, 387, 387, 387, 3064567611567868570, 0, 387, 1447, 1447, 1447, 387, 387, 387, 387, 1447, 1447, 1447, 1447, 387, 387, 387, 387, 387, 1447, 1447, 1447, 387, 387, 387, 243, 1447, 1447, 1447, 1447, 387, 387, 387, 387, 13, 13, 13, 2515814552292952434, 13, 2776689078768192210] ++ tail) = some tail from by
      intro tail
      rfl) suffix273
  | decide +kernel

theorem ok_root_2_9_0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_2.l.v).add T4_9.l.v).add T5_0.r.v) T1_4.r T2_2.l T3_2.l T4_9.l T5_0.r suffix273 = some suffix386 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_2.l.v).add T4_9.l.v).add T5_0.r.v) T1_4.r T2_2.l T3_2.l T4_9.l T5_0.r ([0, 503198846728785918, 1263630420992716798, 79808087382945790, 7655110819704230, 0, 1, 1, 1523635663245873150, 1, 1, 1, 2037080440366084094, 2027932649626734590, 1334695739579903998, 2315903678347390974, 1447, 1447, 1447, 1447, 1447, 1447, 1447, 1447, 1447, 1447, 1447, 1447, 1447, 1447, 1447, 1447, 178431522483679230, 1336258477058825902, 1786161360102670334, 1061574083947732758, 7940141312921406, 1740888169797451774, 772949871432527870, 575867022762790454, 1183136588413071358, 143066083788042238, 8668822850809190, 8090251748387834, 0, 1447, 1447, 1447, 1447, 387, 1447, 1447, 1447, 1447, 1447, 1447, 1447, 1447, 1019, 1447, 1447, 1447, 1447, 1447, 1447, 387, 1447, 387, 1447, 1447, 1447, 1447, 1447, 387, 1019, 1447, 1447, 7822228038594302, 1723656006689123250, 2002597708039024014, 1579677158072060658, 8572872417668342, 0, 1447, 1447, 1447, 1447, 1019, 1019, 1447, 1447, 13, 3379388575219629462, 1019, 1019, 1447, 1019, 1447, 1019, 1447, 1447, 1019, 1019, 1447, 1019, 13, 1447, 1447, 1019, 1019, 1019, 1019, 395398873380081662] ++ tail) = some tail from by
      intro tail
      rfl) suffix386
  | decide +kernel

theorem ok_root_2_9_0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_2.l.v).add T4_9.r.v).add T5_0.l.v) T1_4.r T2_2.l T3_2.l T4_9.r T5_0.l suffix386 = some suffix435 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_2.l.v).add T4_9.r.v).add T5_0.l.v) T1_4.r T2_2.l T3_2.l T4_9.r T5_0.l ([0, 3352147075921841750, 2703849284300443646, 3671203359852076894, 2757417877268951038, 3280054296476532710, 3244500490086124654, 2839326056801349462, 3154015758919782398, 3473770654659808422, 0, 1447, 1447, 3616844642448875518, 243, 387, 243, 243, 243, 1447, 1447, 4265256529075879934, 3472958195514867710, 1447, 1447, 4283060018912935934, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 4157275460351201238, 3261579186101735422, 2974636355703712934, 13, 3163514861052320950, 3770735549794811806] ++ tail) = some tail from by
      intro tail
      rfl) suffix435
  | decide +kernel

theorem ok_root_2_9_0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_2.l.v).add T4_9.r.v).add T5_0.r.v) T1_4.r T2_2.l T3_2.l T4_9.r T5_0.r suffix435 = some suffix503 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_2.l.v).add T4_9.r.v).add T5_0.r.v) T1_4.r T2_2.l T3_2.l T4_9.r T5_0.r ([0, 1857569439246241790, 1830205163154288638, 1024527838778175486, 2334730650075119614, 1533486754142228438, 1875926370511441918, 1007084576970379262, 0, 1447, 1447, 1, 1447, 1447, 243, 1, 1447, 1447, 1, 1447, 1447, 243, 1447, 243, 1447, 243, 243, 243, 243, 243, 243, 243, 1447, 243, 243, 243, 243, 243, 243, 1435476078026174462, 2379398018683031550, 1605272262780915710, 2416497950297354238, 0, 1447, 1447, 1447, 1447, 1447, 1447, 1447, 1447, 1447, 1447, 243, 1447, 243, 1447, 243, 243, 1447, 1447, 1447, 243, 1447, 1416797329228705790, 2901946614231666686, 2082723512700973054] ++ tail) = some tail from by
      intro tail
      rfl) suffix503
  | decide +kernel

theorem ok_root_2_9_0_b20_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_4.r.l T2_2.l.l T3_2.r.l T4_9.l.l T5_0.l.l suffix504 = some suffix505 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_4.r.l T2_2.l.l T3_2.r.l T4_9.l.l T5_0.l.l ([2821250086270548650] ++ tail) = some tail from by
      intro tail
      rfl) suffix505
  | decide +kernel

theorem ok_root_2_9_0_b20_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_4.r.l T2_2.l.l T3_2.r.l T4_9.l.l T5_0.l.r suffix505 = some suffix537 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_4.r.l T2_2.l.l T3_2.r.l T4_9.l.l T5_0.l.r ([0, 387, 387, 387, 387, 387, 387, 387, 387, 387, 2523783811167051318, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387] ++ tail) = some tail from by
      intro tail
      rfl) suffix537
  | decide +kernel

theorem ok_root_2_9_0_b20_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_4.r.l T2_2.l.l T3_2.r.l T4_9.l.r T5_0.l.l suffix537 = some suffix538 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_4.r.l T2_2.l.l T3_2.r.l T4_9.l.r T5_0.l.l ([3333776435930578190] ++ tail) = some tail from by
      intro tail
      rfl) suffix538
  | decide +kernel

theorem ok_root_2_9_0_b20_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_4.r.l T2_2.l.l T3_2.r.l T4_9.l.r T5_0.l.r suffix538 = some suffix570 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_4.r.l T2_2.l.l T3_2.r.l T4_9.l.r T5_0.l.r ([0, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 3053983199445336062, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387] ++ tail) = some tail from by
      intro tail
      rfl) suffix570
  | decide +kernel

theorem ok_root_2_9_0_b20_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_4.r.l T2_2.l.l T3_2.r.r T4_9.l.l T5_0.l.l suffix570 = some suffix571 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_4.r.l T2_2.l.l T3_2.r.r T4_9.l.l T5_0.l.l ([2928967041362221610] ++ tail) = some tail from by
      intro tail
      rfl) suffix571
  | decide +kernel

theorem ok_root_2_9_0_b20_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_4.r.l T2_2.l.l T3_2.r.r T4_9.l.l T5_0.l.r suffix571 = some suffix582 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_4.r.l T2_2.l.l T3_2.r.r T4_9.l.l T5_0.l.r ([0, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387] ++ tail) = some tail from by
      intro tail
      rfl) suffix582
  | decide +kernel

theorem ok_root_2_9_0_b20_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_4.r.l T2_2.l.l T3_2.r.r T4_9.l.r T5_0.l.l suffix582 = some suffix583 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_4.r.l T2_2.l.l T3_2.r.r T4_9.l.r T5_0.l.l ([3724578052554874302] ++ tail) = some tail from by
      intro tail
      rfl) suffix583
  | decide +kernel

theorem ok_root_2_9_0_b20_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_4.r.l T2_2.l.l T3_2.r.r T4_9.l.r T5_0.l.r suffix583 = some suffix601 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_4.r.l T2_2.l.l T3_2.r.r T4_9.l.r T5_0.l.r ([0, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387] ++ tail) = some tail from by
      intro tail
      rfl) suffix601
  | decide +kernel

theorem ok_root_2_9_0_b20_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_4.r.l T2_2.l.r T3_2.r.l T4_9.l.l T5_0.l.l suffix601 = some suffix602 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_4.r.l T2_2.l.r T3_2.r.l T4_9.l.l T5_0.l.l ([2983573186784934370] ++ tail) = some tail from by
      intro tail
      rfl) suffix602
  | decide +kernel

theorem ok_root_2_9_0_b20_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_4.r.l T2_2.l.r T3_2.r.l T4_9.l.l T5_0.l.r suffix602 = some suffix603 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_4.r.l T2_2.l.r T3_2.r.l T4_9.l.l T5_0.l.r ([2407385113021528874] ++ tail) = some tail from by
      intro tail
      rfl) suffix603
  | decide +kernel

theorem ok_root_2_9_0_b20_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_4.r.l T2_2.l.r T3_2.r.l T4_9.l.r T5_0.l.l suffix603 = some suffix604 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_4.r.l T2_2.l.r T3_2.r.l T4_9.l.r T5_0.l.l ([3325345380777138994] ++ tail) = some tail from by
      intro tail
      rfl) suffix604
  | decide +kernel

theorem ok_root_2_9_0_b20_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_4.r.l T2_2.l.r T3_2.r.l T4_9.l.r T5_0.l.r suffix604 = some suffix605 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_4.r.l T2_2.l.r T3_2.r.l T4_9.l.r T5_0.l.r ([2884062985355722118] ++ tail) = some tail from by
      intro tail
      rfl) suffix605
  | decide +kernel

theorem ok_root_2_9_0_b20_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_4.r.l T2_2.l.r T3_2.r.r T4_9.l.l T5_0.l.l suffix605 = some suffix605 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_4.r.l T2_2.l.r T3_2.r.r T4_9.l.l T5_0.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix605
  | decide +kernel

theorem ok_root_2_9_0_b20_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_4.r.l T2_2.l.r T3_2.r.r T4_9.l.l T5_0.l.r suffix605 = some suffix606 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_4.r.l T2_2.l.r T3_2.r.r T4_9.l.l T5_0.l.r ([2416216390223379106] ++ tail) = some tail from by
      intro tail
      rfl) suffix606
  | decide +kernel

theorem ok_root_2_9_0_b20_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_4.r.l T2_2.l.r T3_2.r.r T4_9.l.r T5_0.l.l suffix606 = some suffix606 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_4.r.l T2_2.l.r T3_2.r.r T4_9.l.r T5_0.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix606
  | decide +kernel

theorem ok_root_2_9_0_b20_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_4.r.l T2_2.l.r T3_2.r.r T4_9.l.r T5_0.l.r suffix606 = some suffix607 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_4.r.l T2_2.l.r T3_2.r.r T4_9.l.r T5_0.l.r ([3000681921433828646] ++ tail) = some tail from by
      intro tail
      rfl) suffix607
  | decide +kernel

theorem ok_root_2_9_0_b20_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_4.r.r T2_2.l.l T3_2.r.l T4_9.l.l T5_0.l.l suffix607 = some suffix629 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_4.r.r T2_2.l.l T3_2.r.l T4_9.l.l T5_0.l.l ([0, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387] ++ tail) = some tail from by
      intro tail
      rfl) suffix629
  | decide +kernel

theorem ok_root_2_9_0_b20_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_4.r.r T2_2.l.l T3_2.r.l T4_9.l.l T5_0.l.r suffix629 = some suffix662 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_4.r.r T2_2.l.l T3_2.r.l T4_9.l.l T5_0.l.r ([0, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387] ++ tail) = some tail from by
      intro tail
      rfl) suffix662
  | decide +kernel

theorem ok_root_2_9_0_b20_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_4.r.r T2_2.l.l T3_2.r.l T4_9.l.r T5_0.l.l suffix662 = some suffix695 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_4.r.r T2_2.l.l T3_2.r.l T4_9.l.r T5_0.l.l ([0, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387] ++ tail) = some tail from by
      intro tail
      rfl) suffix695
  | decide +kernel

theorem ok_root_2_9_0_b20_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_4.r.r T2_2.l.l T3_2.r.l T4_9.l.r T5_0.l.r suffix695 = some suffix728 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_4.r.r T2_2.l.l T3_2.r.l T4_9.l.r T5_0.l.r ([0, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387] ++ tail) = some tail from by
      intro tail
      rfl) suffix728
  | decide +kernel

theorem ok_root_2_9_0_b20_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_4.r.r T2_2.l.l T3_2.r.r T4_9.l.l T5_0.l.l suffix728 = some suffix734 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_4.r.r T2_2.l.l T3_2.r.r T4_9.l.l T5_0.l.l ([0, 387, 387, 387, 387, 387] ++ tail) = some tail from by
      intro tail
      rfl) suffix734
  | decide +kernel

theorem ok_root_2_9_0_b20_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_4.r.r T2_2.l.l T3_2.r.r T4_9.l.l T5_0.l.r suffix734 = some suffix763 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_4.r.r T2_2.l.l T3_2.r.r T4_9.l.l T5_0.l.r ([0, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 123, 387, 387, 387, 387, 387, 387, 123] ++ tail) = some tail from by
      intro tail
      rfl) suffix763
  | decide +kernel

theorem ok_root_2_9_0_b20_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_4.r.r T2_2.l.l T3_2.r.r T4_9.l.r T5_0.l.l suffix763 = some suffix785 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_4.r.r T2_2.l.l T3_2.r.r T4_9.l.r T5_0.l.l ([0, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387] ++ tail) = some tail from by
      intro tail
      rfl) suffix785
  | decide +kernel

theorem ok_root_2_9_0_b20_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_4.r.r T2_2.l.l T3_2.r.r T4_9.l.r T5_0.l.r suffix785 = some suffix818 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_4.r.r T2_2.l.l T3_2.r.r T4_9.l.r T5_0.l.r ([0, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 123, 387, 123, 387, 387, 387, 387, 387, 123, 387, 123] ++ tail) = some tail from by
      intro tail
      rfl) suffix818
  | decide +kernel

theorem ok_root_2_9_0_b20_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_4.r.r T2_2.l.r T3_2.r.l T4_9.l.l T5_0.l.l suffix818 = some suffix819 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_4.r.r T2_2.l.r T3_2.r.l T4_9.l.l T5_0.l.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix819
  | decide +kernel

theorem ok_root_2_9_0_b20_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_4.r.r T2_2.l.r T3_2.r.l T4_9.l.l T5_0.l.r suffix819 = some suffix820 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_4.r.r T2_2.l.r T3_2.r.l T4_9.l.l T5_0.l.r ([2560850548583618682] ++ tail) = some tail from by
      intro tail
      rfl) suffix820
  | decide +kernel

theorem ok_root_2_9_0_b20_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_4.r.r T2_2.l.r T3_2.r.l T4_9.l.r T5_0.l.l suffix820 = some suffix821 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_4.r.r T2_2.l.r T3_2.r.l T4_9.l.r T5_0.l.l ([3262708402827073874] ++ tail) = some tail from by
      intro tail
      rfl) suffix821
  | decide +kernel

theorem ok_root_2_9_0_b20_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_4.r.r T2_2.l.r T3_2.r.l T4_9.l.r T5_0.l.r suffix821 = some suffix854 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_4.r.r T2_2.l.r T3_2.r.l T4_9.l.r T5_0.l.r ([0, 387, 387, 387, 387, 387, 387, 387, 387, 387, 3537331222604085458, 13, 3789066608278411954, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387] ++ tail) = some tail from by
      intro tail
      rfl) suffix854
  | decide +kernel

theorem ok_root_2_9_0_b20_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_4.r.r T2_2.l.r T3_2.r.r T4_9.l.l T5_0.l.l suffix854 = some suffix855 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_4.r.r T2_2.l.r T3_2.r.r T4_9.l.l T5_0.l.l ([3154938671412680474] ++ tail) = some tail from by
      intro tail
      rfl) suffix855
  | decide +kernel

theorem ok_root_2_9_0_b20_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_4.r.r T2_2.l.r T3_2.r.r T4_9.l.l T5_0.l.r suffix855 = some suffix871 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_4.r.r T2_2.l.r T3_2.r.r T4_9.l.l T5_0.l.r ([0, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 123, 387, 387, 387, 387] ++ tail) = some tail from by
      intro tail
      rfl) suffix871
  | decide +kernel

theorem ok_root_2_9_0_b20_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_4.r.r T2_2.l.r T3_2.r.r T4_9.l.r T5_0.l.l suffix871 = some suffix872 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_4.r.r T2_2.l.r T3_2.r.r T4_9.l.r T5_0.l.l ([3492145693185038482] ++ tail) = some tail from by
      intro tail
      rfl) suffix872
  | decide +kernel

theorem ok_root_2_9_0_b20_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_4.r.r T2_2.l.r T3_2.r.r T4_9.l.r T5_0.l.r suffix872 = some suffix899 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_4.r.r T2_2.l.r T3_2.r.r T4_9.l.r T5_0.l.r ([0, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 123, 387, 123, 387, 387, 387, 387, 387, 387, 387] ++ tail) = some tail from by
      intro tail
      rfl) suffix899
  | decide +kernel

theorem ok_root_2_9_0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_2.r.v).add T4_9.l.v).add T5_0.l.v) T1_4.r T2_2.l T3_2.r T4_9.l T5_0.l suffix503 = some suffix899 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_2.l T3_2.r T4_9.l T5_0.l suffix504 = some suffix899
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix607)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix601)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix570)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix537)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix505)
            · exact ok_root_2_9_0_b20_b0
            · exact ok_root_2_9_0_b20_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix538)
            · exact ok_root_2_9_0_b20_b2
            · exact ok_root_2_9_0_b20_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix582)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix571)
            · exact ok_root_2_9_0_b20_b4
            · exact ok_root_2_9_0_b20_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix583)
            · exact ok_root_2_9_0_b20_b6
            · exact ok_root_2_9_0_b20_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix605)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix603)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix602)
            · exact ok_root_2_9_0_b20_b8
            · exact ok_root_2_9_0_b20_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix604)
            · exact ok_root_2_9_0_b20_b10
            · exact ok_root_2_9_0_b20_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix606)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix605)
            · exact ok_root_2_9_0_b20_b12
            · exact ok_root_2_9_0_b20_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix606)
            · exact ok_root_2_9_0_b20_b14
            · exact ok_root_2_9_0_b20_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix818)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix728)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix662)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix629)
            · exact ok_root_2_9_0_b20_b16
            · exact ok_root_2_9_0_b20_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix695)
            · exact ok_root_2_9_0_b20_b18
            · exact ok_root_2_9_0_b20_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix763)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix734)
            · exact ok_root_2_9_0_b20_b20
            · exact ok_root_2_9_0_b20_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix785)
            · exact ok_root_2_9_0_b20_b22
            · exact ok_root_2_9_0_b20_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix854)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix820)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix819)
            · exact ok_root_2_9_0_b20_b24
            · exact ok_root_2_9_0_b20_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix821)
            · exact ok_root_2_9_0_b20_b26
            · exact ok_root_2_9_0_b20_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix871)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix855)
            · exact ok_root_2_9_0_b20_b28
            · exact ok_root_2_9_0_b20_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix872)
            · exact ok_root_2_9_0_b20_b30
            · exact ok_root_2_9_0_b20_b31

theorem ok_root_2_9_0_b21_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.r.l.v) T1_4.r.l T2_2.l.l T3_2.r.l T4_9.l.l T5_0.r.l suffix900 = some suffix901 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.r.l.v) T1_4.r.l T2_2.l.l T3_2.r.l T4_9.l.l T5_0.r.l ([7487263389494870] ++ tail) = some tail from by
      intro tail
      rfl) suffix901
  | decide +kernel

theorem ok_root_2_9_0_b21_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.r.r.v) T1_4.r.l T2_2.l.l T3_2.r.l T4_9.l.l T5_0.r.r suffix901 = some suffix902 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.r.r.v) T1_4.r.l T2_2.l.l T3_2.r.l T4_9.l.l T5_0.r.r ([7514665422777494] ++ tail) = some tail from by
      intro tail
      rfl) suffix902
  | decide +kernel

theorem ok_root_2_9_0_b21_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.r.l.v) T1_4.r.l T2_2.l.l T3_2.r.l T4_9.l.r T5_0.r.l suffix902 = some suffix903 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.r.l.v) T1_4.r.l T2_2.l.l T3_2.r.l T4_9.l.r T5_0.r.l ([465838540676263934] ++ tail) = some tail from by
      intro tail
      rfl) suffix903
  | decide +kernel

theorem ok_root_2_9_0_b21_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.r.r.v) T1_4.r.l T2_2.l.l T3_2.r.l T4_9.l.r T5_0.r.r suffix903 = some suffix904 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.r.r.v) T1_4.r.l T2_2.l.l T3_2.r.l T4_9.l.r T5_0.r.r ([7075246593085318] ++ tail) = some tail from by
      intro tail
      rfl) suffix904
  | decide +kernel

theorem ok_root_2_9_0_b21_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.r.l.v) T1_4.r.l T2_2.l.l T3_2.r.r T4_9.l.l T5_0.r.l suffix904 = some suffix916 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.r.l.v) T1_4.r.l T2_2.l.l T3_2.r.r T4_9.l.l T5_0.r.l ([0, 387, 1469425066737356798, 387, 387, 387, 387, 387, 387, 21, 387, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix916
  | decide +kernel

theorem ok_root_2_9_0_b21_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.r.r.v) T1_4.r.l T2_2.l.l T3_2.r.r T4_9.l.l T5_0.r.r suffix916 = some suffix917 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.r.r.v) T1_4.r.l T2_2.l.l T3_2.r.r T4_9.l.l T5_0.r.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix917
  | decide +kernel

theorem ok_root_2_9_0_b21_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.r.l.v) T1_4.r.l T2_2.l.l T3_2.r.r T4_9.l.r T5_0.r.l suffix917 = some suffix918 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.r.l.v) T1_4.r.l T2_2.l.l T3_2.r.r T4_9.l.r T5_0.r.l ([5649502618746378] ++ tail) = some tail from by
      intro tail
      rfl) suffix918
  | decide +kernel

theorem ok_root_2_9_0_b21_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.r.r.v) T1_4.r.l T2_2.l.l T3_2.r.r T4_9.l.r T5_0.r.r suffix918 = some suffix919 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.r.r.v) T1_4.r.l T2_2.l.l T3_2.r.r T4_9.l.r T5_0.r.r ([6846861749243486] ++ tail) = some tail from by
      intro tail
      rfl) suffix919
  | decide +kernel

theorem ok_root_2_9_0_b21_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.r.l.v) T1_4.r.l T2_2.l.r T3_2.r.l T4_9.l.l T5_0.r.l suffix919 = some suffix920 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.r.l.v) T1_4.r.l T2_2.l.r T3_2.r.l T4_9.l.l T5_0.r.l ([584219014427836278] ++ tail) = some tail from by
      intro tail
      rfl) suffix920
  | decide +kernel

theorem ok_root_2_9_0_b21_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.r.r.v) T1_4.r.l T2_2.l.r T3_2.r.l T4_9.l.l T5_0.r.r suffix920 = some suffix921 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.r.r.v) T1_4.r.l T2_2.l.r T3_2.r.l T4_9.l.l T5_0.r.r ([7760328270859718] ++ tail) = some tail from by
      intro tail
      rfl) suffix921
  | decide +kernel

theorem ok_root_2_9_0_b21_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.r.l.v) T1_4.r.l T2_2.l.r T3_2.r.l T4_9.l.r T5_0.r.l suffix921 = some suffix922 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.r.l.v) T1_4.r.l T2_2.l.r T3_2.r.l T4_9.l.r T5_0.r.l ([1659480723745742846] ++ tail) = some tail from by
      intro tail
      rfl) suffix922
  | decide +kernel

theorem ok_root_2_9_0_b21_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.r.r.v) T1_4.r.l T2_2.l.r T3_2.r.l T4_9.l.r T5_0.r.r suffix922 = some suffix923 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.r.r.v) T1_4.r.l T2_2.l.r T3_2.r.l T4_9.l.r T5_0.r.r ([529562441154940926] ++ tail) = some tail from by
      intro tail
      rfl) suffix923
  | decide +kernel

theorem ok_root_2_9_0_b21_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.r.l.v) T1_4.r.l T2_2.l.r T3_2.r.r T4_9.l.l T5_0.r.l suffix923 = some suffix924 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.r.l.v) T1_4.r.l T2_2.l.r T3_2.r.r T4_9.l.l T5_0.r.l ([583894529673788662] ++ tail) = some tail from by
      intro tail
      rfl) suffix924
  | decide +kernel

theorem ok_root_2_9_0_b21_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.r.r.v) T1_4.r.l T2_2.l.r T3_2.r.r T4_9.l.l T5_0.r.r suffix924 = some suffix925 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.r.r.v) T1_4.r.l T2_2.l.r T3_2.r.r T4_9.l.l T5_0.r.r ([7584878890445894] ++ tail) = some tail from by
      intro tail
      rfl) suffix925
  | decide +kernel

theorem ok_root_2_9_0_b21_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.r.l.v) T1_4.r.l T2_2.l.r T3_2.r.r T4_9.l.r T5_0.r.l suffix925 = some suffix926 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.r.l.v) T1_4.r.l T2_2.l.r T3_2.r.r T4_9.l.r T5_0.r.l ([1596035118789336862] ++ tail) = some tail from by
      intro tail
      rfl) suffix926
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay04_02
