import MUB6Joint.FirstArithmetic.Parts.Slab05_06.Part003

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab05_06
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_10_7 : run_root_10 T4_7 suffix2478 = some suffix2478 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2478
  | decide +kernel

theorem ok_root_10_8 : run_root_10 T4_8 suffix2478 = some suffix2516 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_8 ([0, 2425816443058491398, 2939358587656491014, 2488937017607344134, 0, 1840674308138299398, 485711314442785222, 1687766810412507142, 17, 0, 2732439286744879294, 17, 2714433534054895902, 2210144776303416102, 2507562379802734598, 17, 1516718118594942266, 1841390231523135494, 17, 0, 9, 21, 2309118565749624838, 1561780787269865854, 1183961954646429702, 1124922698699436670, 8083170969277546, 1309789622411689990, 8486858629268454, 0, 2678422080222925230, 2039029800407929838, 1553502877849227646, 1759823923857331482, 926843148515153642, 1499695845008032190, 171134615658415610, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2516
  | decide +kernel

noncomputable def run_root_10_9 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_5.v).add T2_6.v).add T3_10.v).add T4_9.v).add v.v) T1_5 T2_6 T3_10 T4_9 v

theorem ok_root_10_9_0 : run_root_10_9 T5_0 suffix2516 = some suffix2516 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_9 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2516
  | decide +kernel

theorem ok_root_10_9_1 : run_root_10_9 T5_1 suffix2516 = some suffix2516 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_9 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2516
  | decide +kernel

theorem ok_root_10_9_2 : run_root_10_9 T5_2 suffix2516 = some suffix2516 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_9 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2516
  | decide +kernel

theorem ok_root_10_9_3 : run_root_10_9 T5_3 suffix2516 = some suffix2516 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_9 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2516
  | decide +kernel

theorem ok_root_10_9_4 : run_root_10_9 T5_4 suffix2516 = some suffix2529 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_9 T5_4 ([0, 2596636414797144070, 3137112174486220806, 3424964172236390406, 1, 0, 2857906538344914950, 1, 0, 3254258258156425222, 3343925716114857990, 3924933696440537094, 3717143805373882374] ++ tail) = some tail from by
      intro tail
      rfl) suffix2529
  | decide +kernel

theorem ok_root_10_9_5_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_10.l.v).add T4_9.l.v).add T5_5.l.v) T1_5.l T2_6.l T3_10.l T4_9.l T5_5.l suffix2530 = some suffix2550 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_10.l.v).add T4_9.l.v).add T5_5.l.v) T1_5.l T2_6.l T3_10.l T4_9.l T5_5.l ([0, 1, 1948654999731728390, 2560959547557269510, 2164942191225892870, 1, 2380754298856116230, 1975913842765352966, 1, 1786463969419751430, 1, 1984252899727925254, 1687534001793966086, 2533885190481891334, 2002759931295813638, 2677657330737307654, 2245479330422312966, 1, 1822800277389873158, 2065598849993711622] ++ tail) = some tail from by
      intro tail
      rfl) suffix2550
  | decide +kernel

theorem ok_root_10_9_5_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_10.l.v).add T4_9.l.v).add T5_5.r.v) T1_5.l T2_6.l T3_10.l T4_9.l T5_5.r suffix2550 = some suffix2555 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_10.l.v).add T4_9.l.v).add T5_5.r.v) T1_5.l T2_6.l T3_10.l T4_9.l T5_5.r ([0, 998901915238617454, 1336060558286041518, 603068709800062982, 980799383498039302] ++ tail) = some tail from by
      intro tail
      rfl) suffix2555
  | decide +kernel

theorem ok_root_10_9_5_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_10.l.v).add T4_9.r.v).add T5_5.l.v) T1_5.l T2_6.l T3_10.l T4_9.r T5_5.l suffix2555 = some suffix2556 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_10.l.v).add T4_9.r.v).add T5_5.l.v) T1_5.l T2_6.l T3_10.l T4_9.r T5_5.l ([2451721810827501582] ++ tail) = some tail from by
      intro tail
      rfl) suffix2556
  | decide +kernel

theorem ok_root_10_9_5_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_10.l.v).add T4_9.r.v).add T5_5.r.v) T1_5.l T2_6.l T3_10.l T4_9.r T5_5.r suffix2556 = some suffix2556 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_10.l.v).add T4_9.r.v).add T5_5.r.v) T1_5.l T2_6.l T3_10.l T4_9.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2556
  | decide +kernel

theorem ok_root_10_9_5_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_10.r.v).add T4_9.l.v).add T5_5.l.v) T1_5.l T2_6.l T3_10.r T4_9.l T5_5.l suffix2556 = some suffix2557 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_10.r.v).add T4_9.l.v).add T5_5.l.v) T1_5.l T2_6.l T3_10.r T4_9.l T5_5.l ([1966642455551541254] ++ tail) = some tail from by
      intro tail
      rfl) suffix2557
  | decide +kernel

theorem ok_root_10_9_5_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_10.r.v).add T4_9.l.v).add T5_5.r.v) T1_5.l T2_6.l T3_10.r T4_9.l T5_5.r suffix2557 = some suffix2558 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_10.r.v).add T4_9.l.v).add T5_5.r.v) T1_5.l T2_6.l T3_10.r T4_9.l T5_5.r ([657058526842806278] ++ tail) = some tail from by
      intro tail
      rfl) suffix2558
  | decide +kernel

theorem ok_root_10_9_5_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_10.r.v).add T4_9.r.v).add T5_5.l.v) T1_5.l T2_6.l T3_10.r T4_9.r T5_5.l suffix2558 = some suffix2558 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_10.r.v).add T4_9.r.v).add T5_5.l.v) T1_5.l T2_6.l T3_10.r T4_9.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2558
  | decide +kernel

theorem ok_root_10_9_5_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_10.r.v).add T4_9.r.v).add T5_5.r.v) T1_5.l T2_6.l T3_10.r T4_9.r T5_5.r suffix2558 = some suffix2558 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_10.r.v).add T4_9.r.v).add T5_5.r.v) T1_5.l T2_6.l T3_10.r T4_9.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2558
  | decide +kernel

theorem ok_root_10_9_5_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_10.l.v).add T4_9.l.v).add T5_5.l.v) T1_5.l T2_6.r T3_10.l T4_9.l T5_5.l suffix2558 = some suffix2700 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_10.l.v).add T4_9.l.v).add T5_5.l.v) T1_5.l T2_6.r T3_10.l T4_9.l T5_5.l ([0, 2894305059116781574, 2534325209830265030, 3047110752462475270, 2813223051234553862, 1, 2264350892726161414, 1, 2534201814946910214, 3290665596236075254, 5, 3547115786873450502, 3362802745403773206, 3119774877612421126, 17, 3290586224842911750, 3128962744050012166, 2912284221823569926, 2408162804763726134, 3064984404994338822, 0, 2930122741179363334, 13, 13, 2804136116096962566, 2309083707191365638, 1, 13, 3218467363527921670, 2741376511947837734, 3317089312835366918, 3065450327400075270, 2615535104197513222, 3164116248607813638, 2804083953345687558, 2939050749902598150, 2353917814374576134, 3055660735218630662, 13, 2804092075577831430, 2200979749810507782, 2920754824583815174, 2407503458015977478, 3272448922089721862, 2687262896185938326, 3379998953017462790, 3010863057925885958, 3101452633153024006, 2552519859560812550, 3218062635632168966, 2767949663398744070, 2669265424302845958, 2111298814177939462, 2849040016189128710, 0, 1, 2237122595273879558, 1, 2948444508998397958, 2498520369443860486, 1, 2678132379541778438, 1, 17, 1, 1, 2138060961373564934, 1, 2326658206271823878, 2129128258284863494, 1, 2975474774090526726, 2426533054073212934, 3092119952368541702, 2633043580990525446, 1, 2381558329744568326, 1, 2570142397666402310, 3326667807491363166, 2813407051919659942, 3664086133249470470, 0, 5, 5, 3645983898221318150, 3389876454622998534, 2894801844754715030, 3474987622203060230, 3218661289408819206, 5, 21, 3556324948702138558, 5, 3771970274246144006, 3389393618077749630, 3475462268056170502, 2867780075242131998, 3573987546172690438, 3281658899119362054, 5, 21, 3547203648444437406, 3709763436993843518, 5, 4033591919283294214, 3574568156573733414, 3209925751688531974, 2678998223879672134, 3389612434041786374, 0, 3245840225175875590, 17, 3335490185370447878, 3029624102090010630, 17, 17, 1, 2921625375610900486, 17, 17, 3682443063823290374, 3511865267762311174, 17, 1, 17, 3317941602219454470, 2823148544871895166, 3416510852236251142, 3056654397230116870, 3209934178364436486, 17, 1, 2930676400770691078, 3764083486290399238, 3093328813862425262, 3835565219326300166, 3638044964534882366, 17, 17, 3682548161732022278, 3453502563579015174] ++ tail) = some tail from by
      intro tail
      rfl) suffix2700
  | decide +kernel

theorem ok_root_10_9_5_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_10.l.v).add T4_9.l.v).add T5_5.r.v) T1_5.l T2_6.r T3_10.l T4_9.l T5_5.r suffix2700 = some suffix2709 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_10.l.v).add T4_9.l.v).add T5_5.r.v) T1_5.l T2_6.r T3_10.l T4_9.l T5_5.r ([0, 1633820891404047326, 1795691602723984038, 900719495226634526, 1202082824149700614, 5, 2552418806207092034, 17, 2121194700647166694] ++ tail) = some tail from by
      intro tail
      rfl) suffix2709
  | decide +kernel

theorem ok_root_10_9_5_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_10.l.v).add T4_9.r.v).add T5_5.l.v) T1_5.l T2_6.r T3_10.l T4_9.r T5_5.l suffix2709 = some suffix2720 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_10.l.v).add T4_9.r.v).add T5_5.l.v) T1_5.l T2_6.r T3_10.l T4_9.r T5_5.l ([0, 3538381316897775622, 3271719021972783110, 3091628405872959494, 1, 2767808521815220230, 3897763191594061830, 4159139820977197062, 3618856287323168774, 4074332043211710470, 4402043438894276614] ++ tail) = some tail from by
      intro tail
      rfl) suffix2720
  | decide +kernel

theorem ok_root_10_9_5_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_10.l.v).add T4_9.r.v).add T5_5.r.v) T1_5.l T2_6.r T3_10.l T4_9.r T5_5.r suffix2720 = some suffix2725 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_10.l.v).add T4_9.r.v).add T5_5.r.v) T1_5.l T2_6.r T3_10.l T4_9.r T5_5.r ([0, 2290234339638936510, 1885737205827846382, 3362504466045293986, 3021281631841788758] ++ tail) = some tail from by
      intro tail
      rfl) suffix2725
  | decide +kernel

theorem ok_root_10_9_5_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_10.r.v).add T4_9.l.v).add T5_5.l.v) T1_5.l T2_6.r T3_10.r T4_9.l T5_5.l suffix2725 = some suffix2734 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_10.r.v).add T4_9.l.v).add T5_5.l.v) T1_5.l T2_6.r T3_10.r T4_9.l T5_5.l ([0, 17, 2849888718315200518, 17, 2264134980002611206, 17, 1, 2804966770712231942, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2734
  | decide +kernel

theorem ok_root_10_9_5_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_10.r.v).add T4_9.l.v).add T5_5.r.v) T1_5.l T2_6.r T3_10.r T4_9.l T5_5.r suffix2734 = some suffix2743 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_10.r.v).add T4_9.l.v).add T5_5.r.v) T1_5.l T2_6.r T3_10.r T4_9.l T5_5.r ([0, 17, 1220228364998451206, 17, 17, 1914028305931371190, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2743
  | decide +kernel

theorem ok_root_10_9_5_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_10.r.v).add T4_9.r.v).add T5_5.l.v) T1_5.l T2_6.r T3_10.r T4_9.r T5_5.l suffix2743 = some suffix2746 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_10.r.v).add T4_9.r.v).add T5_5.l.v) T1_5.l T2_6.r T3_10.r T4_9.r T5_5.l ([0, 1, 3254821069115940870] ++ tail) = some tail from by
      intro tail
      rfl) suffix2746
  | decide +kernel

theorem ok_root_10_9_5_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_10.r.v).add T4_9.r.v).add T5_5.r.v) T1_5.l T2_6.r T3_10.r T4_9.r T5_5.r suffix2746 = some suffix2750 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_10.r.v).add T4_9.r.v).add T5_5.r.v) T1_5.l T2_6.r T3_10.r T4_9.r T5_5.r ([0, 1760132691252076550, 2661626143008072126, 2526517484658958710] ++ tail) = some tail from by
      intro tail
      rfl) suffix2750
  | decide +kernel

theorem ok_root_10_9_5_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_6.l.v).add T3_10.l.v).add T4_9.l.v).add T5_5.l.v) T1_5.r T2_6.l T3_10.l T4_9.l T5_5.l suffix2750 = some suffix2810 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_6.l.v).add T3_10.l.v).add T4_9.l.v).add T5_5.l.v) T1_5.r T2_6.l T3_10.l T4_9.l T5_5.l ([0, 2227526143895986182, 1507161791036985350, 1, 1740865212079390726, 1426316496133693446, 1669106289891409926, 2479754025550745606, 1723466523328450566, 2650451049480093702, 0, 2407459039845957638, 13, 13, 1, 1597224884043440134, 1, 13, 2650653342489841670, 1876254942164553734, 2776252952071192582, 13, 2533753038541299718, 1777430407504916486, 2659405403222671366, 1983945345395523590, 2344285525622603782, 1416667955165478990, 2469885143810646022, 13, 2245434783080759302, 1353933841749016582, 1, 1542434398339342342, 2605485404946681862, 1650872728091856998, 2749002707520372742, 1947265877910495654, 2479621839233679366, 1534139339490992134, 2614211077358559238, 1749503241388408838, 2308836793959792646, 1534605085778096134, 1, 1831288575742099462, 9, 980100137958150150, 2244960103312113670, 1299178497945026566, 21, 1254608127414550534, 2371509244941627398, 1272877836646461694, 2587066429124952070, 1542153018664935470, 9, 935665858012921862, 2398328227146432518, 1353669581144301574] ++ tail) = some tail from by
      intro tail
      rfl) suffix2810
  | decide +kernel

theorem ok_root_10_9_5_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_6.l.v).add T3_10.l.v).add T4_9.l.v).add T5_5.r.v) T1_5.r T2_6.l T3_10.l T4_9.l T5_5.r suffix2810 = some suffix2827 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_6.l.v).add T3_10.l.v).add T4_9.l.v).add T5_5.r.v) T1_5.r T2_6.l T3_10.l T4_9.l T5_5.r ([0, 21, 718662789254996534, 21, 512310845410423502, 907831565622543158, 8514299711304038, 233048085668266190, 21, 21, 21, 7533595435218218, 258785453759038802, 21, 21, 7286952036484186, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix2827
  | decide +kernel

theorem ok_root_10_9_5_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_6.l.v).add T3_10.l.v).add T4_9.r.v).add T5_5.l.v) T1_5.r T2_6.l T3_10.l T4_9.r T5_5.l suffix2827 = some suffix2834 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_6.l.v).add T3_10.l.v).add T4_9.r.v).add T5_5.l.v) T1_5.r T2_6.l T3_10.l T4_9.r T5_5.l ([0, 2830128918761594886, 2307544914815623174, 2127972108651560966, 2811578079013232646, 1973526614002024774, 1740134955727740934] ++ tail) = some tail from by
      intro tail
      rfl) suffix2834
  | decide +kernel

theorem ok_root_10_9_5_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_6.l.v).add T3_10.l.v).add T4_9.r.v).add T5_5.r.v) T1_5.r T2_6.l T3_10.l T4_9.r T5_5.r suffix2834 = some suffix2840 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_6.l.v).add T3_10.l.v).add T4_9.r.v).add T5_5.r.v) T1_5.r T2_6.l T3_10.l T4_9.r T5_5.r ([0, 1307816302946952234, 817610038911934902, 771179861835654762, 6284781070230586, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix2840
  | decide +kernel

theorem ok_root_10_9_5_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_6.l.v).add T3_10.r.v).add T4_9.l.v).add T5_5.l.v) T1_5.r T2_6.l T3_10.r T4_9.l T5_5.l suffix2840 = some suffix2845 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_6.l.v).add T3_10.r.v).add T4_9.l.v).add T5_5.l.v) T1_5.r T2_6.l T3_10.r T4_9.l T5_5.l ([0, 1525777772395823110, 1, 1026045090677350406, 1399171173054513158] ++ tail) = some tail from by
      intro tail
      rfl) suffix2845
  | decide +kernel

theorem ok_root_10_9_5_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_6.l.v).add T3_10.r.v).add T4_9.l.v).add T5_5.r.v) T1_5.r T2_6.l T3_10.r T4_9.l T5_5.r suffix2845 = some suffix2851 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_6.l.v).add T3_10.r.v).add T4_9.l.v).add T5_5.r.v) T1_5.r T2_6.l T3_10.r T4_9.l T5_5.r ([0, 21, 386596439102210054, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix2851
  | decide +kernel

theorem ok_root_10_9_5_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_6.l.v).add T3_10.r.v).add T4_9.r.v).add T5_5.l.v) T1_5.r T2_6.l T3_10.r T4_9.r T5_5.l suffix2851 = some suffix2852 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_6.l.v).add T3_10.r.v).add T4_9.r.v).add T5_5.l.v) T1_5.r T2_6.l T3_10.r T4_9.r T5_5.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2852
  | decide +kernel

theorem ok_root_10_9_5_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_6.l.v).add T3_10.r.v).add T4_9.r.v).add T5_5.r.v) T1_5.r T2_6.l T3_10.r T4_9.r T5_5.r suffix2852 = some suffix2853 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_6.l.v).add T3_10.r.v).add T4_9.r.v).add T5_5.r.v) T1_5.r T2_6.l T3_10.r T4_9.r T5_5.r ([7577033440899662] ++ tail) = some tail from by
      intro tail
      rfl) suffix2853
  | decide +kernel

theorem ok_root_10_9_5_b24_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_6.r.l.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_5.l.l.v) T1_5.r.l T2_6.r.l T3_10.l.l T4_9.l.l T5_5.l.l suffix2854 = some suffix2855 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_6.r.l.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_5.l.l.v) T1_5.r.l T2_6.r.l T3_10.l.l T4_9.l.l T5_5.l.l ([2939235326507618310] ++ tail) = some tail from by
      intro tail
      rfl) suffix2855
  | decide +kernel

theorem ok_root_10_9_5_b24_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_6.r.l.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_5.l.r.v) T1_5.r.l T2_6.r.l T3_10.l.l T4_9.l.l T5_5.l.r suffix2855 = some suffix2888 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_6.r.l.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_5.l.r.v) T1_5.r.l T2_6.r.l T3_10.l.l T4_9.l.l T5_5.l.r ([0, 2642626216493846902, 1967244790705689534, 2831430307398447110, 2057070995251925542, 2543881130432532534, 1778471726913426086, 2678457195859243014, 1850345131429859478, 5, 5, 3083693098279113030, 2390310493806924758, 2786995975862882790, 2111640938345403442, 3029961992472399878, 2237574988766909094, 2606588460282155454, 1850159867747111994, 2822387812295356422, 1903891347568333478, 2498853715595808926, 1625419519491052318, 2651435452242284550, 1634207392155570414, 5, 5, 3101663327470752158, 2309214751088972914, 2778041304175612478, 2021630286638355642, 3057009721010565158, 2120516351050126142] ++ tail) = some tail from by
      intro tail
      rfl) suffix2888
  | decide +kernel

theorem ok_root_10_9_5_b24_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_6.r.l.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_5.l.l.v) T1_5.r.l T2_6.r.l T3_10.l.l T4_9.l.r T5_5.l.l suffix2888 = some suffix2889 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_6.r.l.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_5.l.l.v) T1_5.r.l T2_6.r.l T3_10.l.l T4_9.l.r T5_5.l.l ([3127814846080176134] ++ tail) = some tail from by
      intro tail
      rfl) suffix2889
  | decide +kernel

theorem ok_root_10_9_5_b24_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_6.r.l.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_5.l.r.v) T1_5.r.l T2_6.r.l T3_10.l.l T4_9.l.r T5_5.l.r suffix2889 = some suffix2922 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_6.r.l.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_5.l.r.v) T1_5.r.l T2_6.r.l T3_10.l.l T4_9.l.r T5_5.l.r ([0, 2947952361798791174, 2218695596796129286, 3082497632293199878, 2442969700193259758, 2795023235044765702, 2056829394701824006, 2929630056748990470, 2281218053659344902, 3335411261595971590, 2624106871077736990, 3460870198012981254, 2947496003827568830, 3137446108495163398, 2462438968008904774, 3271973812548198406, 1299, 2956818772184969222, 2011327824316665902, 3109255364572536838, 2298493872328868302, 2785936776606191622, 1299, 2929445300241580038, 1299, 3416352789536919558, 1299, 3564189063861587974, 1299, 3182420360503578630, 1299, 3334848173944471558, 1299] ++ tail) = some tail from by
      intro tail
      rfl) suffix2922
  | decide +kernel

theorem ok_root_10_9_5_b24_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_6.r.l.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_5.l.l.v) T1_5.r.l T2_6.r.l T3_10.l.r T4_9.l.l T5_5.l.l suffix2922 = some suffix2923 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_6.r.l.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_5.l.l.v) T1_5.r.l T2_6.r.l T3_10.l.r T4_9.l.l T5_5.l.l ([2669282767556997126] ++ tail) = some tail from by
      intro tail
      rfl) suffix2923
  | decide +kernel

theorem ok_root_10_9_5_b24_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_6.r.l.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_5.l.r.v) T1_5.r.l T2_6.r.l T3_10.l.r T4_9.l.l T5_5.l.r suffix2923 = some suffix2954 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_6.r.l.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_5.l.r.v) T1_5.r.l T2_6.r.l T3_10.l.r T4_9.l.l T5_5.l.r ([0, 2453914476194607110, 17, 2579487740387897350, 1769482351924269062, 17, 17, 1, 17, 17, 17, 2894959307559145478, 2120929810497671462, 17, 17, 2813964676760252422, 17, 2408966209073885222, 1472675132425220606, 2543493947503407110, 1526446130190381062, 17, 2498563289505574918, 1598538547655782406, 2724349677708308774, 1877963433270317990, 2913052587639296006, 1958931847689802142, 17, 2823077120069783558, 1941049064108192022] ++ tail) = some tail from by
      intro tail
      rfl) suffix2954
  | decide +kernel

theorem ok_root_10_9_5_b24_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_6.r.l.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_5.l.l.v) T1_5.r.l T2_6.r.l T3_10.l.r T4_9.l.r T5_5.l.l suffix2954 = some suffix2955 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_6.r.l.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_5.l.l.v) T1_5.r.l T2_6.r.l T3_10.l.r T4_9.l.r T5_5.l.l ([2875938305568227334] ++ tail) = some tail from by
      intro tail
      rfl) suffix2955
  | decide +kernel

theorem ok_root_10_9_5_b24_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_6.r.l.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_5.l.r.v) T1_5.r.l T2_6.r.l T3_10.l.r T4_9.l.r T5_5.l.r suffix2955 = some suffix2988 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_6.r.l.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_5.l.r.v) T1_5.r.l T2_6.r.l T3_10.l.r T4_9.l.r T5_5.l.r ([0, 2696102149528592390, 1993954517977001990, 1, 2200451880844673030, 1, 2003071346205114374, 1, 2191655431323566086, 3002487412670435334, 2327532881255518214, 3128069472965107718, 1299, 2921545549864828934, 2291591684297633798, 1, 1299, 2678052437915508742, 1311, 2812624113885569030, 1299, 2624167348647845894, 1831987191053770758, 1, 2038462606625964038, 3029499999752695814, 1299, 3163983766273499142, 1299, 2939586096277872646, 2147608154375819270, 3065133015141736454, 1299] ++ tail) = some tail from by
      intro tail
      rfl) suffix2988
  | decide +kernel

theorem ok_root_10_9_5_b24_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_6.r.r.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_5.l.l.v) T1_5.r.l T2_6.r.r T3_10.l.l T4_9.l.l T5_5.l.l suffix2988 = some suffix2989 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_6.r.r.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_5.l.l.v) T1_5.r.l T2_6.r.r T3_10.l.l T4_9.l.l T5_5.l.l ([3407679472197964286] ++ tail) = some tail from by
      intro tail
      rfl) suffix2989
  | decide +kernel

theorem ok_root_10_9_5_b24_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_6.r.r.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_5.l.r.v) T1_5.r.l T2_6.r.r T3_10.l.l T4_9.l.l T5_5.l.r suffix2989 = some suffix2990 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_6.r.r.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_5.l.r.v) T1_5.r.l T2_6.r.r T3_10.l.l T4_9.l.l T5_5.l.r ([2566182514968238466] ++ tail) = some tail from by
      intro tail
      rfl) suffix2990
  | decide +kernel

theorem ok_root_10_9_5_b24_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_6.r.r.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_5.l.l.v) T1_5.r.l T2_6.r.r T3_10.l.l T4_9.l.r T5_5.l.l suffix2990 = some suffix2991 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_6.r.r.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_5.l.l.v) T1_5.r.l T2_6.r.r T3_10.l.l T4_9.l.r T5_5.l.l ([3934064367548764166] ++ tail) = some tail from by
      intro tail
      rfl) suffix2991
  | decide +kernel

theorem ok_root_10_9_5_b24_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_6.r.r.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_5.l.r.v) T1_5.r.l T2_6.r.r T3_10.l.l T4_9.l.r T5_5.l.r suffix2991 = some suffix3024 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_6.r.r.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_5.l.r.v) T1_5.r.l T2_6.r.r T3_10.l.l T4_9.l.r T5_5.l.r ([0, 3619295981171904798, 2921422996860048394, 3942931035289137158, 3434192051179098686, 3583548435950858246, 2831751046387208894, 3699982619531497478, 1299, 5, 5, 4312489649395208446, 3619120298860745858, 3799843916497293742, 3111017662319170714, 4267717243955269638, 1299, 3700263777065767302, 1303, 4167855775559258118, 1299, 3727654518947639302, 1299, 3861953661887033350, 1299, 3808499237562356574, 5, 4510471802044027262, 1303, 3907921125056713262, 3120033279806281090, 4591879256635748358, 1299] ++ tail) = some tail from by
      intro tail
      rfl) suffix3024
  | decide +kernel

theorem ok_root_10_9_5_b24_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_6.r.r.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_5.l.l.v) T1_5.r.l T2_6.r.r T3_10.l.r T4_9.l.l T5_5.l.l suffix3024 = some suffix3025 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_6.r.r.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_5.l.l.v) T1_5.r.l T2_6.r.r T3_10.l.r T4_9.l.l T5_5.l.l ([3381198293182017542] ++ tail) = some tail from by
      intro tail
      rfl) suffix3025
  | decide +kernel

theorem ok_root_10_9_5_b24_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_6.r.r.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_5.l.r.v) T1_5.r.l T2_6.r.r T3_10.l.r T4_9.l.l T5_5.l.r suffix3025 = some suffix3026 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_6.r.r.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_5.l.r.v) T1_5.r.l T2_6.r.r T3_10.l.r T4_9.l.l T5_5.l.r ([2535067161320231494] ++ tail) = some tail from by
      intro tail
      rfl) suffix3026
  | decide +kernel

theorem ok_root_10_9_5_b24_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_6.r.r.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_5.l.l.v) T1_5.r.l T2_6.r.r T3_10.l.r T4_9.l.r T5_5.l.l suffix3026 = some suffix3027 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_6.r.r.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_5.l.l.v) T1_5.r.l T2_6.r.r T3_10.l.r T4_9.l.r T5_5.l.l ([3583170031716941830] ++ tail) = some tail from by
      intro tail
      rfl) suffix3027
  | decide +kernel

theorem ok_root_10_9_5_b24_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_6.r.r.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_5.l.r.v) T1_5.r.l T2_6.r.r T3_10.l.r T4_9.l.r T5_5.l.r suffix3027 = some suffix3060 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_6.r.r.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_5.l.r.v) T1_5.r.l T2_6.r.r T3_10.l.r T4_9.l.r T5_5.l.r ([0, 3408048513001959430, 2778200191843438846, 3511033470393503750, 1299, 3282048655091855366, 2715413344927649798, 3389594378150567942, 1299, 3917293422418858030, 3102432375095694182, 4024707281316319238, 1299, 3764285126532780038, 17, 3844712580627992582, 1307, 3511674932927369222, 1299, 3637046032901128198, 1299, 3363192235457564678, 2652617495978209334, 3475136073696591878, 1299, 4052471273379336342, 3120551811476362306, 4276890813222981638, 1299, 3962618843863797766, 3111983957521126142, 4051904070931140614, 1307] ++ tail) = some tail from by
      intro tail
      rfl) suffix3060
  | decide +kernel

theorem ok_root_10_9_5_b24_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_6.r.l.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_5.l.l.v) T1_5.r.r T2_6.r.l T3_10.l.l T4_9.l.l T5_5.l.l suffix3060 = some suffix3061 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_6.r.l.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_5.l.l.v) T1_5.r.r T2_6.r.l T3_10.l.l T4_9.l.l T5_5.l.l ([2930043100397334654] ++ tail) = some tail from by
      intro tail
      rfl) suffix3061
  | decide +kernel

theorem ok_root_10_9_5_b24_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_6.r.l.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_5.l.r.v) T1_5.r.r T2_6.r.l T3_10.l.l T4_9.l.l T5_5.l.r suffix3061 = some suffix3090 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_6.r.l.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_5.l.r.v) T1_5.r.r T2_6.r.l T3_10.l.l T4_9.l.l T5_5.l.r ([0, 9, 1706035737683563714, 2768212512255193238, 1705644908745855798, 9, 1427322511153959838, 2606381692185186326, 1435925622814863862, 9, 5, 3110599951982268926, 2201066598553359650, 9, 1895590803577771346, 2984828698202673438, 1967420077338792934, 9, 9, 1471290495199155206, 9, 9, 1246536686255952702, 9, 9, 2065852867838744050, 9, 9, 1760210213601866938] ++ tail) = some tail from by
      intro tail
      rfl) suffix3090
  | decide +kernel

theorem ok_root_10_9_5_b24_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_6.r.l.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_5.l.l.v) T1_5.r.r T2_6.r.l T3_10.l.l T4_9.l.r T5_5.l.l suffix3090 = some suffix3091 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_6.r.l.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_5.l.l.v) T1_5.r.r T2_6.r.l T3_10.l.l T4_9.l.r T5_5.l.l ([3226436508262010886] ++ tail) = some tail from by
      intro tail
      rfl) suffix3091
  | decide +kernel

theorem ok_root_10_9_5_b24_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_6.r.l.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_5.l.r.v) T1_5.r.r T2_6.r.l T3_10.l.l T4_9.l.r T5_5.l.r suffix3091 = some suffix3124 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_6.r.l.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_5.l.r.v) T1_5.r.r T2_6.r.l T3_10.l.l T4_9.l.r T5_5.l.r ([0, 2947618011848839174, 1311, 3126917945307209734, 1311, 2758800718139756550, 1311, 2911193364421959686, 1311, 3483721903053664286, 1303, 3689893977937301510, 1303, 3227359376667414534, 1303, 1311, 1299, 2920323675306340406, 1488109582835823310, 3135428225687552006, 1865114767318582306, 2704581489316683782, 1311, 2883837480964653062, 1311, 3388873382887354718, 1311, 3851447373545861126, 1311, 3182129608766787774, 1311, 3473826152124391430, 1311] ++ tail) = some tail from by
      intro tail
      rfl) suffix3124
  | decide +kernel

theorem ok_root_10_9_5_b24_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_6.r.l.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_5.l.l.v) T1_5.r.r T2_6.r.l T3_10.l.r T4_9.l.l T5_5.l.l suffix3124 = some suffix3125 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_6.r.l.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_5.l.l.v) T1_5.r.r T2_6.r.l T3_10.l.r T4_9.l.l T5_5.l.l ([2633253489879310342] ++ tail) = some tail from by
      intro tail
      rfl) suffix3125
  | decide +kernel

theorem ok_root_10_9_5_b24_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_6.r.l.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_5.l.r.v) T1_5.r.r T2_6.r.l T3_10.l.r T4_9.l.l T5_5.l.r suffix3125 = some suffix3142 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_6.r.l.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_5.l.r.v) T1_5.r.r T2_6.r.l T3_10.l.r T4_9.l.l T5_5.l.r ([0, 1301538080372798142, 2489476925698641926, 1346169903069540654, 9, 1364447832182657134, 9, 1742890302504547434, 2867989893941268638, 1787777091824161430, 2814175104773877782, 1787926281724678670, 1161346113019351662, 9, 9, 1625462435098342382, 1607737921111872278] ++ tail) = some tail from by
      intro tail
      rfl) suffix3142
  | decide +kernel

theorem ok_root_10_9_5_b24_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_6.r.l.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_5.l.l.v) T1_5.r.r T2_6.r.l T3_10.l.r T4_9.l.r T5_5.l.l suffix3142 = some suffix3143 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_6.r.l.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_5.l.l.v) T1_5.r.r T2_6.r.l T3_10.l.r T4_9.l.r T5_5.l.l ([2902722091270340614] ++ tail) = some tail from by
      intro tail
      rfl) suffix3143
  | decide +kernel

theorem ok_root_10_9_5_b24_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_6.r.l.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_5.l.r.v) T1_5.r.r T2_6.r.l T3_10.l.r T4_9.l.r T5_5.l.r suffix3143 = some suffix3176 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_6.r.l.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_5.l.r.v) T1_5.r.r T2_6.r.l T3_10.l.r T4_9.l.r T5_5.l.r ([0, 2632954714522902534, 1311, 2785452888176656390, 1311, 2579122367436873734, 1579838199727226886, 2713676485580611590, 1813168181718499334, 3047478947811889158, 1311, 1311, 1299, 2948610587247190022, 1931602086065016838, 3083059220935516166, 1311, 2569816187212242950, 1311, 2731189678821457926, 1311, 9, 1210577974455746566, 2659501202770731014, 1461702572814680070, 3038401062237143078, 1311, 3235653903133073414, 1311, 2930595836793774086, 1697256129166582126, 3091934195520200710, 1311] ++ tail) = some tail from by
      intro tail
      rfl) suffix3176
  | decide +kernel

theorem ok_root_10_9_5_b24_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_6.r.r.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_5.l.l.v) T1_5.r.r T2_6.r.r T3_10.l.l T4_9.l.l T5_5.l.l suffix3176 = some suffix3177 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_6.r.r.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_5.l.l.v) T1_5.r.r T2_6.r.r T3_10.l.l T4_9.l.l T5_5.l.l ([3547149679240155926] ++ tail) = some tail from by
      intro tail
      rfl) suffix3177
  | decide +kernel

theorem ok_root_10_9_5_b24_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_6.r.r.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_5.l.r.v) T1_5.r.r T2_6.r.r T3_10.l.l T4_9.l.l T5_5.l.r suffix3177 = some suffix3195 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_6.r.r.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_5.l.r.v) T1_5.r.r T2_6.r.r T3_10.l.l T4_9.l.l T5_5.l.r ([0, 5, 3317835448025355198, 2579421219547780754, 5, 3327233695756063382, 2426760266583643586, 5, 5, 3511916060829815890, 2778049378068207410, 3353802414854509618, 2516308994566395746, 9, 2327698289220130474, 5, 3574992453217817818, 2751071352914974738] ++ tail) = some tail from by
      intro tail
      rfl) suffix3195
  | decide +kernel

theorem ok_root_10_9_5_b24_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_6.r.r.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_5.l.l.v) T1_5.r.r T2_6.r.r T3_10.l.l T4_9.l.r T5_5.l.l suffix3195 = some suffix3196 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_6.r.r.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_5.l.l.v) T1_5.r.r T2_6.r.r T3_10.l.l T4_9.l.r T5_5.l.l ([4428896732906270870] ++ tail) = some tail from by
      intro tail
      rfl) suffix3196
  | decide +kernel

theorem ok_root_10_9_5_b24_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_6.r.r.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_5.l.r.v) T1_5.r.r T2_6.r.r T3_10.l.l T4_9.l.r T5_5.l.r suffix3196 = some suffix3229 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_6.r.r.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_5.l.r.v) T1_5.r.r T2_6.r.r T3_10.l.l T4_9.l.r T5_5.l.r ([0, 3799210752787616254, 1303, 4482711719466266630, 1303, 3754561389688164542, 1303, 1303, 1299, 3907498938252399606, 3173597096766871386, 4609295529300595334, 1303, 4033995079860359862, 3129040015363937938, 4609673289030553934, 1303, 3871056940163437206, 1303, 4554302802922811686, 1303, 3664277955901035014, 1303, 4257654015993475166, 1303, 4024477827351975066, 3191479184660633738, 4608987296744977358, 1303, 4169040985180885854, 3129013056089102306, 4609408942467560102, 1303] ++ tail) = some tail from by
      intro tail
      rfl) suffix3229
  | decide +kernel

theorem ok_root_10_9_5_b24_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_6.r.r.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_5.l.l.v) T1_5.r.r T2_6.r.r T3_10.l.r T4_9.l.l T5_5.l.l suffix3229 = some suffix3230 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_6.r.r.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_5.l.l.v) T1_5.r.r T2_6.r.r T3_10.l.r T4_9.l.l T5_5.l.l ([3462235611896328582] ++ tail) = some tail from by
      intro tail
      rfl) suffix3230
  | decide +kernel

theorem ok_root_10_9_5_b24_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_6.r.r.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_5.l.r.v) T1_5.r.r T2_6.r.r T3_10.l.r T4_9.l.l T5_5.l.r suffix3230 = some suffix3231 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_6.r.r.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_5.l.r.v) T1_5.r.r T2_6.r.r T3_10.l.r T4_9.l.l T5_5.l.r ([2202019424733656226] ++ tail) = some tail from by
      intro tail
      rfl) suffix3231
  | decide +kernel

theorem ok_root_10_9_5_b24_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_6.r.r.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_5.l.l.v) T1_5.r.r T2_6.r.r T3_10.l.r T4_9.l.r T5_5.l.l suffix3231 = some suffix3232 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_6.r.r.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_5.l.l.v) T1_5.r.r T2_6.r.r T3_10.l.r T4_9.l.r T5_5.l.l ([4015277122709102598] ++ tail) = some tail from by
      intro tail
      rfl) suffix3232
  | decide +kernel

theorem ok_root_10_9_5_b24_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_6.r.r.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_5.l.r.v) T1_5.r.r T2_6.r.r T3_10.l.r T4_9.l.r T5_5.l.r suffix3232 = some suffix3265 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_6.r.r.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_5.l.r.v) T1_5.r.r T2_6.r.r T3_10.l.r T4_9.l.r T5_5.l.r ([0, 3601755283749597222, 1303, 3781028919047766022, 1299, 3462350102730739718, 2508501676693401990, 3592176492514557958, 1315, 4097471557125943670, 3129690278059840858, 4610094981972619278, 1303, 3998647065474740454, 3030918511494321242, 4313138572171444230, 1307, 3511515804657774958, 1311, 3960961334389284870, 1311, 3426268095471182030, 2319156411395617622, 3709172827872133126, 1315, 4007232017904595662, 3084697472245798602, 4609874521402257766, 1315, 13, 2850448718661760538, 4484213046894624926, 1315] ++ tail) = some tail from by
      intro tail
      rfl) suffix3265
  | decide +kernel

theorem ok_root_10_9_5_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_6.r.v).add T3_10.l.v).add T4_9.l.v).add T5_5.l.v) T1_5.r T2_6.r T3_10.l T4_9.l T5_5.l suffix2853 = some suffix3265 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_5.r T2_6.r T3_10.l T4_9.l T5_5.l suffix2854 = some suffix3265
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix3060)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2988)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2922)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2888)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2855)
            · exact ok_root_10_9_5_b24_b0
            · exact ok_root_10_9_5_b24_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2889)
            · exact ok_root_10_9_5_b24_b2
            · exact ok_root_10_9_5_b24_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2954)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2923)
            · exact ok_root_10_9_5_b24_b4
            · exact ok_root_10_9_5_b24_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2955)
            · exact ok_root_10_9_5_b24_b6
            · exact ok_root_10_9_5_b24_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3024)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2990)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2989)
            · exact ok_root_10_9_5_b24_b8
            · exact ok_root_10_9_5_b24_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2991)
            · exact ok_root_10_9_5_b24_b10
            · exact ok_root_10_9_5_b24_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3026)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3025)
            · exact ok_root_10_9_5_b24_b12
            · exact ok_root_10_9_5_b24_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3027)
            · exact ok_root_10_9_5_b24_b14
            · exact ok_root_10_9_5_b24_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix3176)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3124)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3090)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3061)
            · exact ok_root_10_9_5_b24_b16
            · exact ok_root_10_9_5_b24_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3091)
            · exact ok_root_10_9_5_b24_b18
            · exact ok_root_10_9_5_b24_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3142)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3125)
            · exact ok_root_10_9_5_b24_b20
            · exact ok_root_10_9_5_b24_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3143)
            · exact ok_root_10_9_5_b24_b22
            · exact ok_root_10_9_5_b24_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3229)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3195)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3177)
            · exact ok_root_10_9_5_b24_b24
            · exact ok_root_10_9_5_b24_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3196)
            · exact ok_root_10_9_5_b24_b26
            · exact ok_root_10_9_5_b24_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3231)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3230)
            · exact ok_root_10_9_5_b24_b28
            · exact ok_root_10_9_5_b24_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3232)
            · exact ok_root_10_9_5_b24_b30
            · exact ok_root_10_9_5_b24_b31

theorem ok_root_10_9_5_b25_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_6.r.l.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_5.r.l.v) T1_5.r.l T2_6.r.l T3_10.l.l T4_9.l.l T5_5.r.l suffix3266 = some suffix3267 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_6.r.l.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_5.r.l.v) T1_5.r.l T2_6.r.l T3_10.l.l T4_9.l.l T5_5.r.l ([1174400953030284554] ++ tail) = some tail from by
      intro tail
      rfl) suffix3267
  | decide +kernel

theorem ok_root_10_9_5_b25_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_6.r.l.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_5.r.r.v) T1_5.r.l T2_6.r.l T3_10.l.l T4_9.l.l T5_5.r.r suffix3267 = some suffix3268 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_6.r.l.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_5.r.r.v) T1_5.r.l T2_6.r.l T3_10.l.l T4_9.l.l T5_5.r.r ([8232626070927602] ++ tail) = some tail from by
      intro tail
      rfl) suffix3268
  | decide +kernel

theorem ok_root_10_9_5_b25_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_6.r.l.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_5.r.l.v) T1_5.r.l T2_6.r.l T3_10.l.l T4_9.l.r T5_5.r.l suffix3268 = some suffix3297 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_6.r.l.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_5.r.l.v) T1_5.r.l T2_6.r.l T3_10.l.l T4_9.l.r T5_5.r.l ([0, 1061376164935275826, 13, 674581168674919326, 7876563963242714, 1164457578635699314, 1399444954958272082, 53058030325472186, 1695662431987013314, 972214284723426506, 8250294618929762, 1371860655829738810, 160533092394207994, 709866695590368906, 7304834887093010, 1172752294112552746, 13, 170046069056230634, 7577161759820282, 817390136191632842, 6873920391309994, 980469495116077058, 7630187014339830, 1299, 177782230542527966, 1299, 7889242471811986, 1299, 7076109914999942] ++ tail) = some tail from by
      intro tail
      rfl) suffix3297
  | decide +kernel

theorem ok_root_10_9_5_b25_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_6.r.l.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_5.r.r.v) T1_5.r.l T2_6.r.l T3_10.l.l T4_9.l.r T5_5.r.r suffix3297 = some suffix3298 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_6.r.l.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_5.r.r.v) T1_5.r.l T2_6.r.l T3_10.l.l T4_9.l.r T5_5.r.r ([7612792615225922] ++ tail) = some tail from by
      intro tail
      rfl) suffix3298
  | decide +kernel

theorem ok_root_10_9_5_b25_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_6.r.l.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_5.r.l.v) T1_5.r.l T2_6.r.l T3_10.l.r T4_9.l.l T5_5.r.l suffix3298 = some suffix3299 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_6.r.l.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_5.r.l.v) T1_5.r.l T2_6.r.l T3_10.l.r T4_9.l.l T5_5.r.l ([225179250591077126] ++ tail) = some tail from by
      intro tail
      rfl) suffix3299
  | decide +kernel


end MUB6Joint.Seed0Native.Slab05_06
