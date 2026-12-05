import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell08_01
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay08_01
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_8.v).add T2_1.v).add v.v) T1_8 T2_1 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix58 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([2802922754325333962, 3616398777187973314, 2837275897515108074, 0, 0, 0, 0, 1104314293732632458, 0, 1022765715415096494, 1334529307992661190, 311839089265875874, 753828924953205950, 1549783628597451602, 1694843743590423506, 987445003876186554, 1235758151278533442, 5721591547846294, 797876004777335514, 609186615373405478, 0, 1596344462525602966, 1227172447074131198, 5, 1560465327895092178, 682069946921918038, 1033807504611483254, 1132430128379338030, 1416587359218048350, 0, 6372235898594422, 0, 6653693990755298, 384657545409271618, 493086700516415946, 7216858869110490, 6495028948941862, 6073606925879602, 6425261608827746, 6943741345736978, 0, 628431251480517950, 1114855354392386394, 6855372442992222, 304452994827558870, 21, 295112561966193990, 817828519869423094, 7198604645833530, 7497289484623374, 0, 0, 8660147243510682, 8967975846283890, 0, 2264549757091367474, 2760702472157740198, 3030918312369544106] ++ tail) = some tail from by
      intro tail
      rfl) suffix58
  | decide +kernel

noncomputable def run_root_1 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_8.v).add T2_1.v).add T3_1.v).add v.v) T1_8 T2_1 T3_1 v L5

theorem ok_root_1_0 : run_root_1 T4_0 suffix58 = some suffix59 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_0 ([2848020194400422594] ++ tail) = some tail from by
      intro tail
      rfl) suffix59
  | decide +kernel

theorem ok_root_1_1 : run_root_1 T4_1 suffix59 = some suffix61 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_1 ([13, 2891522062909188738] ++ tail) = some tail from by
      intro tail
      rfl) suffix61
  | decide +kernel

theorem ok_root_1_2 : run_root_1 T4_2 suffix61 = some suffix65 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_2 ([2395923666449147882, 17, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix65
  | decide +kernel

theorem ok_root_1_3 : run_root_1 T4_3 suffix65 = some suffix319 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_3 ([0, 2569928116883115134, 0, 1675849233725908570, 0, 17, 1612578515918528014, 1022440260141644538, 0, 736254536888359906, 952013722421828766, 798601527429176870, 357416044635331726, 483754096717733166, 726134726519168758, 2386914755233516606, 2035635646026939010, 1946029812166433934, 1905031167469938170, 0, 987884807860050950, 5, 682062245940738714, 898401801491979058, 1289023450505288806, 1325399435449998622, 951785642487126626, 1087192294622239626, 1217585980949748570, 5, 961303014931528122, 1105585036599499394, 1514326577041980258, 1496589109416696918, 1253623574380730666, 1289898412828793474, 987541760047914198, 960766384176897414, 636700794040916890, 663924581660105846, 17, 1270692392437137142, 987247091267419114, 888400910064033182, 1226276520646261798, 1172444422776823030, 924957558345923266, 898120635585141690, 1603905988112055422, 1514062693991153078, 1298162591122176666, 3139201242727717478, 2558052386590567290, 2368901537567754162, 0, 1540266256501234298, 1694012307299900686, 1963806930510036502, 1874104374495189026, 3842210299126445810, 3706468492323645714, 17, 17, 2035634662487801382, 2269822439331405302, 2152729038535576130, 0, 631, 631, 631, 631, 631, 631, 631, 631, 631, 17, 1531487753840885550, 631, 17, 631, 631, 631, 631, 17, 631, 3517317444641745506, 1022325309452344942, 17, 2170743333789387870, 1639318852990413282, 0, 960357434319470230, 636313765696593086, 555442486458408398, 1459245356184903678, 1103663382047669670, 941692125161349022, 1288944285081345302, 1217110991423512030, 942611316748205042, 870738440663375078, 17, 1675594145848803070, 1405659643552709702, 2625606277812735114, 609059071123349222, 1324093146255200254, 1014259892083473694, 942391414028410374, 17, 1504219865287823254, 0, 2341879084283022774, 17, 2458973052333608206, 17, 0, 1848018207441427838, 1910811682763059174, 1821725723308596878, 2711876198740844542, 2857235101552009214, 2064252819669523574, 0, 5, 5, 1299124887285144614, 5, 5, 5, 5, 889324095877946526, 5, 1379310491796512494, 1150084076011527638, 1335056665094921750, 5, 1087491352792407042, 5, 1541493009407811110, 0, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 675, 631, 631, 631, 675, 631, 631, 631, 631, 631, 631, 631, 631, 631, 1488214438518463798, 2010921300222024974, 2801475065672113926, 0, 1947008957532872254, 4099517425832171786, 5, 4175439394403871814, 2198107210172252158, 2153334453006032894, 2325257733056045054, 3949661303993814574, 2270042169824174078, 0, 631, 631, 2693265099012026366, 631, 631, 631, 675, 631, 631, 2864296236676820886, 2900597420513218558, 631, 631, 631, 631, 631, 631, 2397263100123504638, 4129805718308556014, 3842740369047768294, 3109498579648077822, 0, 483648397354475246, 727106290580463302, 1131475623244931070, 1307577343967346686, 1578372902170943486, 2711172708465848230, 2856839268571131902, 0, 960678354292317958, 654811717368290878, 862232026089004582, 1504887904903020542, 1077388953931423742, 1253525803182981118, 1163340431845498510, 879991801665035670, 1060390512629915030, 1612904279193182206, 1189926605934305198, 1388634135400030086, 501223360144015358, 1, 1405773236537311230, 1496350613574541310, 852556915992207110, 843839850359562166, 1531795247519834110, 1613404960484663294, 0, 1452044324022943742, 1542116668556189622, 1730915931397931006, 0, 2414068181620887550, 2495906412548583422, 3652424509743164774, 3833121841177374254, 2558052269519327078, 2549044744140607430, 2612912488312827902, 3787532790345272518, 4220176322056269446, 2603087415507660590, 2666603513535844350, 2711174141261582046, 2792634311946014718, 17, 4057748320732397158, 0, 2631572351922450430, 2721618351034036222, 2865307082714435582] ++ tail) = some tail from by
      intro tail
      rfl) suffix319
  | decide +kernel

noncomputable def run_root_1_4 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_1.v).add T3_1.v).add T4_4.v).add v.v) T1_8 T2_1 T3_1 T4_4 v

theorem ok_root_1_4_0 : run_root_1_4 T5_0 suffix319 = some suffix325 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_4 T5_0 ([0, 1588064980963155966, 1705290946234900478, 1300291924255301630, 2803912987241041118, 2623909739634985834] ++ tail) = some tail from by
      intro tail
      rfl) suffix325
  | decide +kernel

theorem ok_root_1_4_1 : run_root_1_4 T5_1 suffix325 = some suffix325 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_4 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix325
  | decide +kernel

theorem ok_root_1_4_2 : run_root_1_4 T5_2 suffix325 = some suffix325 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_4 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix325
  | decide +kernel

theorem ok_root_1_4_3 : run_root_1_4 T5_3 suffix325 = some suffix325 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_4 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix325
  | decide +kernel

theorem ok_root_1_4_4 : run_root_1_4 T5_4 suffix325 = some suffix325 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_4 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix325
  | decide +kernel

theorem ok_root_1_4_5 : run_root_1_4 T5_5 suffix325 = some suffix325 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_4 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix325
  | decide +kernel

theorem ok_root_1_4_6 : run_root_1_4 T5_6 suffix325 = some suffix325 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_4 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix325
  | decide +kernel

theorem ok_root_1_4_7 : run_root_1_4 T5_7 suffix325 = some suffix325 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_4 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix325
  | decide +kernel

theorem ok_root_1_4_8 : run_root_1_4 T5_8 suffix325 = some suffix325 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_4 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix325
  | decide +kernel

theorem ok_root_1_4_9 : run_root_1_4 T5_9 suffix325 = some suffix326 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_4 T5_9 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix326
  | decide +kernel

theorem ok_root_1_4_10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_1.l.v).add T4_4.l.v).add T5_10.l.v) T1_8.l T2_1.l T3_1.l T4_4.l T5_10.l suffix327 = some suffix328 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_1.l.v).add T4_4.l.v).add T5_10.l.v) T1_8.l T2_1.l T3_1.l T4_4.l T5_10.l ([266829481540347938] ++ tail) = some tail from by
      intro tail
      rfl) suffix328
  | decide +kernel

theorem ok_root_1_4_10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_1.l.v).add T4_4.l.v).add T5_10.r.v) T1_8.l T2_1.l T3_1.l T4_4.l T5_10.r suffix328 = some suffix331 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_1.l.v).add T4_4.l.v).add T5_10.r.v) T1_8.l T2_1.l T3_1.l T4_4.l T5_10.r ([0, 96919466570423258, 249557725648788622] ++ tail) = some tail from by
      intro tail
      rfl) suffix331
  | decide +kernel

theorem ok_root_1_4_10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_1.l.v).add T4_4.r.v).add T5_10.l.v) T1_8.l T2_1.l T3_1.l T4_4.r T5_10.l suffix331 = some suffix331 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_1.l.v).add T4_4.r.v).add T5_10.l.v) T1_8.l T2_1.l T3_1.l T4_4.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix331
  | decide +kernel

theorem ok_root_1_4_10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_1.l.v).add T4_4.r.v).add T5_10.r.v) T1_8.l T2_1.l T3_1.l T4_4.r T5_10.r suffix331 = some suffix331 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_1.l.v).add T4_4.r.v).add T5_10.r.v) T1_8.l T2_1.l T3_1.l T4_4.r T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix331
  | decide +kernel

theorem ok_root_1_4_10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_1.r.v).add T4_4.l.v).add T5_10.l.v) T1_8.l T2_1.l T3_1.r T4_4.l T5_10.l suffix331 = some suffix331 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_1.r.v).add T4_4.l.v).add T5_10.l.v) T1_8.l T2_1.l T3_1.r T4_4.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix331
  | decide +kernel

theorem ok_root_1_4_10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_1.r.v).add T4_4.l.v).add T5_10.r.v) T1_8.l T2_1.l T3_1.r T4_4.l T5_10.r suffix331 = some suffix332 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_1.r.v).add T4_4.l.v).add T5_10.r.v) T1_8.l T2_1.l T3_1.r T4_4.l T5_10.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix332
  | decide +kernel

theorem ok_root_1_4_10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_1.r.v).add T4_4.r.v).add T5_10.l.v) T1_8.l T2_1.l T3_1.r T4_4.r T5_10.l suffix332 = some suffix332 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_1.r.v).add T4_4.r.v).add T5_10.l.v) T1_8.l T2_1.l T3_1.r T4_4.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix332
  | decide +kernel

theorem ok_root_1_4_10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_1.r.v).add T4_4.r.v).add T5_10.r.v) T1_8.l T2_1.l T3_1.r T4_4.r T5_10.r suffix332 = some suffix332 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_1.r.v).add T4_4.r.v).add T5_10.r.v) T1_8.l T2_1.l T3_1.r T4_4.r T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix332
  | decide +kernel

theorem ok_root_1_4_10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_1.l.v).add T4_4.l.v).add T5_10.l.v) T1_8.l T2_1.r T3_1.l T4_4.l T5_10.l suffix332 = some suffix340 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_1.l.v).add T4_4.l.v).add T5_10.l.v) T1_8.l T2_1.r T3_1.l T4_4.l T5_10.l ([0, 718513255681111586, 1042552526677529618, 312855037574011042, 646139002089043866, 313426783905764642, 1015055939621877266, 628582001075585582] ++ tail) = some tail from by
      intro tail
      rfl) suffix340
  | decide +kernel

theorem ok_root_1_4_10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_1.l.v).add T4_4.l.v).add T5_10.r.v) T1_8.l T2_1.r T3_1.l T4_4.l T5_10.r suffix340 = some suffix465 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_1.l.v).add T4_4.l.v).add T5_10.r.v) T1_8.l T2_1.r T3_1.l T4_4.l T5_10.r ([0, 331300444859086962, 592596823214922130, 9, 763636646217259202, 664584409378338658, 826801664676599978, 349921774147966034, 485091086377686506, 925617266157229418, 997876818046359386, 9, 710600629722182254, 240902996677138890, 304111566473665258, 7252223411566466, 7384053145802930, 465590397138581762, 0, 335, 675, 9, 335, 538439501559634506, 335, 675, 9, 393796676575304910, 335, 675, 335, 335, 335, 335, 335, 335, 7208260772336858, 88527685512517306, 583194160421771458, 565329235346987514, 232476339863967282, 160577041173845882, 0, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 0, 335, 631, 335, 335, 335, 631, 335, 335, 631, 631, 335, 631, 335, 631, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 631, 335, 335, 335, 335, 335, 335, 439633127099970286, 0, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335] ++ tail) = some tail from by
      intro tail
      rfl) suffix465
  | decide +kernel

theorem ok_root_1_4_10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_1.l.v).add T4_4.r.v).add T5_10.l.v) T1_8.l T2_1.r T3_1.l T4_4.r T5_10.l suffix465 = some suffix465 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_1.l.v).add T4_4.r.v).add T5_10.l.v) T1_8.l T2_1.r T3_1.l T4_4.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix465
  | decide +kernel

theorem ok_root_1_4_10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_1.l.v).add T4_4.r.v).add T5_10.r.v) T1_8.l T2_1.r T3_1.l T4_4.r T5_10.r suffix465 = some suffix468 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_1.l.v).add T4_4.r.v).add T5_10.r.v) T1_8.l T2_1.r T3_1.l T4_4.r T5_10.r ([0, 7925064767108290, 584613854358270286] ++ tail) = some tail from by
      intro tail
      rfl) suffix468
  | decide +kernel

theorem ok_root_1_4_10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_1.r.v).add T4_4.l.v).add T5_10.l.v) T1_8.l T2_1.r T3_1.r T4_4.l T5_10.l suffix468 = some suffix469 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_1.r.v).add T4_4.l.v).add T5_10.l.v) T1_8.l T2_1.r T3_1.r T4_4.l T5_10.l ([2044959686190170390] ++ tail) = some tail from by
      intro tail
      rfl) suffix469
  | decide +kernel

theorem ok_root_1_4_10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_1.r.v).add T4_4.l.v).add T5_10.r.v) T1_8.l T2_1.r T3_1.r T4_4.l T5_10.r suffix469 = some suffix522 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_1.r.v).add T4_4.l.v).add T5_10.r.v) T1_8.l T2_1.r T3_1.r T4_4.l T5_10.r ([0, 9, 1749353262128054502, 2892830159420880238, 9, 3978560842968834422, 1549633237005231858, 1793310263832738314, 9, 3797330539832235930, 1783891611006264158, 0, 335, 631, 335, 3464693441292928162, 631, 631, 335, 335, 631, 631, 335, 631, 335, 335, 335, 335, 335, 3107828598692026322, 335, 335, 335, 335, 335, 335, 335, 631, 335, 335, 1839969697288486918, 0, 335, 335, 335, 335, 335, 335, 335, 335, 4075763455950795190, 4337639349865059490, 3699883023453655246] ++ tail) = some tail from by
      intro tail
      rfl) suffix522
  | decide +kernel

theorem ok_root_1_4_10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_1.r.v).add T4_4.r.v).add T5_10.l.v) T1_8.l T2_1.r T3_1.r T4_4.r T5_10.l suffix522 = some suffix522 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_1.r.v).add T4_4.r.v).add T5_10.l.v) T1_8.l T2_1.r T3_1.r T4_4.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix522
  | decide +kernel

theorem ok_root_1_4_10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_1.r.v).add T4_4.r.v).add T5_10.r.v) T1_8.l T2_1.r T3_1.r T4_4.r T5_10.r suffix522 = some suffix524 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_1.r.v).add T4_4.r.v).add T5_10.r.v) T1_8.l T2_1.r T3_1.r T4_4.r T5_10.r ([0, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix524
  | decide +kernel

theorem ok_root_1_4_10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_1.l.v).add T4_4.l.v).add T5_10.l.v) T1_8.r T2_1.l T3_1.l T4_4.l T5_10.l suffix524 = some suffix524 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_1.l.v).add T4_4.l.v).add T5_10.l.v) T1_8.r T2_1.l T3_1.l T4_4.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix524
  | decide +kernel

theorem ok_root_1_4_10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_1.l.v).add T4_4.l.v).add T5_10.r.v) T1_8.r T2_1.l T3_1.l T4_4.l T5_10.r suffix524 = some suffix528 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_1.l.v).add T4_4.l.v).add T5_10.r.v) T1_8.r T2_1.l T3_1.l T4_4.l T5_10.r ([0, 6486851175333158, 5444377170395078, 6073425911725670] ++ tail) = some tail from by
      intro tail
      rfl) suffix528
  | decide +kernel

theorem ok_root_1_4_10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_1.l.v).add T4_4.r.v).add T5_10.l.v) T1_8.r T2_1.l T3_1.l T4_4.r T5_10.l suffix528 = some suffix528 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_1.l.v).add T4_4.r.v).add T5_10.l.v) T1_8.r T2_1.l T3_1.l T4_4.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix528
  | decide +kernel

theorem ok_root_1_4_10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_1.l.v).add T4_4.r.v).add T5_10.r.v) T1_8.r T2_1.l T3_1.l T4_4.r T5_10.r suffix528 = some suffix529 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_1.l.v).add T4_4.r.v).add T5_10.r.v) T1_8.r T2_1.l T3_1.l T4_4.r T5_10.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix529
  | decide +kernel

theorem ok_root_1_4_10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_1.r.v).add T4_4.l.v).add T5_10.l.v) T1_8.r T2_1.l T3_1.r T4_4.l T5_10.l suffix529 = some suffix529 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_1.r.v).add T4_4.l.v).add T5_10.l.v) T1_8.r T2_1.l T3_1.r T4_4.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix529
  | decide +kernel

theorem ok_root_1_4_10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_1.r.v).add T4_4.l.v).add T5_10.r.v) T1_8.r T2_1.l T3_1.r T4_4.l T5_10.r suffix529 = some suffix530 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_1.r.v).add T4_4.l.v).add T5_10.r.v) T1_8.r T2_1.l T3_1.r T4_4.l T5_10.r ([2017618993185188858] ++ tail) = some tail from by
      intro tail
      rfl) suffix530
  | decide +kernel

theorem ok_root_1_4_10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_1.r.v).add T4_4.r.v).add T5_10.l.v) T1_8.r T2_1.l T3_1.r T4_4.r T5_10.l suffix530 = some suffix530 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_1.r.v).add T4_4.r.v).add T5_10.l.v) T1_8.r T2_1.l T3_1.r T4_4.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix530
  | decide +kernel

theorem ok_root_1_4_10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_1.r.v).add T4_4.r.v).add T5_10.r.v) T1_8.r T2_1.l T3_1.r T4_4.r T5_10.r suffix530 = some suffix530 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_1.r.v).add T4_4.r.v).add T5_10.r.v) T1_8.r T2_1.l T3_1.r T4_4.r T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix530
  | decide +kernel

theorem ok_root_1_4_10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_1.l.v).add T4_4.l.v).add T5_10.l.v) T1_8.r T2_1.r T3_1.l T4_4.l T5_10.l suffix530 = some suffix538 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_1.l.v).add T4_4.l.v).add T5_10.l.v) T1_8.r T2_1.r T3_1.l T4_4.l T5_10.l ([0, 249435206645045794, 600759957894101298, 204997344927586074, 1041523383152683082, 564977452037948674, 609388924788460226, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix538
  | decide +kernel

theorem ok_root_1_4_10_b25_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_10.r.l.v) T1_8.r.l T2_1.r.l T3_1.l.l T4_4.l.l T5_10.r.l suffix539 = some suffix540 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_10.r.l.v) T1_8.r.l T2_1.r.l T3_1.l.l T4_4.l.l T5_10.r.l ([186481568884775754] ++ tail) = some tail from by
      intro tail
      rfl) suffix540
  | decide +kernel

theorem ok_root_1_4_10_b25_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_10.r.r.v) T1_8.r.l T2_1.r.l T3_1.l.l T4_4.l.l T5_10.r.r suffix540 = some suffix541 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_10.r.r.v) T1_8.r.l T2_1.r.l T3_1.l.l T4_4.l.l T5_10.r.r ([87569502874795142] ++ tail) = some tail from by
      intro tail
      rfl) suffix541
  | decide +kernel

theorem ok_root_1_4_10_b25_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_10.r.l.v) T1_8.r.l T2_1.r.l T3_1.l.l T4_4.l.r T5_10.r.l suffix541 = some suffix542 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_10.r.l.v) T1_8.r.l T2_1.r.l T3_1.l.l T4_4.l.r T5_10.r.l ([6891497388210490] ++ tail) = some tail from by
      intro tail
      rfl) suffix542
  | decide +kernel

theorem ok_root_1_4_10_b25_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_10.r.r.v) T1_8.r.l T2_1.r.l T3_1.l.l T4_4.l.r T5_10.r.r suffix542 = some suffix543 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_10.r.r.v) T1_8.r.l T2_1.r.l T3_1.l.l T4_4.l.r T5_10.r.r ([7023335695645258] ++ tail) = some tail from by
      intro tail
      rfl) suffix543
  | decide +kernel

theorem ok_root_1_4_10_b25_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_10.r.l.v) T1_8.r.l T2_1.r.l T3_1.l.r T4_4.l.l T5_10.r.l suffix543 = some suffix544 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_10.r.l.v) T1_8.r.l T2_1.r.l T3_1.l.r T4_4.l.l T5_10.r.l ([509918307517537138] ++ tail) = some tail from by
      intro tail
      rfl) suffix544
  | decide +kernel

theorem ok_root_1_4_10_b25_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_10.r.r.v) T1_8.r.l T2_1.r.l T3_1.l.r T4_4.l.l T5_10.r.r suffix544 = some suffix573 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_10.r.r.v) T1_8.r.l T2_1.r.l T3_1.l.r T4_4.l.l T5_10.r.r ([0, 335, 675, 335, 335, 675, 335, 335, 335, 335, 335, 335, 335, 335, 335, 582525656396029382, 675, 335, 675, 675, 335, 335, 675, 335, 335, 335, 335, 335, 335] ++ tail) = some tail from by
      intro tail
      rfl) suffix573
  | decide +kernel

theorem ok_root_1_4_10_b25_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_10.r.l.v) T1_8.r.l T2_1.r.l T3_1.l.r T4_4.l.r T5_10.r.l suffix573 = some suffix574 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_10.r.l.v) T1_8.r.l T2_1.r.l T3_1.l.r T4_4.l.r T5_10.r.l ([6495733810051082] ++ tail) = some tail from by
      intro tail
      rfl) suffix574
  | decide +kernel

theorem ok_root_1_4_10_b25_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_10.r.r.v) T1_8.r.l T2_1.r.l T3_1.l.r T4_4.l.r T5_10.r.r suffix574 = some suffix591 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_10.r.r.v) T1_8.r.l T2_1.r.l T3_1.l.r T4_4.l.r T5_10.r.r ([0, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335] ++ tail) = some tail from by
      intro tail
      rfl) suffix591
  | decide +kernel

theorem ok_root_1_4_10_b25_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_10.r.l.v) T1_8.r.l T2_1.r.r T3_1.l.l T4_4.l.l T5_10.r.l suffix591 = some suffix592 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_10.r.l.v) T1_8.r.l T2_1.r.r T3_1.l.l T4_4.l.l T5_10.r.l ([546804723287177802] ++ tail) = some tail from by
      intro tail
      rfl) suffix592
  | decide +kernel

theorem ok_root_1_4_10_b25_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_10.r.r.v) T1_8.r.l T2_1.r.r T3_1.l.l T4_4.l.l T5_10.r.r suffix592 = some suffix593 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_10.r.r.v) T1_8.r.l T2_1.r.r T3_1.l.l T4_4.l.l T5_10.r.r ([465898259668532082] ++ tail) = some tail from by
      intro tail
      rfl) suffix593
  | decide +kernel

theorem ok_root_1_4_10_b25_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_10.r.l.v) T1_8.r.l T2_1.r.r T3_1.l.l T4_4.l.r T5_10.r.l suffix593 = some suffix594 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_10.r.l.v) T1_8.r.l T2_1.r.r T3_1.l.l T4_4.l.r T5_10.r.l ([133027711836346418] ++ tail) = some tail from by
      intro tail
      rfl) suffix594
  | decide +kernel

theorem ok_root_1_4_10_b25_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_10.r.r.v) T1_8.r.l T2_1.r.r T3_1.l.l T4_4.l.r T5_10.r.r suffix594 = some suffix595 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_10.r.r.v) T1_8.r.l T2_1.r.r T3_1.l.l T4_4.l.r T5_10.r.r ([25090854393993578] ++ tail) = some tail from by
      intro tail
      rfl) suffix595
  | decide +kernel

theorem ok_root_1_4_10_b25_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_10.r.l.v) T1_8.r.l T2_1.r.r T3_1.l.r T4_4.l.l T5_10.r.l suffix595 = some suffix626 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_10.r.l.v) T1_8.r.l T2_1.r.r T3_1.l.r T4_4.l.l T5_10.r.l ([0, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335] ++ tail) = some tail from by
      intro tail
      rfl) suffix626
  | decide +kernel

theorem ok_root_1_4_10_b25_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_10.r.r.v) T1_8.r.l T2_1.r.r T3_1.l.r T4_4.l.l T5_10.r.r suffix626 = some suffix659 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_10.r.r.v) T1_8.r.l T2_1.r.r T3_1.l.r T4_4.l.l T5_10.r.r ([0, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335] ++ tail) = some tail from by
      intro tail
      rfl) suffix659
  | decide +kernel

theorem ok_root_1_4_10_b25_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_10.r.l.v) T1_8.r.l T2_1.r.r T3_1.l.r T4_4.l.r T5_10.r.l suffix659 = some suffix681 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_10.r.l.v) T1_8.r.l T2_1.r.r T3_1.l.r T4_4.l.r T5_10.r.l ([0, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335] ++ tail) = some tail from by
      intro tail
      rfl) suffix681
  | decide +kernel

theorem ok_root_1_4_10_b25_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_10.r.r.v) T1_8.r.l T2_1.r.r T3_1.l.r T4_4.l.r T5_10.r.r suffix681 = some suffix714 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_10.r.r.v) T1_8.r.l T2_1.r.r T3_1.l.r T4_4.l.r T5_10.r.r ([0, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335] ++ tail) = some tail from by
      intro tail
      rfl) suffix714
  | decide +kernel

theorem ok_root_1_4_10_b25_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_10.r.l.v) T1_8.r.r T2_1.r.l T3_1.l.l T4_4.l.l T5_10.r.l suffix714 = some suffix715 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_10.r.l.v) T1_8.r.r T2_1.r.l T3_1.l.l T4_4.l.l T5_10.r.l ([186068152177515702] ++ tail) = some tail from by
      intro tail
      rfl) suffix715
  | decide +kernel

theorem ok_root_1_4_10_b25_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_10.r.r.v) T1_8.r.r T2_1.r.l T3_1.l.l T4_4.l.l T5_10.r.r suffix715 = some suffix716 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_10.r.r.v) T1_8.r.r T2_1.r.l T3_1.l.l T4_4.l.l T5_10.r.r ([87147290049388014] ++ tail) = some tail from by
      intro tail
      rfl) suffix716
  | decide +kernel

theorem ok_root_1_4_10_b25_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_10.r.l.v) T1_8.r.r T2_1.r.l T3_1.l.l T4_4.l.r T5_10.r.l suffix716 = some suffix717 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_10.r.l.v) T1_8.r.r T2_1.r.l T3_1.l.l T4_4.l.r T5_10.r.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix717
  | decide +kernel

theorem ok_root_1_4_10_b25_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_10.r.r.v) T1_8.r.r T2_1.r.l T3_1.l.l T4_4.l.r T5_10.r.r suffix717 = some suffix718 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_10.r.r.v) T1_8.r.r T2_1.r.l T3_1.l.l T4_4.l.r T5_10.r.r ([6662652592643010] ++ tail) = some tail from by
      intro tail
      rfl) suffix718
  | decide +kernel

theorem ok_root_1_4_10_b25_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_10.r.l.v) T1_8.r.r T2_1.r.l T3_1.l.r T4_4.l.l T5_10.r.l suffix718 = some suffix719 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_10.r.l.v) T1_8.r.r T2_1.r.l T3_1.l.r T4_4.l.l T5_10.r.l ([644261035717709270] ++ tail) = some tail from by
      intro tail
      rfl) suffix719
  | decide +kernel

theorem ok_root_1_4_10_b25_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_10.r.r.v) T1_8.r.r T2_1.r.l T3_1.l.r T4_4.l.l T5_10.r.r suffix719 = some suffix720 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_10.r.r.v) T1_8.r.r T2_1.r.l T3_1.l.r T4_4.l.l T5_10.r.r ([491270478104477694] ++ tail) = some tail from by
      intro tail
      rfl) suffix720
  | decide +kernel

theorem ok_root_1_4_10_b25_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_10.r.l.v) T1_8.r.r T2_1.r.l T3_1.l.r T4_4.l.r T5_10.r.l suffix720 = some suffix721 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_10.r.l.v) T1_8.r.r T2_1.r.l T3_1.l.r T4_4.l.r T5_10.r.l ([5748099743181586] ++ tail) = some tail from by
      intro tail
      rfl) suffix721
  | decide +kernel

theorem ok_root_1_4_10_b25_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_10.r.r.v) T1_8.r.r T2_1.r.l T3_1.l.r T4_4.l.r T5_10.r.r suffix721 = some suffix734 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_10.r.r.v) T1_8.r.r T2_1.r.l T3_1.l.r T4_4.l.r T5_10.r.r ([0, 6733407573154950, 335, 335, 335, 335, 335, 335, 335, 285551963763555734, 335, 335, 335] ++ tail) = some tail from by
      intro tail
      rfl) suffix734
  | decide +kernel

theorem ok_root_1_4_10_b25_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_10.r.l.v) T1_8.r.r T2_1.r.r T3_1.l.l T4_4.l.l T5_10.r.l suffix734 = some suffix735 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_10.r.l.v) T1_8.r.r T2_1.r.r T3_1.l.l T4_4.l.l T5_10.r.l ([564423297233501130] ++ tail) = some tail from by
      intro tail
      rfl) suffix735
  | decide +kernel

theorem ok_root_1_4_10_b25_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_10.r.r.v) T1_8.r.r T2_1.r.r T3_1.l.l T4_4.l.l T5_10.r.r suffix735 = some suffix736 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_10.r.r.v) T1_8.r.r T2_1.r.r T3_1.l.l T4_4.l.l T5_10.r.r ([483508037505088734] ++ tail) = some tail from by
      intro tail
      rfl) suffix736
  | decide +kernel

theorem ok_root_1_4_10_b25_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_10.r.l.v) T1_8.r.r T2_1.r.r T3_1.l.l T4_4.l.r T5_10.r.l suffix736 = some suffix737 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_10.r.l.v) T1_8.r.r T2_1.r.r T3_1.l.l T4_4.l.r T5_10.r.l ([87604687096650266] ++ tail) = some tail from by
      intro tail
      rfl) suffix737
  | decide +kernel

theorem ok_root_1_4_10_b25_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_10.r.r.v) T1_8.r.r T2_1.r.r T3_1.l.l T4_4.l.r T5_10.r.r suffix737 = some suffix738 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_10.r.r.v) T1_8.r.r T2_1.r.r T3_1.l.l T4_4.l.r T5_10.r.r ([6663021909318474] ++ tail) = some tail from by
      intro tail
      rfl) suffix738
  | decide +kernel

theorem ok_root_1_4_10_b25_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_10.r.l.v) T1_8.r.r T2_1.r.r T3_1.l.r T4_4.l.l T5_10.r.l suffix738 = some suffix752 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_10.r.l.v) T1_8.r.r T2_1.r.r T3_1.l.r T4_4.l.l T5_10.r.l ([0, 335, 335, 335, 17, 335, 335, 335, 335, 335, 335, 17, 335, 335] ++ tail) = some tail from by
      intro tail
      rfl) suffix752
  | decide +kernel

theorem ok_root_1_4_10_b25_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_10.r.r.v) T1_8.r.r T2_1.r.r T3_1.l.r T4_4.l.l T5_10.r.r suffix752 = some suffix784 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_10.r.r.v) T1_8.r.r T2_1.r.r T3_1.l.r T4_4.l.l T5_10.r.r ([0, 335, 675, 335, 335, 335, 335, 335, 335, 335, 675, 335, 335, 335, 335, 335, 335, 17, 675, 335, 675, 675, 335, 335, 675, 675, 335, 335, 17, 675, 335, 335] ++ tail) = some tail from by
      intro tail
      rfl) suffix784
  | decide +kernel

theorem ok_root_1_4_10_b25_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_10.r.l.v) T1_8.r.r T2_1.r.r T3_1.l.r T4_4.l.r T5_10.r.l suffix784 = some suffix799 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_10.r.l.v) T1_8.r.r T2_1.r.r T3_1.l.r T4_4.l.r T5_10.r.l ([0, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335] ++ tail) = some tail from by
      intro tail
      rfl) suffix799
  | decide +kernel

theorem ok_root_1_4_10_b25_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_10.r.r.v) T1_8.r.r T2_1.r.r T3_1.l.r T4_4.l.r T5_10.r.r suffix799 = some suffix832 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_10.r.r.v) T1_8.r.r T2_1.r.r T3_1.l.r T4_4.l.r T5_10.r.r ([0, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335] ++ tail) = some tail from by
      intro tail
      rfl) suffix832
  | decide +kernel

theorem ok_root_1_4_10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_1.l.v).add T4_4.l.v).add T5_10.r.v) T1_8.r T2_1.r T3_1.l T4_4.l T5_10.r suffix538 = some suffix832 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_1.r T3_1.l T4_4.l T5_10.r suffix539 = some suffix832
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix714)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix591)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix543)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix541)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix540)
            · exact ok_root_1_4_10_b25_b0
            · exact ok_root_1_4_10_b25_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix542)
            · exact ok_root_1_4_10_b25_b2
            · exact ok_root_1_4_10_b25_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix573)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix544)
            · exact ok_root_1_4_10_b25_b4
            · exact ok_root_1_4_10_b25_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix574)
            · exact ok_root_1_4_10_b25_b6
            · exact ok_root_1_4_10_b25_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix595)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix593)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix592)
            · exact ok_root_1_4_10_b25_b8
            · exact ok_root_1_4_10_b25_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix594)
            · exact ok_root_1_4_10_b25_b10
            · exact ok_root_1_4_10_b25_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix659)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix626)
            · exact ok_root_1_4_10_b25_b12
            · exact ok_root_1_4_10_b25_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix681)
            · exact ok_root_1_4_10_b25_b14
            · exact ok_root_1_4_10_b25_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix734)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix718)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix716)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix715)
            · exact ok_root_1_4_10_b25_b16
            · exact ok_root_1_4_10_b25_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix717)
            · exact ok_root_1_4_10_b25_b18
            · exact ok_root_1_4_10_b25_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix720)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix719)
            · exact ok_root_1_4_10_b25_b20
            · exact ok_root_1_4_10_b25_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix721)
            · exact ok_root_1_4_10_b25_b22
            · exact ok_root_1_4_10_b25_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix738)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix736)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix735)
            · exact ok_root_1_4_10_b25_b24
            · exact ok_root_1_4_10_b25_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix737)
            · exact ok_root_1_4_10_b25_b26
            · exact ok_root_1_4_10_b25_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix784)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix752)
            · exact ok_root_1_4_10_b25_b28
            · exact ok_root_1_4_10_b25_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix799)
            · exact ok_root_1_4_10_b25_b30
            · exact ok_root_1_4_10_b25_b31

theorem ok_root_1_4_10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_1.l.v).add T4_4.r.v).add T5_10.l.v) T1_8.r T2_1.r T3_1.l T4_4.r T5_10.l suffix832 = some suffix833 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_1.l.v).add T4_4.r.v).add T5_10.l.v) T1_8.r T2_1.r T3_1.l T4_4.r T5_10.l ([6381453245662442] ++ tail) = some tail from by
      intro tail
      rfl) suffix833
  | decide +kernel

theorem ok_root_1_4_10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_1.l.v).add T4_4.r.v).add T5_10.r.v) T1_8.r T2_1.r T3_1.l T4_4.r T5_10.r suffix833 = some suffix893 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_1.l.v).add T4_4.r.v).add T5_10.r.v) T1_8.r T2_1.r T3_1.l T4_4.r T5_10.r ([0, 21, 7524069533382226, 7375299936040482, 7498342158866210, 7498531758633582, 0, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 197277880945746358, 21, 195086060352133254, 21, 7120032442956066, 5654337086121250, 0, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 7568204340856114] ++ tail) = some tail from by
      intro tail
      rfl) suffix893
  | decide +kernel

theorem ok_root_1_4_10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_1.r.v).add T4_4.l.v).add T5_10.l.v) T1_8.r T2_1.r T3_1.r T4_4.l T5_10.l suffix893 = some suffix894 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_1.r.v).add T4_4.l.v).add T5_10.l.v) T1_8.r T2_1.r T3_1.r T4_4.l T5_10.l ([1999606376818763338] ++ tail) = some tail from by
      intro tail
      rfl) suffix894
  | decide +kernel

theorem ok_root_1_4_10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_1.r.v).add T4_4.l.v).add T5_10.r.v) T1_8.r T2_1.r T3_1.r T4_4.l T5_10.r suffix894 = some suffix1061 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_1.r.v).add T4_4.l.v).add T5_10.r.v) T1_8.r T2_1.r T3_1.r T4_4.l T5_10.r ([0, 1990598528809814626, 0, 335, 335, 335, 335, 17, 335, 335, 335, 335, 335, 0, 335, 335, 335, 335, 335, 3832568100230011434, 0, 335, 335, 335, 335, 335, 335, 335, 335, 335, 0, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 0, 335, 335, 335, 335, 335, 335, 335, 335, 0, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 17, 3166036790908163846, 0, 335, 335, 335, 335, 335, 335, 335, 335, 2359893044664446294, 0, 335, 335, 335, 335, 17, 0, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 0, 335, 335, 335, 335, 0, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 17, 4310125170065880938] ++ tail) = some tail from by
      intro tail
      rfl) suffix1061
  | decide +kernel

theorem ok_root_1_4_10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_1.r.v).add T4_4.r.v).add T5_10.l.v) T1_8.r T2_1.r T3_1.r T4_4.r T5_10.l suffix1061 = some suffix1061 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_1.r.v).add T4_4.r.v).add T5_10.l.v) T1_8.r T2_1.r T3_1.r T4_4.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1061
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay08_01
