import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell08_00
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay08_00
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_8.v).add T2_0.v).add v.v) T1_8 T2_0 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix15 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([0, 1079589051457880062, 1237170490513247678, 0, 0, 1123571780091387414, 1106250223687356414, 0, 421378789248573438, 0, 891338899205868194, 8871871858207790, 0, 8952578310585382, 1607782337846819514] ++ tail) = some tail from by
      intro tail
      rfl) suffix15
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix15 = some suffix63 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([1640598887961890078, 1757494566951873558, 2323865410910784194, 2533855339985247846, 13, 2299588993570597626, 0, 0, 1559927813203566454, 2254429852639014606, 0, 0, 0, 0, 0, 8311223452818146, 17, 8363222681856130, 8944782031059482, 0, 21, 8293648890485782, 855680719158004490, 1373217895475059538, 229680676521322762, 306240547999206362, 0, 990790330955954514, 5, 8344951622879938, 8979686802480246, 0, 1732392568274033702, 5, 7785670451940750, 467251152346423254, 8072899778775898, 8212976361860310, 0, 0, 0, 1363441764072954602, 1633785327627803338, 2065765446392486538, 8575345780063534, 314696653653155406, 1218861412353768750, 1525149927745788842] ++ tail) = some tail from by
      intro tail
      rfl) suffix63
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix63 = some suffix215 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([2686286595208543806, 686521862022311450, 1909939654473977822, 2044757373143633422, 3235320437980261250, 1981591693310676094, 4608739676367408270, 0, 9, 3281127422611586214, 0, 0, 3880009414236599698, 3664109310599157962, 0, 3281331383468815386, 3553345259198803070, 0, 13, 0, 3426118455999328334, 2949029359865360390, 0, 3417009467587408054, 0, 0, 8372941815007186, 0, 7497486534167266, 8252963640161734, 0, 7503900075051618, 0, 126099623618045762, 2003001838965626930, 8346433830741346, 1570691940205516410, 21, 8399127811017378, 21, 7994533528815914, 0, 592832638973123758, 1703681761017577046, 1038979826561587826, 5, 6890119274596946, 1171901106818620742, 444241665427773458, 979403829411961418, 8226068524608406, 6377965959049094, 7426774116572862, 1041855431976656894, 21, 6167465057217966, 7004664773479566, 482947549797228542, 7048121928812586, 0, 21, 0, 6617629018114106, 644698819037629502, 1397844315597789466, 1972918764877913302, 21, 21, 7211902007752738, 5232029869821750, 21, 5293748273638718, 7620081553238634, 0, 21, 21, 6431725121326582, 21, 0, 21, 0, 1406972303262096782, 536375440274885918, 6098083631139998, 0, 0, 737327410382379978, 1165437775575521994, 0, 5, 2740285657921362290, 5, 1695916754204630118, 2163410961417903398, 5, 1236303782728441022, 1883721862391799286, 2245048354574703362, 5, 1876658916155202306, 2155512382703540930, 0, 611280083454617690, 0, 2650002885651208450, 2802377150311701218, 799164631372766214, 1414675072781655838, 2118728014878481130, 2442168585150274598, 492708750546897602, 869203308551053102, 2297591954487123102, 2065018452610915186, 7906731343965186, 0, 7550013053242974, 7215813226212638, 249275171634221054, 349543539468041966, 1172399772095578110, 530624307928456654, 1052342198177111438, 7392065656769258, 0, 6987175038192642, 5825894079500110, 205102896101932502, 897288949159362558, 21, 5738036153396726, 33711023682211006, 518590996843167742, 21, 21, 6344897223167726, 21, 169830562449538478, 502085384919326478, 0, 1744254331969871846, 1720919718778379734, 2370480229417229314, 447785716945420286, 5197519048404942, 1086141332466384894, 1894224687949421926, 7287079114104782, 1696365722324033390, 0, 1506467266152275606, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix215
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix215 = some suffix278 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([2812009187737870310, 0, 2278829500032348006, 3342760543832944086, 3037074024726138158, 3716730282668403682, 3172287283196152730, 4176877555934190766, 0, 0, 4608608447888110526, 3815686011341146946, 4320728860101470674, 4609206444090578506, 4608600592077292946, 0, 3798665408202928838, 3380173699007444482, 3735589003029804370, 3544339386573424698, 3461552882272709154, 0, 3970635819273285638, 3889097106345095174, 4087887481225507366, 13, 4456902043083468806, 3601758910948724742, 0, 3443751096323526662, 3218790700174004230, 3443452587548168198, 3110581704846282758, 3763941792152547342, 3047769421008056854, 3390195401460518918, 3047949183663812614, 3745563103215554566, 3254794541256528214, 3254925410599940102, 3047813239329378310, 0, 3466887987519901702, 0, 3074856003761672198, 2921677025547751430, 0, 1, 0, 6222178154825834, 0, 0, 0, 0, 49829865227390966, 131761072709898078, 0, 1549246121868020814, 4608283778518750, 1103390127278419742, 2524763197836106674, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix278
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix278 = some suffix297 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([21, 21, 0, 0, 3715476945423795426, 3922642494032036954, 3916618755085532246, 0, 21, 3425982920327585798, 0, 3754350855486451718, 3146786680970743814, 3020756689112764422, 0, 0, 1, 1, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix297
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix297 = some suffix304 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([4094861585567195142, 1, 1, 2659625415989338118, 2667964447467069446, 2992680836180639750, 2838433244560482638] ++ tail) = some tail from by
      intro tail
      rfl) suffix304
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix304 = some suffix353 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([0, 3289908959512559622, 0, 2422944656269648914, 0, 2504643241259360262, 2946712370507309062, 3288242758117801990, 3388003346170937350, 2909333665519370518, 3288392145829502982, 2180559740397248518, 2703623311432179718, 0, 3473782532000440326, 2929569118315200518, 2874387273987090058, 0, 0, 1783856143166792390, 2486988967226253614, 1694469004629673162, 1811946087899029510, 2314858205317989418, 2918621773041492422, 1756411529351390882, 2225154545248494962, 1207061397027561782, 2171666632855035910, 1162666334428554006, 0, 3145221812331397142, 3518501216778182854, 2928835926826173818, 2802886744672903174, 2190334541005652462, 2339889489844319442, 3028990730789117958, 3334822912676331526, 3099615624799577554, 2549045778247936314, 0, 0, 9, 2407932169256180034, 0, 7213792255765410, 7171276524010386, 1489119376035551978] ++ tail) = some tail from by
      intro tail
      rfl) suffix353
  | decide +kernel

noncomputable def run_root_7 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_8.v).add T2_0.v).add T3_7.v).add v.v) T1_8 T2_0 T3_7 v L5

theorem ok_root_7_0 : run_root_7 T4_0 suffix353 = some suffix354 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_0 ([1983698924589816862] ++ tail) = some tail from by
      intro tail
      rfl) suffix354
  | decide +kernel

theorem ok_root_7_1 : run_root_7 T4_1 suffix354 = some suffix354 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix354
  | decide +kernel

theorem ok_root_7_2 : run_root_7 T4_2 suffix354 = some suffix354 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix354
  | decide +kernel

theorem ok_root_7_3 : run_root_7 T4_3 suffix354 = some suffix354 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix354
  | decide +kernel

theorem ok_root_7_4 : run_root_7 T4_4 suffix354 = some suffix355 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_4 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix355
  | decide +kernel

noncomputable def run_root_7_5 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_0.v).add T3_7.v).add T4_5.v).add v.v) T1_8 T2_0 T3_7 T4_5 v

theorem ok_root_7_5_0 : run_root_7_5 T5_0 suffix355 = some suffix355 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_5 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix355
  | decide +kernel

theorem ok_root_7_5_1 : run_root_7_5 T5_1 suffix355 = some suffix355 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_5 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix355
  | decide +kernel

theorem ok_root_7_5_2 : run_root_7_5 T5_2 suffix355 = some suffix355 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_5 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix355
  | decide +kernel

theorem ok_root_7_5_3 : run_root_7_5 T5_3 suffix355 = some suffix355 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_5 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix355
  | decide +kernel

theorem ok_root_7_5_4 : run_root_7_5 T5_4 suffix355 = some suffix355 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_5 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix355
  | decide +kernel

theorem ok_root_7_5_5 : run_root_7_5 T5_5 suffix355 = some suffix355 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_5 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix355
  | decide +kernel

theorem ok_root_7_5_6 : run_root_7_5 T5_6 suffix355 = some suffix355 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_5 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix355
  | decide +kernel

theorem ok_root_7_5_7 : run_root_7_5 T5_7 suffix355 = some suffix355 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_5 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix355
  | decide +kernel

theorem ok_root_7_5_8 : run_root_7_5 T5_8 suffix355 = some suffix355 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_5 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix355
  | decide +kernel

theorem ok_root_7_5_9 : run_root_7_5 T5_9 suffix355 = some suffix359 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_5 T5_9 ([0, 1162465256943502262, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix359
  | decide +kernel

theorem ok_root_7_5_10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_7.l.v).add T4_5.l.v).add T5_10.l.v) T1_8.l T2_0.l T3_7.l T4_5.l T5_10.l suffix360 = some suffix361 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_7.l.v).add T4_5.l.v).add T5_10.l.v) T1_8.l T2_0.l T3_7.l T4_5.l T5_10.l ([2883556972539301894] ++ tail) = some tail from by
      intro tail
      rfl) suffix361
  | decide +kernel

theorem ok_root_7_5_10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_7.l.v).add T4_5.l.v).add T5_10.r.v) T1_8.l T2_0.l T3_7.l T4_5.l T5_10.r suffix361 = some suffix361 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_7.l.v).add T4_5.l.v).add T5_10.r.v) T1_8.l T2_0.l T3_7.l T4_5.l T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix361
  | decide +kernel

theorem ok_root_7_5_10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_7.l.v).add T4_5.r.v).add T5_10.l.v) T1_8.l T2_0.l T3_7.l T4_5.r T5_10.l suffix361 = some suffix369 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_7.l.v).add T4_5.r.v).add T5_10.l.v) T1_8.l T2_0.l T3_7.l T4_5.r T5_10.l ([0, 2946092272012926982, 2252098348270018790, 2720683626770186366, 1846941885530947934, 2522736692995318030, 2054388599534895110, 1469097068019695686] ++ tail) = some tail from by
      intro tail
      rfl) suffix369
  | decide +kernel

theorem ok_root_7_5_10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_7.l.v).add T4_5.r.v).add T5_10.r.v) T1_8.l T2_0.l T3_7.l T4_5.r T5_10.r suffix369 = some suffix377 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_7.l.v).add T4_5.r.v).add T5_10.r.v) T1_8.l T2_0.l T3_7.l T4_5.r T5_10.r ([0, 3324693484443901958, 3216352015556141102, 3707569516848328710, 3270676935168651510, 5, 2577087304776458246, 2307025714061828102] ++ tail) = some tail from by
      intro tail
      rfl) suffix377
  | decide +kernel

theorem ok_root_7_5_10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_7.r.v).add T4_5.l.v).add T5_10.l.v) T1_8.l T2_0.l T3_7.r T4_5.l T5_10.l suffix377 = some suffix377 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_7.r.v).add T4_5.l.v).add T5_10.l.v) T1_8.l T2_0.l T3_7.r T4_5.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix377
  | decide +kernel

theorem ok_root_7_5_10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_7.r.v).add T4_5.l.v).add T5_10.r.v) T1_8.l T2_0.l T3_7.r T4_5.l T5_10.r suffix377 = some suffix377 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_7.r.v).add T4_5.l.v).add T5_10.r.v) T1_8.l T2_0.l T3_7.r T4_5.l T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix377
  | decide +kernel

theorem ok_root_7_5_10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_7.r.v).add T4_5.r.v).add T5_10.l.v) T1_8.l T2_0.l T3_7.r T4_5.r T5_10.l suffix377 = some suffix378 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_7.r.v).add T4_5.r.v).add T5_10.l.v) T1_8.l T2_0.l T3_7.r T4_5.r T5_10.l ([1379988247236875770] ++ tail) = some tail from by
      intro tail
      rfl) suffix378
  | decide +kernel

theorem ok_root_7_5_10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_7.r.v).add T4_5.r.v).add T5_10.r.v) T1_8.l T2_0.l T3_7.r T4_5.r T5_10.r suffix378 = some suffix380 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_7.r.v).add T4_5.r.v).add T5_10.r.v) T1_8.l T2_0.l T3_7.r T4_5.r T5_10.r ([0, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix380
  | decide +kernel

theorem ok_root_7_5_10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_7.l.v).add T4_5.l.v).add T5_10.l.v) T1_8.l T2_0.r T3_7.l T4_5.l T5_10.l suffix380 = some suffix380 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_7.l.v).add T4_5.l.v).add T5_10.l.v) T1_8.l T2_0.r T3_7.l T4_5.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix380
  | decide +kernel

theorem ok_root_7_5_10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_7.l.v).add T4_5.l.v).add T5_10.r.v) T1_8.l T2_0.r T3_7.l T4_5.l T5_10.r suffix380 = some suffix380 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_7.l.v).add T4_5.l.v).add T5_10.r.v) T1_8.l T2_0.r T3_7.l T4_5.l T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix380
  | decide +kernel

theorem ok_root_7_5_10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_7.l.v).add T4_5.r.v).add T5_10.l.v) T1_8.l T2_0.r T3_7.l T4_5.r T5_10.l suffix380 = some suffix380 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_7.l.v).add T4_5.r.v).add T5_10.l.v) T1_8.l T2_0.r T3_7.l T4_5.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix380
  | decide +kernel

theorem ok_root_7_5_10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_7.l.v).add T4_5.r.v).add T5_10.r.v) T1_8.l T2_0.r T3_7.l T4_5.r T5_10.r suffix380 = some suffix381 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_7.l.v).add T4_5.r.v).add T5_10.r.v) T1_8.l T2_0.r T3_7.l T4_5.r T5_10.r ([2064596344833196038] ++ tail) = some tail from by
      intro tail
      rfl) suffix381
  | decide +kernel

theorem ok_root_7_5_10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_7.r.v).add T4_5.l.v).add T5_10.l.v) T1_8.l T2_0.r T3_7.r T4_5.l T5_10.l suffix381 = some suffix381 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_7.r.v).add T4_5.l.v).add T5_10.l.v) T1_8.l T2_0.r T3_7.r T4_5.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix381
  | decide +kernel

theorem ok_root_7_5_10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_7.r.v).add T4_5.l.v).add T5_10.r.v) T1_8.l T2_0.r T3_7.r T4_5.l T5_10.r suffix381 = some suffix381 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_7.r.v).add T4_5.l.v).add T5_10.r.v) T1_8.l T2_0.r T3_7.r T4_5.l T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix381
  | decide +kernel

theorem ok_root_7_5_10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_7.r.v).add T4_5.r.v).add T5_10.l.v) T1_8.l T2_0.r T3_7.r T4_5.r T5_10.l suffix381 = some suffix381 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_7.r.v).add T4_5.r.v).add T5_10.l.v) T1_8.l T2_0.r T3_7.r T4_5.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix381
  | decide +kernel

theorem ok_root_7_5_10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_7.r.v).add T4_5.r.v).add T5_10.r.v) T1_8.l T2_0.r T3_7.r T4_5.r T5_10.r suffix381 = some suffix381 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_7.r.v).add T4_5.r.v).add T5_10.r.v) T1_8.l T2_0.r T3_7.r T4_5.r T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix381
  | decide +kernel

theorem ok_root_7_5_10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.l.v).add T3_7.l.v).add T4_5.l.v).add T5_10.l.v) T1_8.r T2_0.l T3_7.l T4_5.l T5_10.l suffix381 = some suffix384 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.l.v).add T3_7.l.v).add T4_5.l.v).add T5_10.l.v) T1_8.r T2_0.l T3_7.l T4_5.l T5_10.l ([0, 3306081037475217414, 3490817012464476166] ++ tail) = some tail from by
      intro tail
      rfl) suffix384
  | decide +kernel

theorem ok_root_7_5_10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.l.v).add T3_7.l.v).add T4_5.l.v).add T5_10.r.v) T1_8.r T2_0.l T3_7.l T4_5.l T5_10.r suffix384 = some suffix385 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.l.v).add T3_7.l.v).add T4_5.l.v).add T5_10.r.v) T1_8.r T2_0.l T3_7.l T4_5.l T5_10.r ([3752874579048845318] ++ tail) = some tail from by
      intro tail
      rfl) suffix385
  | decide +kernel

theorem ok_root_7_5_10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.l.v).add T3_7.l.v).add T4_5.r.v).add T5_10.l.v) T1_8.r T2_0.l T3_7.l T4_5.r T5_10.l suffix385 = some suffix493 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.l.v).add T3_7.l.v).add T4_5.r.v).add T5_10.l.v) T1_8.r T2_0.l T3_7.l T4_5.r T5_10.l ([0, 2711263165762584582, 3080909955471794182, 2440959158470754614, 2864543616479379662, 13, 3117027151515484166, 2071734804446921086, 0, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 2495767562107953158, 1630417233860321286, 2198213499411595270, 2162651221345730566, 13, 1612948373221146734, 2801246973857046798, 3224664469458042886, 2567059655719412318, 2981390778705658190, 2648125024495485230, 3314754509390438406, 2296844047368749742, 0, 879, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 879, 879, 879, 879, 879, 879, 879, 587, 879, 879, 879, 587, 879, 587, 879, 587, 2594556482890833926, 1864498612074725638, 2332960831314583558, 2261422609937973254, 1121712965875048950, 0, 587, 587, 587, 587, 587, 587, 587, 587, 879, 879, 879, 587, 587, 879, 587, 879, 879, 879, 587] ++ tail) = some tail from by
      intro tail
      rfl) suffix493
  | decide +kernel

theorem ok_root_7_5_10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.l.v).add T3_7.l.v).add T4_5.r.v).add T5_10.r.v) T1_8.r T2_0.l T3_7.l T4_5.r T5_10.r suffix493 = some suffix734 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.l.v).add T3_7.l.v).add T4_5.r.v).add T5_10.r.v) T1_8.r T2_0.l T3_7.l T4_5.r T5_10.r ([0, 3450539135840239622, 3806657504483598342, 3342223982150025342, 3806446261072142430, 3761454996731359238, 4410417176385687598, 0, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 4248172944406163798, 2901363958262685702, 1, 2720956167938367494, 3189655653855174662, 2847501486267064326, 3464819747043950598, 0, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 0, 587, 587, 587, 587, 587, 587, 587, 587, 587, 247, 247, 587, 587, 247, 3571828402469576710, 3923487134762418182, 3432031971647865054, 3887273413824528566, 3959252671802478598, 4608298358505934902, 0, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 879, 879, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 0, 587, 967, 587, 967, 587, 587, 587, 587, 879, 587, 587, 587, 587, 587, 587, 879, 879, 879, 879, 879, 879, 587, 879, 879, 879, 587, 879, 587, 879, 587, 587, 3000205629825499142, 3360809997311909894, 2846757847459561478, 3315501288063262726, 0, 587, 587, 587, 587, 879, 587, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 3617757364831272966, 0, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 879, 587, 587, 587, 587, 587, 587, 587, 0, 587, 587, 587, 587, 587, 587, 587, 587, 587, 967, 247, 247, 587, 587, 587, 247, 587, 879, 587, 587, 587, 587, 587, 587, 879, 879, 587, 247, 587, 587, 587, 587] ++ tail) = some tail from by
      intro tail
      rfl) suffix734
  | decide +kernel

theorem ok_root_7_5_10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.l.v).add T3_7.r.v).add T4_5.l.v).add T5_10.l.v) T1_8.r T2_0.l T3_7.r T4_5.l T5_10.l suffix734 = some suffix735 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.l.v).add T3_7.r.v).add T4_5.l.v).add T5_10.l.v) T1_8.r T2_0.l T3_7.r T4_5.l T5_10.l ([3145311338746967426] ++ tail) = some tail from by
      intro tail
      rfl) suffix735
  | decide +kernel

theorem ok_root_7_5_10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.l.v).add T3_7.r.v).add T4_5.l.v).add T5_10.r.v) T1_8.r T2_0.l T3_7.r T4_5.l T5_10.r suffix735 = some suffix736 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.l.v).add T3_7.r.v).add T4_5.l.v).add T5_10.r.v) T1_8.r T2_0.l T3_7.r T4_5.l T5_10.r ([3537669254344086858] ++ tail) = some tail from by
      intro tail
      rfl) suffix736
  | decide +kernel

theorem ok_root_7_5_10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.l.v).add T3_7.r.v).add T4_5.r.v).add T5_10.l.v) T1_8.r T2_0.l T3_7.r T4_5.r T5_10.l suffix736 = some suffix789 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.l.v).add T3_7.r.v).add T4_5.r.v).add T5_10.l.v) T1_8.r T2_0.l T3_7.r T4_5.r T5_10.l ([0, 2919814699136987942, 1424254585011782842, 2307193208583009386, 1687741137030224762, 889060702463993018, 13, 3108737184648803286, 1563980521251641866, 0, 879, 587, 587, 587, 587, 879, 587, 587, 587, 587, 587, 587, 587, 879, 879, 879, 587, 879, 879, 879, 879, 879, 587, 879, 587, 879, 879, 587, 2480480275167976370, 647273557450517726, 1724103995511070150, 13, 13, 0, 587, 587, 587, 587, 879, 587, 587, 587, 521493275524221930] ++ tail) = some tail from by
      intro tail
      rfl) suffix789
  | decide +kernel

theorem ok_root_7_5_10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.l.v).add T3_7.r.v).add T4_5.r.v).add T5_10.r.v) T1_8.r T2_0.l T3_7.r T4_5.r T5_10.r suffix789 = some suffix916 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.l.v).add T3_7.r.v).add T4_5.r.v).add T5_10.r.v) T1_8.r T2_0.l T3_7.r T4_5.r T5_10.r ([0, 3519355566038193298, 1786301184848435126, 5, 5, 0, 587, 587, 587, 587, 587, 587, 587, 587, 3164037499966198826, 3807445230236472538, 3897991434283783722, 0, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 879, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 0, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 3101786907890162346, 2777769412336295006, 5, 2668246437645472614, 3772041144423158654, 0, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 0, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 1454037182083837038, 2589225269470436534] ++ tail) = some tail from by
      intro tail
      rfl) suffix916
  | decide +kernel

theorem ok_root_7_5_10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.r.v).add T3_7.l.v).add T4_5.l.v).add T5_10.l.v) T1_8.r T2_0.r T3_7.l T4_5.l T5_10.l suffix916 = some suffix916 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.r.v).add T3_7.l.v).add T4_5.l.v).add T5_10.l.v) T1_8.r T2_0.r T3_7.l T4_5.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix916
  | decide +kernel

theorem ok_root_7_5_10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.r.v).add T3_7.l.v).add T4_5.l.v).add T5_10.r.v) T1_8.r T2_0.r T3_7.l T4_5.l T5_10.r suffix916 = some suffix917 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.r.v).add T3_7.l.v).add T4_5.l.v).add T5_10.r.v) T1_8.r T2_0.r T3_7.l T4_5.l T5_10.r ([2992337626861346822] ++ tail) = some tail from by
      intro tail
      rfl) suffix917
  | decide +kernel

theorem ok_root_7_5_10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.r.v).add T3_7.l.v).add T4_5.r.v).add T5_10.l.v) T1_8.r T2_0.r T3_7.l T4_5.r T5_10.l suffix917 = some suffix920 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.r.v).add T3_7.l.v).add T4_5.r.v).add T5_10.l.v) T1_8.r T2_0.r T3_7.l T4_5.r T5_10.l ([0, 1675813697788674054, 897139914589602166] ++ tail) = some tail from by
      intro tail
      rfl) suffix920
  | decide +kernel

theorem ok_root_7_5_10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.r.v).add T3_7.l.v).add T4_5.r.v).add T5_10.r.v) T1_8.r T2_0.r T3_7.l T4_5.r T5_10.r suffix920 = some suffix980 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.r.v).add T3_7.l.v).add T4_5.r.v).add T5_10.r.v) T1_8.r T2_0.r T3_7.l T4_5.r T5_10.r ([0, 2189786627187261446, 1, 1622505130385833990, 2478487637088600070, 1, 1, 2279621125248352262, 2784331785924919302, 2208034482452447238, 2892871484556746758, 0, 587, 587, 587, 587, 587, 587, 1441811088964464646, 587, 879, 879, 879, 587, 587, 587, 587, 1432698370961649670, 13, 587, 0, 967, 247, 247, 247, 587, 587, 247, 247, 247, 247, 247, 247, 879, 967, 247, 247, 587, 967, 587, 247, 1, 247, 247, 967, 967, 247, 247, 1032560164704567326, 1974075837039149062] ++ tail) = some tail from by
      intro tail
      rfl) suffix980
  | decide +kernel

theorem ok_root_7_5_10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.r.v).add T3_7.r.v).add T4_5.l.v).add T5_10.l.v) T1_8.r T2_0.r T3_7.r T4_5.l T5_10.l suffix980 = some suffix980 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.r.v).add T3_7.r.v).add T4_5.l.v).add T5_10.l.v) T1_8.r T2_0.r T3_7.r T4_5.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix980
  | decide +kernel

theorem ok_root_7_5_10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.r.v).add T3_7.r.v).add T4_5.l.v).add T5_10.r.v) T1_8.r T2_0.r T3_7.r T4_5.l T5_10.r suffix980 = some suffix980 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.r.v).add T3_7.r.v).add T4_5.l.v).add T5_10.r.v) T1_8.r T2_0.r T3_7.r T4_5.l T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix980
  | decide +kernel

theorem ok_root_7_5_10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.r.v).add T3_7.r.v).add T4_5.r.v).add T5_10.l.v) T1_8.r T2_0.r T3_7.r T4_5.r T5_10.l suffix980 = some suffix982 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.r.v).add T3_7.r.v).add T4_5.r.v).add T5_10.l.v) T1_8.r T2_0.r T3_7.r T4_5.r T5_10.l ([0, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix982
  | decide +kernel

theorem ok_root_7_5_10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.r.v).add T3_7.r.v).add T4_5.r.v).add T5_10.r.v) T1_8.r T2_0.r T3_7.r T4_5.r T5_10.r suffix982 = some suffix1019 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.r.v).add T3_7.r.v).add T4_5.r.v).add T5_10.r.v) T1_8.r T2_0.r T3_7.r T4_5.r T5_10.r ([0, 817328563683525590, 1884945558378086958, 2695725432070832590, 0, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 0, 587, 247, 587, 587, 587, 247, 587, 587, 587, 587, 587, 587, 587, 587, 587, 247, 587, 587, 512565223926950722, 1481137944685431658, 1096789234664456934] ++ tail) = some tail from by
      intro tail
      rfl) suffix1019
  | decide +kernel

theorem ok_root_7_5_10 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_0.v).add T3_7.v).add T4_5.v).add T5_10.v) T1_8 T2_0 T3_7 T4_5 T5_10 suffix359 = some suffix1019 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_8 T2_0 T3_7 T4_5 T5_10 suffix360 = some suffix1019
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix381)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix380)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix377)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix361)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix361)
            · exact ok_root_7_5_10_b0
            · exact ok_root_7_5_10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix369)
            · exact ok_root_7_5_10_b2
            · exact ok_root_7_5_10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix377)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix377)
            · exact ok_root_7_5_10_b4
            · exact ok_root_7_5_10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix378)
            · exact ok_root_7_5_10_b6
            · exact ok_root_7_5_10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix381)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix380)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix380)
            · exact ok_root_7_5_10_b8
            · exact ok_root_7_5_10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix380)
            · exact ok_root_7_5_10_b10
            · exact ok_root_7_5_10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix381)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix381)
            · exact ok_root_7_5_10_b12
            · exact ok_root_7_5_10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix381)
            · exact ok_root_7_5_10_b14
            · exact ok_root_7_5_10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix916)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix734)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix385)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix384)
            · exact ok_root_7_5_10_b16
            · exact ok_root_7_5_10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix493)
            · exact ok_root_7_5_10_b18
            · exact ok_root_7_5_10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix736)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix735)
            · exact ok_root_7_5_10_b20
            · exact ok_root_7_5_10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix789)
            · exact ok_root_7_5_10_b22
            · exact ok_root_7_5_10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix980)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix917)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix916)
            · exact ok_root_7_5_10_b24
            · exact ok_root_7_5_10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix920)
            · exact ok_root_7_5_10_b26
            · exact ok_root_7_5_10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix980)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix980)
            · exact ok_root_7_5_10_b28
            · exact ok_root_7_5_10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix982)
            · exact ok_root_7_5_10_b30
            · exact ok_root_7_5_10_b31

theorem ok_root_7_5_11 : run_root_7_5 T5_11 suffix1019 = some suffix1085 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_5 T5_11 ([0, 3501481914651381814, 3951657184483831814, 0, 5, 3608793549376946182, 4113548697491869702, 4320031990696800462, 4608979462598447662, 4608899877039018806, 1, 3743699125046550534, 4230633551445987334, 0, 967, 587, 247, 247, 967, 967, 967, 967, 587, 967, 967, 247, 247, 967, 247, 967, 0, 5, 0, 587, 587, 967, 587, 967, 587, 967, 587, 967, 587, 5, 0, 3181347803739029510, 1, 3451607744364535814, 0, 247, 247, 967, 247, 247, 967, 247, 247, 247, 247, 247, 3987720268545978374, 1, 0, 3655475311136477670, 2697584433715747762, 2380693360724033542] ++ tail) = some tail from by
      intro tail
      rfl) suffix1085
  | decide +kernel

theorem ok_root_7_5 : run_root_7 T4_5 suffix355 = some suffix1085 := by
  have h12 : allH [] run_root_7_5 suffix1085 = some suffix1085 := rfl
  have h11 := prepend (f := run_root_7_5) ok_root_7_5_11 h12
  have h10 := prepend (f := run_root_7_5) ok_root_7_5_10 h11
  have h9 := prepend (f := run_root_7_5) ok_root_7_5_9 h10
  have h8 := prepend (f := run_root_7_5) ok_root_7_5_8 h9
  have h7 := prepend (f := run_root_7_5) ok_root_7_5_7 h8
  have h6 := prepend (f := run_root_7_5) ok_root_7_5_6 h7
  have h5 := prepend (f := run_root_7_5) ok_root_7_5_5 h6
  have h4 := prepend (f := run_root_7_5) ok_root_7_5_4 h5
  have h3 := prepend (f := run_root_7_5) ok_root_7_5_3 h4
  have h2 := prepend (f := run_root_7_5) ok_root_7_5_2 h3
  have h1 := prepend (f := run_root_7_5) ok_root_7_5_1 h2
  have h0 := prepend (f := run_root_7_5) ok_root_7_5_0 h1
  exact h0

noncomputable def run_root_7_6 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_0.v).add T3_7.v).add T4_6.v).add v.v) T1_8 T2_0 T3_7 T4_6 v

theorem ok_root_7_6_0 : run_root_7_6 T5_0 suffix1085 = some suffix1086 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_6 T5_0 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1086
  | decide +kernel

theorem ok_root_7_6_1 : run_root_7_6 T5_1 suffix1086 = some suffix1086 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_6 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1086
  | decide +kernel

theorem ok_root_7_6_2 : run_root_7_6 T5_2 suffix1086 = some suffix1086 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_6 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1086
  | decide +kernel

theorem ok_root_7_6_3 : run_root_7_6 T5_3 suffix1086 = some suffix1086 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_6 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1086
  | decide +kernel

theorem ok_root_7_6_4 : run_root_7_6 T5_4 suffix1086 = some suffix1086 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_6 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1086
  | decide +kernel

theorem ok_root_7_6_5 : run_root_7_6 T5_5 suffix1086 = some suffix1086 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_6 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1086
  | decide +kernel

theorem ok_root_7_6_6 : run_root_7_6 T5_6 suffix1086 = some suffix1086 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_6 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1086
  | decide +kernel

theorem ok_root_7_6_7 : run_root_7_6 T5_7 suffix1086 = some suffix1087 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_6 T5_7 ([2432735245295004950] ++ tail) = some tail from by
      intro tail
      rfl) suffix1087
  | decide +kernel

theorem ok_root_7_6_8 : run_root_7_6 T5_8 suffix1087 = some suffix1088 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_6 T5_8 ([986305908283927718] ++ tail) = some tail from by
      intro tail
      rfl) suffix1088
  | decide +kernel

theorem ok_root_7_6_9 : run_root_7_6 T5_9 suffix1088 = some suffix1094 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_6 T5_9 ([0, 248234541135447650, 6117132116568274, 1179951408215156554, 5409346743765642, 5764935693101786] ++ tail) = some tail from by
      intro tail
      rfl) suffix1094
  | decide +kernel

theorem ok_root_7_6_10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_7.l.v).add T4_6.l.v).add T5_10.l.v) T1_8.l T2_0.l T3_7.l T4_6.l T5_10.l suffix1095 = some suffix1106 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_7.l.v).add T4_6.l.v).add T5_10.l.v) T1_8.l T2_0.l T3_7.l T4_6.l T5_10.l ([0, 1918761538381062686, 2396371556782416326, 2054053850018472726, 1360526634416833238, 2036321364571832998, 1531917982968284210, 1576752090010009710, 21, 797981558771663254, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1106
  | decide +kernel

theorem ok_root_7_6_10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_7.l.v).add T4_6.l.v).add T5_10.r.v) T1_8.l T2_0.l T3_7.l T4_6.l T5_10.r suffix1106 = some suffix1123 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_7.l.v).add T4_6.l.v).add T5_10.r.v) T1_8.l T2_0.l T3_7.l T4_6.l T5_10.r ([0, 2928077457075986830, 3473355638708486534, 9, 9, 957563469740332634, 3671923040637399790, 754522597379233986, 1349555724573239182, 2243530773277753358, 2874377326288355334, 1811158631792755094, 9, 1676332745013084326, 2730565856891338902, 996315314681643678, 670022809502405974] ++ tail) = some tail from by
      intro tail
      rfl) suffix1123
  | decide +kernel

theorem ok_root_7_6_10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_7.l.v).add T4_6.r.v).add T5_10.l.v) T1_8.l T2_0.l T3_7.l T4_6.r T5_10.l suffix1123 = some suffix1124 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_7.l.v).add T4_6.r.v).add T5_10.l.v) T1_8.l T2_0.l T3_7.l T4_6.r T5_10.l ([5611228740904922] ++ tail) = some tail from by
      intro tail
      rfl) suffix1124
  | decide +kernel

theorem ok_root_7_6_10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_7.l.v).add T4_6.r.v).add T5_10.r.v) T1_8.l T2_0.l T3_7.l T4_6.r T5_10.r suffix1124 = some suffix1131 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_7.l.v).add T4_6.r.v).add T5_10.r.v) T1_8.l T2_0.l T3_7.l T4_6.r T5_10.r ([0, 9, 1865570503018128858, 9, 9, 21, 1514689816877163706] ++ tail) = some tail from by
      intro tail
      rfl) suffix1131
  | decide +kernel

theorem ok_root_7_6_10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_7.r.v).add T4_6.l.v).add T5_10.l.v) T1_8.l T2_0.l T3_7.r T4_6.l T5_10.l suffix1131 = some suffix1132 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_7.r.v).add T4_6.l.v).add T5_10.l.v) T1_8.l T2_0.l T3_7.r T4_6.l T5_10.l ([6363792498538602] ++ tail) = some tail from by
      intro tail
      rfl) suffix1132
  | decide +kernel

theorem ok_root_7_6_10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_7.r.v).add T4_6.l.v).add T5_10.r.v) T1_8.l T2_0.l T3_7.r T4_6.l T5_10.r suffix1132 = some suffix1139 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_7.r.v).add T4_6.l.v).add T5_10.r.v) T1_8.l T2_0.l T3_7.r T4_6.l T5_10.r ([0, 2515079117687232106, 1704448592682424394, 5, 727194999327073474, 6724062203971354, 782055381831522090] ++ tail) = some tail from by
      intro tail
      rfl) suffix1139
  | decide +kernel

theorem ok_root_7_6_10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_7.r.v).add T4_6.r.v).add T5_10.l.v) T1_8.l T2_0.l T3_7.r T4_6.r T5_10.l suffix1139 = some suffix1140 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_7.r.v).add T4_6.r.v).add T5_10.l.v) T1_8.l T2_0.l T3_7.r T4_6.r T5_10.l ([6556365511805354] ++ tail) = some tail from by
      intro tail
      rfl) suffix1140
  | decide +kernel

theorem ok_root_7_6_10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_7.r.v).add T4_6.r.v).add T5_10.r.v) T1_8.l T2_0.l T3_7.r T4_6.r T5_10.r suffix1140 = some suffix1141 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_7.r.v).add T4_6.r.v).add T5_10.r.v) T1_8.l T2_0.l T3_7.r T4_6.r T5_10.r ([7110047503743642] ++ tail) = some tail from by
      intro tail
      rfl) suffix1141
  | decide +kernel

theorem ok_root_7_6_10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_7.l.v).add T4_6.l.v).add T5_10.l.v) T1_8.l T2_0.r T3_7.l T4_6.l T5_10.l suffix1141 = some suffix1142 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_7.l.v).add T4_6.l.v).add T5_10.l.v) T1_8.l T2_0.r T3_7.l T4_6.l T5_10.l ([6090924621046858] ++ tail) = some tail from by
      intro tail
      rfl) suffix1142
  | decide +kernel

theorem ok_root_7_6_10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_7.l.v).add T4_6.l.v).add T5_10.r.v) T1_8.l T2_0.r T3_7.l T4_6.l T5_10.r suffix1142 = some suffix1143 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_7.l.v).add T4_6.l.v).add T5_10.r.v) T1_8.l T2_0.r T3_7.l T4_6.l T5_10.r ([8219080802447606] ++ tail) = some tail from by
      intro tail
      rfl) suffix1143
  | decide +kernel

theorem ok_root_7_6_10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_7.l.v).add T4_6.r.v).add T5_10.l.v) T1_8.l T2_0.r T3_7.l T4_6.r T5_10.l suffix1143 = some suffix1143 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_7.l.v).add T4_6.r.v).add T5_10.l.v) T1_8.l T2_0.r T3_7.l T4_6.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1143
  | decide +kernel

theorem ok_root_7_6_10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_7.l.v).add T4_6.r.v).add T5_10.r.v) T1_8.l T2_0.r T3_7.l T4_6.r T5_10.r suffix1143 = some suffix1144 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_7.l.v).add T4_6.r.v).add T5_10.r.v) T1_8.l T2_0.r T3_7.l T4_6.r T5_10.r ([7408852511393142] ++ tail) = some tail from by
      intro tail
      rfl) suffix1144
  | decide +kernel

theorem ok_root_7_6_10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_7.r.v).add T4_6.l.v).add T5_10.l.v) T1_8.l T2_0.r T3_7.r T4_6.l T5_10.l suffix1144 = some suffix1144 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_7.r.v).add T4_6.l.v).add T5_10.l.v) T1_8.l T2_0.r T3_7.r T4_6.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1144
  | decide +kernel

theorem ok_root_7_6_10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_7.r.v).add T4_6.l.v).add T5_10.r.v) T1_8.l T2_0.r T3_7.r T4_6.l T5_10.r suffix1144 = some suffix1145 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_7.r.v).add T4_6.l.v).add T5_10.r.v) T1_8.l T2_0.r T3_7.r T4_6.l T5_10.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1145
  | decide +kernel

theorem ok_root_7_6_10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_7.r.v).add T4_6.r.v).add T5_10.l.v) T1_8.l T2_0.r T3_7.r T4_6.r T5_10.l suffix1145 = some suffix1145 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_7.r.v).add T4_6.r.v).add T5_10.l.v) T1_8.l T2_0.r T3_7.r T4_6.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1145
  | decide +kernel

theorem ok_root_7_6_10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_7.r.v).add T4_6.r.v).add T5_10.r.v) T1_8.l T2_0.r T3_7.r T4_6.r T5_10.r suffix1145 = some suffix1146 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_7.r.v).add T4_6.r.v).add T5_10.r.v) T1_8.l T2_0.r T3_7.r T4_6.r T5_10.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1146
  | decide +kernel

theorem ok_root_7_6_10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.l.v).add T3_7.l.v).add T4_6.l.v).add T5_10.l.v) T1_8.r T2_0.l T3_7.l T4_6.l T5_10.l suffix1146 = some suffix1267 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.l.v).add T3_7.l.v).add T4_6.l.v).add T5_10.l.v) T1_8.r T2_0.l T3_7.l T4_6.l T5_10.l ([0, 2152728636214755998, 2585249924809458198, 1882512521083331558, 2296975400689042278, 1621339494129214222, 455848724569635158, 1198000931588064402, 131381773976284274, 1215980497863033158, 1783627307310145710, 1369234440092058158, 419406510862271222, 959785689881797046, 21, 121931441447494422, 2350886727518094230, 2729188997642445502, 17, 2485994420154106898, 1963577460178338850, 0, 879, 587, 987, 587, 587, 587, 987, 587, 587, 587, 987, 587, 587, 587, 587, 587, 879, 879, 987, 879, 879, 587, 987, 879, 879, 587, 987, 879, 879, 587, 879, 587, 1657332479367234922, 0, 987, 987, 987, 987, 987, 987, 987, 987, 987, 987, 587, 987, 987, 987, 987, 987, 987, 987, 987, 987, 987, 987, 987, 987, 987, 987, 1576268098408645246, 1999606369101676910, 1684354197558649598, 572097889584698150, 0, 587, 587, 987, 587, 587, 587, 587, 587, 987, 587, 987, 587, 587, 587, 587, 587, 879, 587, 987, 587, 879, 587, 987, 587, 879, 587, 987, 987, 879, 587, 987, 587, 13519508605367426, 508915278905660366] ++ tail) = some tail from by
      intro tail
      rfl) suffix1267
  | decide +kernel

theorem ok_root_7_6_10_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.l.l.v).add T3_7.l.l.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_8.r.l T2_0.l.l T3_7.l.l T4_6.l.l T5_10.r.l suffix1268 = some suffix1269 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.l.l.v).add T3_7.l.l.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_8.r.l T2_0.l.l T3_7.l.l T4_6.l.l T5_10.r.l ([3089969403120968166] ++ tail) = some tail from by
      intro tail
      rfl) suffix1269
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay08_00
