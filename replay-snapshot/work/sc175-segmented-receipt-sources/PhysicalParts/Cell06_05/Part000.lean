import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell06_05
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay06_05
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_6.v).add T2_5.v).add v.v) T1_6 T2_5 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix2 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([13, 2750692226913560570] ++ tail) = some tail from by
      intro tail
      rfl) suffix2
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix2 = some suffix9 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([0, 0, 0, 4187586867773839218, 3971405220566612274, 3845067778377652090, 3629062267766577194] ++ tail) = some tail from by
      intro tail
      rfl) suffix9
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix9 = some suffix16 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([0, 5, 3164651581471725594, 3200768115923228954, 5, 3200662580020386114, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix16
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix16 = some suffix42 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([5, 0, 0, 3137126583317392790, 0, 3298254528054304646, 2731468365445042094, 0, 4076141305443524606, 3199306165034487294, 2776645098747104122, 0, 0, 13, 0, 0, 8017654471662410, 13, 2759547945474904070, 0, 8854498792895470, 0, 1418189687091704750, 0, 0, 2021418534859608070] ++ tail) = some tail from by
      intro tail
      rfl) suffix42
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix42 = some suffix74 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([4607188992457473598, 3634411799548406854, 0, 1, 0, 3580368251840831102, 3189248905960706046, 0, 0, 2613873397270286190, 3099708003216690638, 0, 0, 1579162586914917854, 2182381054091455550, 2542510694615075730, 0, 0, 7991635433602018, 1624436077759417050, 3647104181286626030, 3218862045993379386, 0, 8327153103239258, 0, 1183773807009978378, 1867823970862291618, 2598302416398602246, 0, 0, 2174751777205777450, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix74
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix74 = some suffix90 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([3297664067201426610, 3405895593134900594, 3323663337873075534, 3098483357188025414, 1, 3368698672747204246, 2954368006012734450, 2559962142324256574, 3182860109699540442, 3192188168781284530, 9, 2760599343608164358, 2363904275504051030, 2381193624867749894, 2929569118315200518, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix90
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix90 = some suffix109 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([3180289002995671134, 3369510555703762958, 0, 3224585319858931386, 1820324201015197694, 2233792890308709590, 0, 0, 1, 2026627603190124142, 2368900810385574714, 0, 0, 2489812014879957918, 2417482099438813190, 1922491275105415222, 2659625415989338118, 2605687927734861830, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix109
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix109 = some suffix288 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([2812131922818670598, 2929093623098548230, 0, 3404747704660689710, 2992495591203946502, 3001168835511246854, 0, 0, 0, 4418242337992204942, 3787755983167603930, 3636167410454632290, 0, 3190680345806684166, 3474644384989552646, 1, 1, 2858371889021911046, 3038330941289398278, 0, 2938207037212254214, 3190698999292784646, 2479024885406594066, 1, 2615204412998918150, 2273001919067328518, 3599936685726023686, 2849109903725568006, 2596847422203437062, 2714195703895572486, 0, 3925461323824136198, 4610724601708908686, 3227851011932561414, 3011740283644215302, 3246274506449428486, 3254732001049042950, 3565818410935558150, 0, 3236253423938572902, 2479428861348025890, 3065379769102112114, 2732645286018928646, 2318358826857795886, 2922306395040763910, 5, 4230862554241052678, 3046302190177096906, 4213559715864515422, 3029561451616845830, 2723361516799143942, 3309237163766214662, 2795704597346259470, 2822581059224293382, 2840332004523446278, 3424374997372280838, 4204489827533103110, 0, 3272447701771255814, 3047145417194258438, 3646676775281967110, 3399023876238544902, 3262817324135432198, 3673383509109510254, 0, 3334427031344640006, 2974982295707981202, 3509367955283582982, 3537360752551662446, 0, 4367793069983011694, 0, 5, 3809892392388014086, 5, 3907604267879372026, 0, 3173219311485458154, 0, 5, 5, 1299256514644549318, 500118892167442430, 0, 0, 17, 2296843285764224346, 2332872439634694694, 1279030066339313922, 1666339874895958958, 17, 17, 17, 2224785443003659954, 1738397193702623658, 2134714270023521754, 2386915123834742706, 0, 2856437246154403846, 1, 2541695591570124806, 2963375430011793998, 3017674107433472006, 2873374055425986566, 3001361133839929350, 2847518698690351110, 2963375979368870622, 3190213585816080390, 0, 1714308075218804222, 394261773718749182, 5721152116436742, 887217181973777438, 0, 1756411364378515298, 130612461856889642, 716608015536486106, 17, 1666339003251865682, 2152728259915692234, 1031332301003447138, 1270023458599622778, 455742437898320770, 17, 17, 0, 17, 626007128351210510, 17, 17, 17, 1360094373839477634, 0, 2568417769422844430, 0, 5, 2828266925639783374, 0, 1496428507826222266, 5, 1720381022844663698, 2262171596066124478, 2992555686245216262, 2793277164890354746, 2298431429626819358, 3038235006581985286, 1713684220170975250, 2828267457560950306, 0, 17, 2035792708143936594, 2758554055909994502, 1226309432464373666, 5, 17, 2990669114013380998, 1531229915309496882, 2036956464102241714, 2900326326658156066, 3555340389159301126, 1693730533445466274, 2587663911423570558, 17, 3580369085175423966, 17, 2765374988524451306, 0, 3416377929389568014, 0, 987909059782900346, 5, 1233992373604408574, 1766881317573622018, 0, 0, 0, 0, 2326623217708179462, 5172065504980190] ++ tail) = some tail from by
      intro tail
      rfl) suffix288
  | decide +kernel

noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_6.v).add T2_5.v).add T3_8.v).add v.v) T1_6 T2_5 T3_8 v L5

theorem ok_root_8_0 : run_root_8 T4_0 suffix288 = some suffix288 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix288
  | decide +kernel

theorem ok_root_8_1 : run_root_8 T4_1 suffix288 = some suffix291 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_1 ([0, 1, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix291
  | decide +kernel

theorem ok_root_8_2 : run_root_8 T4_2 suffix291 = some suffix318 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_2 ([0, 0, 2876219256211382278, 2840102764713451526, 3173799381318508550, 3137806189854584838, 1, 1, 2813538134440509446, 2956932480728104966, 3326745589057380358, 3263581394971205638, 2930464555917819910, 1, 3146664052920406022, 3182411314690924550, 0, 2758967937985568774, 3002725027700281638, 2732601142454202374, 2947732102606004230, 3281534745150296070, 2894444821430460422, 3236859534853017630, 1, 3272404512069660678, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix318
  | decide +kernel

theorem ok_root_8_3 : run_root_8 T4_3 suffix318 = some suffix338 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_3 ([0, 0, 3800418853956890630, 3435390670037062190, 3156167553178210310, 4043481498924535814, 3899295177247823242, 3327172105439715334, 3462351038688792910, 3700944735557840902, 0, 2912503071537894786, 3299830042959287270, 5, 3336338089936498694, 3335841488301986550, 3327119990481948678, 0, 2594081287009546758, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix338
  | decide +kernel

theorem ok_root_8_4 : run_root_8 T4_4 suffix338 = some suffix398 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_4 ([3817974979178272978, 0, 4599805362678790, 0, 716643741762318894, 2278828930740933794, 1657332242310264322, 445864651641255010, 1405255023276315566, 0, 2152728261323835378, 1801447829867570954, 17, 2107691853039184250, 17, 1486196156616353306, 0, 2199817938657284102, 2820333803215589382, 2441908237758861318, 2839513159636508678, 2028294065215410182, 1, 2496818427238363142, 2217999810767380486, 0, 2900502395537666054, 3028752845469622278, 2478052298437017606, 1, 2657130973260850826, 3378524950128074758, 2513016000117908882, 3081854765528449030, 3652674382475248430, 3708550858395385862, 3432613727270675006, 3474636279472136198, 17, 4481090028807348286, 3170542039210624722, 4157604842977140742, 0, 1, 1, 3627837269284487174, 0, 2163420294451789830, 1, 2269821912641651694, 2830101795679313926, 1, 3216946720597836078, 1, 3242600002812569002, 3806944033357905926, 3528204469795201030, 0, 1, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix398
  | decide +kernel

noncomputable def run_root_8_5 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_5.v).add T3_8.v).add T4_5.v).add v.v) T1_6 T2_5 T3_8 T4_5 v

theorem ok_root_8_5_0 : run_root_8_5 T5_0 suffix398 = some suffix398 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_5 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix398
  | decide +kernel

theorem ok_root_8_5_1 : run_root_8_5 T5_1 suffix398 = some suffix398 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_5 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix398
  | decide +kernel

theorem ok_root_8_5_2 : run_root_8_5 T5_2 suffix398 = some suffix398 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_5 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix398
  | decide +kernel

theorem ok_root_8_5_3 : run_root_8_5 T5_3 suffix398 = some suffix398 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_5 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix398
  | decide +kernel

theorem ok_root_8_5_4 : run_root_8_5 T5_4 suffix398 = some suffix398 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_5 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix398
  | decide +kernel

theorem ok_root_8_5_5 : run_root_8_5 T5_5 suffix398 = some suffix398 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_5 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix398
  | decide +kernel

theorem ok_root_8_5_6 : run_root_8_5 T5_6 suffix398 = some suffix398 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_5 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix398
  | decide +kernel

theorem ok_root_8_5_7 : run_root_8_5 T5_7 suffix398 = some suffix399 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_5 T5_7 ([6696930299825326] ++ tail) = some tail from by
      intro tail
      rfl) suffix399
  | decide +kernel

theorem ok_root_8_5_8 : run_root_8_5 T5_8 suffix399 = some suffix400 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_5 T5_8 ([5931957978860378] ++ tail) = some tail from by
      intro tail
      rfl) suffix400
  | decide +kernel

theorem ok_root_8_5_9 : run_root_8_5 T5_9 suffix400 = some suffix458 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_5 T5_9 ([0, 5932095284811450, 337777603097876578, 5764639341353002, 5074793882803010, 50199300373567362, 6266260097931786, 6231445789054738, 21, 896224132422470562, 0, 17, 1179950526988663202, 4528255670779374, 4967948418390946, 301748982147094834, 5737649456798314, 17, 1022323638469172310, 1405130087898630866, 283733402861173990, 17, 2044642114568202746, 941259763523218806, 842180829084032070, 1441159713229196282, 1639318586292136346, 94583347252923950, 4775520595385366, 17, 17, 2071663210382961386, 17, 1243000629830864006, 4977590409293046, 0, 6009786889583554, 6396943864855242, 5494992830594270, 5443022518705486, 6054376920964042, 752107720541331006, 4659853544144590, 0, 5303029300754474, 6212664241174922, 860194687815453418, 5117250762882070, 1040516230334826706, 5659330475977346, 6213346981136746, 1801447439041653498, 589978907397631238, 4845362118978758, 0, 6441413746244282, 5433986921815334, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix458
  | decide +kernel

theorem ok_root_8_5_10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_8.l.v).add T4_5.l.v).add T5_10.l.v) T1_6.l T2_5.l T3_8.l T4_5.l T5_10.l suffix459 = some suffix460 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_8.l.v).add T4_5.l.v).add T5_10.l.v) T1_6.l T2_5.l T3_8.l T4_5.l T5_10.l ([1069652175489069102] ++ tail) = some tail from by
      intro tail
      rfl) suffix460
  | decide +kernel

theorem ok_root_8_5_10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_8.l.v).add T4_5.l.v).add T5_10.r.v) T1_6.l T2_5.l T3_8.l T4_5.l T5_10.r suffix460 = some suffix461 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_8.l.v).add T4_5.l.v).add T5_10.r.v) T1_6.l T2_5.l T3_8.l T4_5.l T5_10.r ([2434743535400013830] ++ tail) = some tail from by
      intro tail
      rfl) suffix461
  | decide +kernel

theorem ok_root_8_5_10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_8.l.v).add T4_5.r.v).add T5_10.l.v) T1_6.l T2_5.l T3_8.l T4_5.r T5_10.l suffix461 = some suffix461 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_8.l.v).add T4_5.r.v).add T5_10.l.v) T1_6.l T2_5.l T3_8.l T4_5.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix461
  | decide +kernel

theorem ok_root_8_5_10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_8.l.v).add T4_5.r.v).add T5_10.r.v) T1_6.l T2_5.l T3_8.l T4_5.r T5_10.r suffix461 = some suffix461 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_8.l.v).add T4_5.r.v).add T5_10.r.v) T1_6.l T2_5.l T3_8.l T4_5.r T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix461
  | decide +kernel

theorem ok_root_8_5_10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_8.r.v).add T4_5.l.v).add T5_10.l.v) T1_6.l T2_5.l T3_8.r T4_5.l T5_10.l suffix461 = some suffix462 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_8.r.v).add T4_5.l.v).add T5_10.l.v) T1_6.l T2_5.l T3_8.r T4_5.l T5_10.l ([259373915094970374] ++ tail) = some tail from by
      intro tail
      rfl) suffix462
  | decide +kernel

theorem ok_root_8_5_10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_8.r.v).add T4_5.l.v).add T5_10.r.v) T1_6.l T2_5.l T3_8.r T4_5.l T5_10.r suffix462 = some suffix462 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_8.r.v).add T4_5.l.v).add T5_10.r.v) T1_6.l T2_5.l T3_8.r T4_5.l T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix462
  | decide +kernel

theorem ok_root_8_5_10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_8.r.v).add T4_5.r.v).add T5_10.l.v) T1_6.l T2_5.l T3_8.r T4_5.r T5_10.l suffix462 = some suffix462 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_8.r.v).add T4_5.r.v).add T5_10.l.v) T1_6.l T2_5.l T3_8.r T4_5.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix462
  | decide +kernel

theorem ok_root_8_5_10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_8.r.v).add T4_5.r.v).add T5_10.r.v) T1_6.l T2_5.l T3_8.r T4_5.r T5_10.r suffix462 = some suffix462 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_8.r.v).add T4_5.r.v).add T5_10.r.v) T1_6.l T2_5.l T3_8.r T4_5.r T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix462
  | decide +kernel

theorem ok_root_8_5_10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_8.l.v).add T4_5.l.v).add T5_10.l.v) T1_6.l T2_5.r T3_8.l T4_5.l T5_10.l suffix462 = some suffix479 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_8.l.v).add T4_5.l.v).add T5_10.l.v) T1_6.l T2_5.r T3_8.l T4_5.l T5_10.l ([0, 1096039312723538978, 1912404533737082886, 556081916688725738, 5, 664063330482123670, 1633348628728565766, 142014788464014994, 962461413970801422, 1148511865668630290, 1929310007048794662, 609003044373264698, 5, 671649429215770258, 1569374035207254422, 150018684201466090, 970720344769819922] ++ tail) = some tail from by
      intro tail
      rfl) suffix479
  | decide +kernel

theorem ok_root_8_5_10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_8.l.v).add T4_5.l.v).add T5_10.r.v) T1_6.l T2_5.r T3_8.l T4_5.l T5_10.r suffix479 = some suffix484 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_8.l.v).add T4_5.l.v).add T5_10.r.v) T1_6.l T2_5.r T3_8.l T4_5.l T5_10.r ([0, 2515921501517647878, 5, 2299889628707581958, 1678664979126940086] ++ tail) = some tail from by
      intro tail
      rfl) suffix484
  | decide +kernel

theorem ok_root_8_5_10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_8.l.v).add T4_5.r.v).add T5_10.l.v) T1_6.l T2_5.r T3_8.l T4_5.r T5_10.l suffix484 = some suffix485 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_8.l.v).add T4_5.r.v).add T5_10.l.v) T1_6.l T2_5.r T3_8.l T4_5.r T5_10.l ([339777253476923210] ++ tail) = some tail from by
      intro tail
      rfl) suffix485
  | decide +kernel

theorem ok_root_8_5_10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_8.l.v).add T4_5.r.v).add T5_10.r.v) T1_6.l T2_5.r T3_8.l T4_5.r T5_10.r suffix485 = some suffix486 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_8.l.v).add T4_5.r.v).add T5_10.r.v) T1_6.l T2_5.r T3_8.l T4_5.r T5_10.r ([1867596183740871302] ++ tail) = some tail from by
      intro tail
      rfl) suffix486
  | decide +kernel

theorem ok_root_8_5_10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_8.r.v).add T4_5.l.v).add T5_10.l.v) T1_6.l T2_5.r T3_8.r T4_5.l T5_10.l suffix486 = some suffix493 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_8.r.v).add T4_5.l.v).add T5_10.l.v) T1_6.l T2_5.r T3_8.r T4_5.l T5_10.l ([0, 268080943741268750, 1390268718436265990, 212774994420168186, 1200395679776633094, 6299577866811514, 592638041672119490] ++ tail) = some tail from by
      intro tail
      rfl) suffix493
  | decide +kernel

theorem ok_root_8_5_10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_8.r.v).add T4_5.l.v).add T5_10.r.v) T1_6.l T2_5.r T3_8.r T4_5.l T5_10.r suffix493 = some suffix496 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_8.r.v).add T4_5.l.v).add T5_10.r.v) T1_6.l T2_5.r T3_8.r T4_5.l T5_10.r ([0, 1, 1372539102162841942] ++ tail) = some tail from by
      intro tail
      rfl) suffix496
  | decide +kernel

theorem ok_root_8_5_10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_8.r.v).add T4_5.r.v).add T5_10.l.v) T1_6.l T2_5.r T3_8.r T4_5.r T5_10.l suffix496 = some suffix497 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_8.r.v).add T4_5.r.v).add T5_10.l.v) T1_6.l T2_5.r T3_8.r T4_5.r T5_10.l ([6968810505869138] ++ tail) = some tail from by
      intro tail
      rfl) suffix497
  | decide +kernel

theorem ok_root_8_5_10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_8.r.v).add T4_5.r.v).add T5_10.r.v) T1_6.l T2_5.r T3_8.r T4_5.r T5_10.r suffix497 = some suffix498 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_8.r.v).add T4_5.r.v).add T5_10.r.v) T1_6.l T2_5.r T3_8.r T4_5.r T5_10.r ([863632567801213334] ++ tail) = some tail from by
      intro tail
      rfl) suffix498
  | decide +kernel

theorem ok_root_8_5_10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.l.v).add T3_8.l.v).add T4_5.l.v).add T5_10.l.v) T1_6.r T2_5.l T3_8.l T4_5.l T5_10.l suffix498 = some suffix499 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.l.v).add T3_8.l.v).add T4_5.l.v).add T5_10.l.v) T1_6.r T2_5.l T3_8.l T4_5.l T5_10.l ([1470226967939772646] ++ tail) = some tail from by
      intro tail
      rfl) suffix499
  | decide +kernel

theorem ok_root_8_5_10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.l.v).add T3_8.l.v).add T4_5.l.v).add T5_10.r.v) T1_6.r T2_5.l T3_8.l T4_5.l T5_10.r suffix499 = some suffix500 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.l.v).add T3_8.l.v).add T4_5.l.v).add T5_10.r.v) T1_6.r T2_5.l T3_8.l T4_5.l T5_10.r ([2632963920380555270] ++ tail) = some tail from by
      intro tail
      rfl) suffix500
  | decide +kernel

theorem ok_root_8_5_10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.l.v).add T3_8.l.v).add T4_5.r.v).add T5_10.l.v) T1_6.r T2_5.l T3_8.l T4_5.r T5_10.l suffix500 = some suffix501 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.l.v).add T3_8.l.v).add T4_5.r.v).add T5_10.l.v) T1_6.r T2_5.l T3_8.l T4_5.r T5_10.l ([448533893352519370] ++ tail) = some tail from by
      intro tail
      rfl) suffix501
  | decide +kernel

theorem ok_root_8_5_10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.l.v).add T3_8.l.v).add T4_5.r.v).add T5_10.r.v) T1_6.r T2_5.l T3_8.l T4_5.r T5_10.r suffix501 = some suffix502 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.l.v).add T3_8.l.v).add T4_5.r.v).add T5_10.r.v) T1_6.r T2_5.l T3_8.l T4_5.r T5_10.r ([2003000879451165542] ++ tail) = some tail from by
      intro tail
      rfl) suffix502
  | decide +kernel

theorem ok_root_8_5_10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.l.v).add T3_8.r.v).add T4_5.l.v).add T5_10.l.v) T1_6.r T2_5.l T3_8.r T4_5.l T5_10.l suffix502 = some suffix503 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.l.v).add T3_8.r.v).add T4_5.l.v).add T5_10.l.v) T1_6.r T2_5.l T3_8.r T4_5.l T5_10.l ([664540152533258246] ++ tail) = some tail from by
      intro tail
      rfl) suffix503
  | decide +kernel

theorem ok_root_8_5_10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.l.v).add T3_8.r.v).add T4_5.l.v).add T5_10.r.v) T1_6.r T2_5.l T3_8.r T4_5.l T5_10.r suffix503 = some suffix504 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.l.v).add T3_8.r.v).add T4_5.l.v).add T5_10.r.v) T1_6.r T2_5.l T3_8.r T4_5.l T5_10.r ([2281700776569970694] ++ tail) = some tail from by
      intro tail
      rfl) suffix504
  | decide +kernel

theorem ok_root_8_5_10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.l.v).add T3_8.r.v).add T4_5.r.v).add T5_10.l.v) T1_6.r T2_5.l T3_8.r T4_5.r T5_10.l suffix504 = some suffix505 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.l.v).add T3_8.r.v).add T4_5.r.v).add T5_10.l.v) T1_6.r T2_5.l T3_8.r T4_5.r T5_10.l ([7268963171309146] ++ tail) = some tail from by
      intro tail
      rfl) suffix505
  | decide +kernel

theorem ok_root_8_5_10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.l.v).add T3_8.r.v).add T4_5.r.v).add T5_10.r.v) T1_6.r T2_5.l T3_8.r T4_5.r T5_10.r suffix505 = some suffix506 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.l.v).add T3_8.r.v).add T4_5.r.v).add T5_10.r.v) T1_6.r T2_5.l T3_8.r T4_5.r T5_10.r ([926975314679033934] ++ tail) = some tail from by
      intro tail
      rfl) suffix506
  | decide +kernel

theorem ok_root_8_5_10_b24_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_8.l.l.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_6.r.l T2_5.r.l T3_8.l.l T4_5.l.l T5_10.l.l suffix507 = some suffix508 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_8.l.l.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_6.r.l T2_5.r.l T3_8.l.l T4_5.l.l T5_10.l.l ([1532005542636024598] ++ tail) = some tail from by
      intro tail
      rfl) suffix508
  | decide +kernel

theorem ok_root_8_5_10_b24_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_8.l.l.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_6.r.l T2_5.r.l T3_8.l.l T4_5.l.l T5_10.l.r suffix508 = some suffix509 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_8.l.l.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_6.r.l T2_5.r.l T3_8.l.l T4_5.l.l T5_10.l.r ([2479647684424060934] ++ tail) = some tail from by
      intro tail
      rfl) suffix509
  | decide +kernel

theorem ok_root_8_5_10_b24_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_8.l.l.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_6.r.l T2_5.r.l T3_8.l.l T4_5.l.r T5_10.l.l suffix509 = some suffix510 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_8.l.l.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_6.r.l T2_5.r.l T3_8.l.l T4_5.l.r T5_10.l.l ([1482804123228173874] ++ tail) = some tail from by
      intro tail
      rfl) suffix510
  | decide +kernel

theorem ok_root_8_5_10_b24_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_8.l.l.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_6.r.l T2_5.r.l T3_8.l.l T4_5.l.r T5_10.l.r suffix510 = some suffix518 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_8.l.l.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_6.r.l T2_5.r.l T3_8.l.l T4_5.l.r T5_10.l.r ([0, 1155, 1155, 1155, 5, 1155, 1155, 1155] ++ tail) = some tail from by
      intro tail
      rfl) suffix518
  | decide +kernel

theorem ok_root_8_5_10_b24_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_8.l.r.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_6.r.l T2_5.r.l T3_8.l.r T4_5.l.l T5_10.l.l suffix518 = some suffix519 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_8.l.r.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_6.r.l T2_5.r.l T3_8.l.r T4_5.l.l T5_10.l.l ([951635128956744158] ++ tail) = some tail from by
      intro tail
      rfl) suffix519
  | decide +kernel

theorem ok_root_8_5_10_b24_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_8.l.r.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_6.r.l T2_5.r.l T3_8.l.r T4_5.l.l T5_10.l.r suffix519 = some suffix520 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_8.l.r.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_6.r.l T2_5.r.l T3_8.l.r T4_5.l.l T5_10.l.r ([1960806594438176774] ++ tail) = some tail from by
      intro tail
      rfl) suffix520
  | decide +kernel

theorem ok_root_8_5_10_b24_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_8.l.r.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_6.r.l T2_5.r.l T3_8.l.r T4_5.l.r T5_10.l.l suffix520 = some suffix521 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_8.l.r.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_6.r.l T2_5.r.l T3_8.l.r T4_5.l.r T5_10.l.l ([618403730164806842] ++ tail) = some tail from by
      intro tail
      rfl) suffix521
  | decide +kernel

theorem ok_root_8_5_10_b24_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_8.l.r.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_6.r.l T2_5.r.l T3_8.l.r T4_5.l.r T5_10.l.r suffix521 = some suffix542 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_8.l.r.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_6.r.l T2_5.r.l T3_8.l.r T4_5.l.r T5_10.l.r ([0, 1155, 1155, 1155, 5, 5, 5, 287, 5, 5, 287, 287, 287, 1155, 1155, 1155, 1155, 287, 287, 287, 1155] ++ tail) = some tail from by
      intro tail
      rfl) suffix542
  | decide +kernel

theorem ok_root_8_5_10_b24_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_8.l.l.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_6.r.l T2_5.r.r T3_8.l.l T4_5.l.l T5_10.l.l suffix542 = some suffix543 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_8.l.l.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_6.r.l T2_5.r.r T3_8.l.l T4_5.l.l T5_10.l.l ([2386915020760413538] ++ tail) = some tail from by
      intro tail
      rfl) suffix543
  | decide +kernel

theorem ok_root_8_5_10_b24_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_8.l.l.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_6.r.l T2_5.r.r T3_8.l.l T4_5.l.l T5_10.l.r suffix543 = some suffix544 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_8.l.l.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_6.r.l T2_5.r.r T3_8.l.l T4_5.l.l T5_10.l.r ([2666964343706349606] ++ tail) = some tail from by
      intro tail
      rfl) suffix544
  | decide +kernel

theorem ok_root_8_5_10_b24_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_8.l.l.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_6.r.l T2_5.r.r T3_8.l.l T4_5.l.r T5_10.l.l suffix544 = some suffix545 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_8.l.l.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_6.r.l T2_5.r.r T3_8.l.l T4_5.l.r T5_10.l.l ([1743304224017479614] ++ tail) = some tail from by
      intro tail
      rfl) suffix545
  | decide +kernel

theorem ok_root_8_5_10_b24_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_8.l.l.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_6.r.l T2_5.r.r T3_8.l.l T4_5.l.r T5_10.l.r suffix545 = some suffix567 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_8.l.l.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_6.r.l T2_5.r.r T3_8.l.l T4_5.l.r T5_10.l.r ([0, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155] ++ tail) = some tail from by
      intro tail
      rfl) suffix567
  | decide +kernel

theorem ok_root_8_5_10_b24_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_8.l.r.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_6.r.l T2_5.r.r T3_8.l.r T4_5.l.l T5_10.l.l suffix567 = some suffix568 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_8.l.r.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_6.r.l T2_5.r.r T3_8.l.r T4_5.l.l T5_10.l.l ([1468181286122574682] ++ tail) = some tail from by
      intro tail
      rfl) suffix568
  | decide +kernel

theorem ok_root_8_5_10_b24_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_8.l.r.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_6.r.l T2_5.r.r T3_8.l.r T4_5.l.l T5_10.l.r suffix568 = some suffix601 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_8.l.r.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_6.r.l T2_5.r.r T3_8.l.r T4_5.l.l T5_10.l.r ([0, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 183, 183, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 287, 1155, 1155, 1155, 1155, 1155, 183, 183, 183, 183] ++ tail) = some tail from by
      intro tail
      rfl) suffix601
  | decide +kernel

theorem ok_root_8_5_10_b24_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_8.l.r.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_6.r.l T2_5.r.r T3_8.l.r T4_5.l.r T5_10.l.l suffix601 = some suffix602 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_8.l.r.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_6.r.l T2_5.r.r T3_8.l.r T4_5.l.r T5_10.l.l ([797685003214386818] ++ tail) = some tail from by
      intro tail
      rfl) suffix602
  | decide +kernel

theorem ok_root_8_5_10_b24_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_8.l.r.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_6.r.l T2_5.r.r T3_8.l.r T4_5.l.r T5_10.l.r suffix602 = some suffix634 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_8.l.r.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_6.r.l T2_5.r.r T3_8.l.r T4_5.l.r T5_10.l.r ([0, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 287, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155] ++ tail) = some tail from by
      intro tail
      rfl) suffix634
  | decide +kernel

theorem ok_root_8_5_10_b24_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_8.l.l.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_6.r.r T2_5.r.l T3_8.l.l T4_5.l.l T5_10.l.l suffix634 = some suffix635 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_8.l.l.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_6.r.r T2_5.r.l T3_8.l.l T4_5.l.l T5_10.l.l ([2702397268378231914] ++ tail) = some tail from by
      intro tail
      rfl) suffix635
  | decide +kernel

theorem ok_root_8_5_10_b24_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_8.l.l.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_6.r.r T2_5.r.l T3_8.l.l T4_5.l.l T5_10.l.r suffix635 = some suffix636 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_8.l.l.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_6.r.r T2_5.r.l T3_8.l.l T4_5.l.l T5_10.l.r ([3779065441297408038] ++ tail) = some tail from by
      intro tail
      rfl) suffix636
  | decide +kernel

theorem ok_root_8_5_10_b24_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_8.l.l.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_6.r.r T2_5.r.l T3_8.l.l T4_5.l.r T5_10.l.l suffix636 = some suffix637 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_8.l.l.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_6.r.r T2_5.r.l T3_8.l.l T4_5.l.r T5_10.l.l ([1887447426759915126] ++ tail) = some tail from by
      intro tail
      rfl) suffix637
  | decide +kernel

theorem ok_root_8_5_10_b24_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_8.l.l.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_6.r.r T2_5.r.l T3_8.l.l T4_5.l.r T5_10.l.r suffix637 = some suffix638 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_8.l.l.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_6.r.r T2_5.r.l T3_8.l.l T4_5.l.r T5_10.l.r ([2671895564949386306] ++ tail) = some tail from by
      intro tail
      rfl) suffix638
  | decide +kernel

theorem ok_root_8_5_10_b24_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_8.l.r.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_6.r.r T2_5.r.l T3_8.l.r T4_5.l.l T5_10.l.l suffix638 = some suffix660 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_8.l.r.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_6.r.r T2_5.r.l T3_8.l.r T4_5.l.l T5_10.l.l ([0, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287] ++ tail) = some tail from by
      intro tail
      rfl) suffix660
  | decide +kernel

theorem ok_root_8_5_10_b24_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_8.l.r.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_6.r.r T2_5.r.l T3_8.l.r T4_5.l.l T5_10.l.r suffix660 = some suffix661 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_8.l.r.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_6.r.r T2_5.r.l T3_8.l.r T4_5.l.l T5_10.l.r ([2672090329442697386] ++ tail) = some tail from by
      intro tail
      rfl) suffix661
  | decide +kernel

theorem ok_root_8_5_10_b24_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_8.l.r.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_6.r.r T2_5.r.l T3_8.l.r T4_5.l.r T5_10.l.l suffix661 = some suffix662 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_8.l.r.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_6.r.r T2_5.r.l T3_8.l.r T4_5.l.r T5_10.l.l ([960221093950006558] ++ tail) = some tail from by
      intro tail
      rfl) suffix662
  | decide +kernel

theorem ok_root_8_5_10_b24_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_8.l.r.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_6.r.r T2_5.r.l T3_8.l.r T4_5.l.r T5_10.l.r suffix662 = some suffix695 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_8.l.r.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_6.r.r T2_5.r.l T3_8.l.r T4_5.l.r T5_10.l.r ([0, 287, 287, 287, 5, 287, 287, 287, 287, 287, 287, 287, 1155, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287] ++ tail) = some tail from by
      intro tail
      rfl) suffix695
  | decide +kernel

theorem ok_root_8_5_10_b24_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_8.l.l.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_6.r.r T2_5.r.r T3_8.l.l T4_5.l.l T5_10.l.l suffix695 = some suffix696 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_8.l.l.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_6.r.r T2_5.r.r T3_8.l.l T4_5.l.l T5_10.l.l ([3026426764192380530] ++ tail) = some tail from by
      intro tail
      rfl) suffix696
  | decide +kernel

theorem ok_root_8_5_10_b24_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_8.l.l.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_6.r.r T2_5.r.r T3_8.l.l T4_5.l.l T5_10.l.r suffix696 = some suffix716 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_8.l.l.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_6.r.r T2_5.r.r T3_8.l.l T4_5.l.l T5_10.l.r ([0, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155] ++ tail) = some tail from by
      intro tail
      rfl) suffix716
  | decide +kernel

theorem ok_root_8_5_10_b24_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_8.l.l.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_6.r.r T2_5.r.r T3_8.l.l T4_5.l.r T5_10.l.l suffix716 = some suffix717 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_8.l.l.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_6.r.r T2_5.r.r T3_8.l.l T4_5.l.r T5_10.l.l ([2373404251032914102] ++ tail) = some tail from by
      intro tail
      rfl) suffix717
  | decide +kernel

theorem ok_root_8_5_10_b24_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_8.l.l.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_6.r.r T2_5.r.r T3_8.l.l T4_5.l.r T5_10.l.r suffix717 = some suffix750 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_8.l.l.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_6.r.r T2_5.r.r T3_8.l.l T4_5.l.r T5_10.l.r ([0, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155] ++ tail) = some tail from by
      intro tail
      rfl) suffix750
  | decide +kernel

theorem ok_root_8_5_10_b24_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_8.l.r.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_6.r.r T2_5.r.r T3_8.l.r T4_5.l.l T5_10.l.l suffix750 = some suffix782 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_8.l.r.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_6.r.r T2_5.r.r T3_8.l.r T4_5.l.l T5_10.l.l ([0, 1155, 287, 287, 287, 287, 287, 287, 287, 1155, 1155, 1155, 1155, 1155, 183, 1155, 287, 287, 287, 287, 287, 287, 287, 287, 287, 1155, 1155, 1155, 1155, 287, 287, 287] ++ tail) = some tail from by
      intro tail
      rfl) suffix782
  | decide +kernel

theorem ok_root_8_5_10_b24_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_8.l.r.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_6.r.r T2_5.r.r T3_8.l.r T4_5.l.l T5_10.l.r suffix782 = some suffix815 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_8.l.r.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_6.r.r T2_5.r.r T3_8.l.r T4_5.l.l T5_10.l.r ([0, 1155, 1155, 287, 1155, 287, 287, 287, 287, 1155, 1155, 1155, 1155, 183, 183, 183, 183, 287, 1155, 287, 287, 287, 287, 287, 287, 1155, 1155, 1155, 1155, 183, 183, 287, 183] ++ tail) = some tail from by
      intro tail
      rfl) suffix815
  | decide +kernel

theorem ok_root_8_5_10_b24_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_8.l.r.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_6.r.r T2_5.r.r T3_8.l.r T4_5.l.r T5_10.l.l suffix815 = some suffix848 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_8.l.r.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_6.r.r T2_5.r.r T3_8.l.r T4_5.l.r T5_10.l.l ([0, 1155, 287, 1155, 1155, 287, 287, 287, 287, 1155, 1155, 1155, 1155, 1155, 287, 1155, 1155, 287, 287, 1155, 287, 287, 287, 287, 287, 1155, 1155, 1155, 1155, 287, 287, 1155, 287] ++ tail) = some tail from by
      intro tail
      rfl) suffix848
  | decide +kernel

theorem ok_root_8_5_10_b24_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_8.l.r.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_6.r.r T2_5.r.r T3_8.l.r T4_5.l.r T5_10.l.r suffix848 = some suffix881 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_8.l.r.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_6.r.r T2_5.r.r T3_8.l.r T4_5.l.r T5_10.l.r ([0, 287, 1155, 1155, 1155, 287, 287, 287, 287, 1155, 1155, 1155, 1155, 287, 287, 283, 283, 287, 287, 287, 287, 287, 287, 287, 287, 1155, 1155, 1155, 1155, 287, 287, 283, 283] ++ tail) = some tail from by
      intro tail
      rfl) suffix881
  | decide +kernel

theorem ok_root_8_5_10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.r.v).add T3_8.l.v).add T4_5.l.v).add T5_10.l.v) T1_6.r T2_5.r T3_8.l T4_5.l T5_10.l suffix506 = some suffix881 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_5.r T3_8.l T4_5.l T5_10.l suffix507 = some suffix881
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix634)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix542)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix518)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix509)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix508)
            · exact ok_root_8_5_10_b24_b0
            · exact ok_root_8_5_10_b24_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix510)
            · exact ok_root_8_5_10_b24_b2
            · exact ok_root_8_5_10_b24_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix520)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix519)
            · exact ok_root_8_5_10_b24_b4
            · exact ok_root_8_5_10_b24_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix521)
            · exact ok_root_8_5_10_b24_b6
            · exact ok_root_8_5_10_b24_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix567)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix544)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix543)
            · exact ok_root_8_5_10_b24_b8
            · exact ok_root_8_5_10_b24_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix545)
            · exact ok_root_8_5_10_b24_b10
            · exact ok_root_8_5_10_b24_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix601)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix568)
            · exact ok_root_8_5_10_b24_b12
            · exact ok_root_8_5_10_b24_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix602)
            · exact ok_root_8_5_10_b24_b14
            · exact ok_root_8_5_10_b24_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix695)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix638)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix636)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix635)
            · exact ok_root_8_5_10_b24_b16
            · exact ok_root_8_5_10_b24_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix637)
            · exact ok_root_8_5_10_b24_b18
            · exact ok_root_8_5_10_b24_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix661)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix660)
            · exact ok_root_8_5_10_b24_b20
            · exact ok_root_8_5_10_b24_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix662)
            · exact ok_root_8_5_10_b24_b22
            · exact ok_root_8_5_10_b24_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix750)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix716)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix696)
            · exact ok_root_8_5_10_b24_b24
            · exact ok_root_8_5_10_b24_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix717)
            · exact ok_root_8_5_10_b24_b26
            · exact ok_root_8_5_10_b24_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix815)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix782)
            · exact ok_root_8_5_10_b24_b28
            · exact ok_root_8_5_10_b24_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix848)
            · exact ok_root_8_5_10_b24_b30
            · exact ok_root_8_5_10_b24_b31

theorem ok_root_8_5_10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.r.v).add T3_8.l.v).add T4_5.l.v).add T5_10.r.v) T1_6.r T2_5.r T3_8.l T4_5.l T5_10.r suffix881 = some suffix978 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.r.v).add T3_8.l.v).add T4_5.l.v).add T5_10.r.v) T1_6.r T2_5.r T3_8.l T4_5.l T5_10.r ([0, 2804513530105098246, 2354676547916148742, 1, 2102466310351499270, 2948065339376898054, 2381033285586252014, 3118300821972504582, 1, 0, 5, 5, 1155, 1155, 5, 5, 1155, 5, 1155, 1155, 1, 1155, 5, 1155, 5, 1155, 5, 1155, 1155, 1155, 5, 2606780958299852806, 3236842051411296262, 2832093979220529158, 3065731688415436806, 2588873297298182150, 4608227355309421022, 3928389918241321914, 3183224547238424582, 0, 1155, 1155, 1155, 1155, 1, 1155, 1155, 1155, 183, 1, 183, 1155, 1155, 1155, 287, 1155, 1155, 1155, 1155, 183, 1155, 1155, 3272879224132239366, 0, 1155, 2715562926863888390, 1155, 5, 287, 1155, 1155, 2211264986783117502, 1155, 1155, 1155, 1155, 1155, 1155, 283, 1155, 1155, 1155, 1155, 2697654192829427846, 287, 1155, 287, 1155, 1155, 1155, 1155, 1155, 287, 1155, 283, 1155, 3003098300505198598] ++ tail) = some tail from by
      intro tail
      rfl) suffix978
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay06_05
