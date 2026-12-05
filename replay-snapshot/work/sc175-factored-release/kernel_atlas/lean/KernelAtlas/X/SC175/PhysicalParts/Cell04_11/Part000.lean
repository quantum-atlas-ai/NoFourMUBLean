import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell04_11
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay04_11
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_4.v).add T2_11.v).add v.v) T1_4 T2_11 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix11 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([7117666399857170, 7266950705441466, 1115046344094247506, 881262976279645090, 2326612280935979402, 0, 16565476822409214, 1894029470235369206, 7663684806385230, 7725677744368594, 1669131015508991518] ++ tail) = some tail from by
      intro tail
      rfl) suffix11
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix11 = some suffix17 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([6977942489377346, 7171241929673594, 7259684264450922, 0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix17
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix17 = some suffix22 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([6899640638044850, 6969730192665386, 6661849434819226, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix22
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix22 = some suffix34 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([1425525018321755082, 5, 6759126470442334, 0, 5, 808725435528518394, 6662695873125486, 0, 5, 285991691515600246, 6187723188136922, 1122363875318013126] ++ tail) = some tail from by
      intro tail
      rfl) suffix34
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix34 = some suffix59 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([259233795994033622, 701017482269301402, 1687401668376795906, 1732473016576645610, 1192243092636310194, 2011933125445163458, 5, 8583375208650938, 1859711247096748466, 2805650439553423986, 5, 1759054895731710602, 13, 0, 0, 0, 1071855892855767910, 1499698277992838362, 1966990011689605466, 1615195360433543994, 13, 0, 0, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix59
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix59 = some suffix73 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([13, 1435429229859707426, 1939910818774653402, 2525505471985490418, 1625471710830532890, 2256300757169984726, 2831552205729831426, 0, 0, 2075358422831732554, 13, 13, 0, 2076159253575954902] ++ tail) = some tail from by
      intro tail
      rfl) suffix73
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix73 = some suffix79 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([2956053905867546630, 2983075070293008390, 2617919590962607282, 0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix79
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix79 = some suffix292 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([3180978938128121862, 0, 0, 2983040388548968454, 0, 1, 3734001741283401734, 1, 3896008268457279494, 3508664044630073350, 3634412758438347222, 3742622818992832518, 3724484836826071702, 1, 3432516343962845190, 0, 1, 3491435835396702214, 3271251639778205702, 1, 3572535744300040198, 3325426544757039110, 1, 1, 3090549979284873222, 3360106361804218374, 2415286743078158406, 3189655628135669766, 2559938192180363286, 0, 4309952156881576670, 4607215829079736502, 9, 4373002474447446846, 4607356386196070774, 1, 1, 4535132224090915142, 4454577123434135558, 4012714727570507122, 9, 4012714972140700722, 4138815646430650958, 0, 9, 9, 9, 3960020538597965830, 3379917443826016262, 9, 3198728033868874342, 1, 0, 1, 1, 13, 3815005446970802182, 0, 1, 2667928151893762054, 0, 3010692913448951814, 1209587598006575846, 0, 3886613955000541782, 3607390898278319346, 3850585952185639142, 0, 3742894368041140230, 1329805023873331778, 3922976728945147910, 0, 4104162097211383814, 3870449519089549318, 4202885382056583174, 3870221146807656454, 1, 3978079242971496454, 4184791784748343302, 4292386066719670278, 4355937152092356614, 3915309499390853126, 4508532228873420806, 1275444362402067278, 4014107834234445830, 3672431924488077318, 4130810401840078854, 3636174832370876422, 3661433835870479214, 0, 17, 5, 17, 1419203758939698486, 17, 4337334479316000774, 3599750846108512262, 3451132282589937670, 0, 1, 1, 0, 3341678555076616806, 1820051438889041974, 0, 4309952096810885726, 4183851367138952274, 4445059939753894566, 17, 4129808180137649202, 4454085151645007878, 4309952311127352006, 4607242457290154094, 4093779606037816354, 4282930764751946366, 3895621145605686826, 3940657064972461426, 3742498818379490946, 3904628567926408490, 3922642975382275078, 3697463118060471682, 0, 4364197233699012614, 4003707502345765390, 2856151211066761222, 1221485490640339862, 785264590306837490, 1049346598480458846, 333955100495692914, 3779494644449525766, 1050569152331427846, 335204059805548574, 864699850879328262, 478576406800888326, 784737842631783890, 9, 3404728915499001434, 906572209254025394, 2729189912227061990, 334519390477632114, 808793988816479306, 477953305829131326, 5786858012398734, 0, 17, 17, 0, 17, 378309970015209022, 17, 3904628794822640294, 779834178165273674, 1910432235350095394, 17, 4757835274545290, 2792240356641548090, 5092515803219474, 0, 1, 1, 4400174158716813318, 13, 3922643606135021870, 3661434904436310958, 1, 0, 1, 1, 3698592938703429638, 2686461166224920582, 2676355662999085062, 8134516119245486, 780332196802122374, 6213807210353174, 1, 1821437764491293270, 2122162991962752166, 0, 3877933106786234374, 2199835885569044998, 2207652219341170290, 5471125156877166, 0, 0, 3037898803462262790, 2939031030934605830, 0, 5, 5, 5, 1840154060678754494, 6766239531111470, 0, 199132700383114886, 577941049972880634, 124670239047547266, 21, 21, 7804705681216374, 0, 557494606757885426, 21, 0, 710713949531664678, 0, 2882311382562600530, 1864498326245906746, 0, 1235625309772970034, 7004731812928362, 7594241080736658, 0, 7504779247917482] ++ tail) = some tail from by
      intro tail
      rfl) suffix292
  | decide +kernel

noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_4.v).add T2_11.v).add T3_8.v).add v.v) T1_4 T2_11 T3_8 v L5

theorem ok_root_8_0 : run_root_8 T4_0 suffix292 = some suffix292 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix292
  | decide +kernel

theorem ok_root_8_1 : run_root_8 T4_1 suffix292 = some suffix292 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix292
  | decide +kernel

theorem ok_root_8_2 : run_root_8 T4_2 suffix292 = some suffix294 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_2 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix294
  | decide +kernel

theorem ok_root_8_3 : run_root_8 T4_3 suffix294 = some suffix294 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix294
  | decide +kernel

theorem ok_root_8_4 : run_root_8 T4_4 suffix294 = some suffix294 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix294
  | decide +kernel

theorem ok_root_8_5 : run_root_8 T4_5 suffix294 = some suffix296 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_5 ([2812993739487059974, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix296
  | decide +kernel

theorem ok_root_8_6 : run_root_8 T4_6 suffix296 = some suffix382 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_6 ([0, 4121091527245963270, 1, 3868600119415907182, 3671136781385580550, 3932459849095561222, 0, 1, 3734761873193746438, 3474282371722166278, 4005206085565685766, 3753900535445921798, 1, 1, 1, 3362272699486871558, 3396983904531562502, 0, 4445059982711645102, 4607496934772769326, 9, 1, 4607207247273689526, 4607725650153586766, 4607312611553780326, 4607892492578783510, 4093779460859205098, 9, 9, 4129808420911088794, 4409031323743564470, 4246901882591491354, 4319319593061102590, 0, 9, 9, 9, 4194251347758899206, 3654742093418676230, 4347514064790642774, 9, 9, 1182228454466745198, 9, 9, 9, 3968602021187580630, 3145897462226764614, 1, 0, 1, 1, 1, 1, 4237895108065329750, 4238281797422145542, 4418038840079704766, 4580590047179513934, 1, 1, 1, 1, 0, 1, 1, 1, 1, 880984769655910406, 1732835573823218054, 1417110410474459458, 2390180378605191894, 1, 1, 0, 1, 4364900500425896526, 1, 0, 1, 3564512192102744798, 1, 0, 3236197607280451590, 1651300206733706126, 1840645295762448390, 2390589061923930142] ++ tail) = some tail from by
      intro tail
      rfl) suffix382
  | decide +kernel

noncomputable def run_root_8_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_11.v).add T3_8.v).add T4_7.v).add v.v) T1_4 T2_11 T3_8 T4_7 v

theorem ok_root_8_7_0 : run_root_8_7 T5_0 suffix382 = some suffix382 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix382
  | decide +kernel

theorem ok_root_8_7_1 : run_root_8_7 T5_1 suffix382 = some suffix382 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix382
  | decide +kernel

theorem ok_root_8_7_2 : run_root_8_7 T5_2 suffix382 = some suffix382 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix382
  | decide +kernel

theorem ok_root_8_7_3 : run_root_8_7 T5_3 suffix382 = some suffix382 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix382
  | decide +kernel

theorem ok_root_8_7_4 : run_root_8_7 T5_4 suffix382 = some suffix382 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix382
  | decide +kernel

theorem ok_root_8_7_5 : run_root_8_7 T5_5 suffix382 = some suffix382 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix382
  | decide +kernel

theorem ok_root_8_7_6 : run_root_8_7 T5_6 suffix382 = some suffix382 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix382
  | decide +kernel

theorem ok_root_8_7_7 : run_root_8_7 T5_7 suffix382 = some suffix395 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_7 ([0, 3985693146802471654, 4138815474095457150, 3887379231984115718, 4067523071200854022, 3724484557342598554, 3589376362082223914, 3904628606987187826, 3715477211895121874, 4075765839265800526, 3868599860800111810, 4382010554094666118, 4075765392404292842] ++ tail) = some tail from by
      intro tail
      rfl) suffix395
  | decide +kernel

theorem ok_root_8_7_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_8.l.v).add T4_7.l.v).add T5_8.l.v) T1_4.l T2_11.l T3_8.l T4_7.l T5_8.l suffix396 = some suffix397 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_8.l.v).add T4_7.l.v).add T5_8.l.v) T1_4.l T2_11.l T3_8.l T4_7.l T5_8.l ([4220126188903071750] ++ tail) = some tail from by
      intro tail
      rfl) suffix397
  | decide +kernel

theorem ok_root_8_7_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_8.l.v).add T4_7.l.v).add T5_8.r.v) T1_4.l T2_11.l T3_8.l T4_7.l T5_8.r suffix397 = some suffix457 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_8.l.v).add T4_7.l.v).add T5_8.r.v) T1_4.l T2_11.l T3_8.l T4_7.l T5_8.r ([0, 4194286660284276742, 3969607618139889670, 4320005154664906758, 4005364062478893062, 4284455135111192582, 4068800845752918022, 4437151281196761094, 4122536508578742278, 1, 1, 4086174232728977414, 3834473652924735494, 4050531931524734982, 3897813756484935686, 4176281186486255622, 3951610966179528710, 4518101656963014662, 4104539509468037126, 4607690328024236134, 0, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 4608296485751103574, 4293830976274202630, 4607839586878480662, 4401460417011212294, 4158249170251448326, 3834605191066894342, 4310945333412102150, 3870352890777018374, 4293418431277236230, 3996822382301413382, 4491106627497582598, 4068546106846945286] ++ tail) = some tail from by
      intro tail
      rfl) suffix457
  | decide +kernel

theorem ok_root_8_7_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_8.l.v).add T4_7.r.v).add T5_8.l.v) T1_4.l T2_11.l T3_8.l T4_7.r T5_8.l suffix457 = some suffix458 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_8.l.v).add T4_7.r.v).add T5_8.l.v) T1_4.l T2_11.l T3_8.l T4_7.r T5_8.l ([3814556111590417390] ++ tail) = some tail from by
      intro tail
      rfl) suffix458
  | decide +kernel

theorem ok_root_8_7_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_8.l.v).add T4_7.r.v).add T5_8.r.v) T1_4.l T2_11.l T3_8.l T4_7.r T5_8.r suffix458 = some suffix651 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_8.l.v).add T4_7.r.v).add T5_8.r.v) T1_4.l T2_11.l T3_8.l T4_7.r T5_8.r ([0, 17, 4077008669322952710, 17, 17, 4607690396400066646, 4248180330590904326, 17, 4544569726905364486, 4256849627160797190, 3897207783152386054, 5, 4382950193648771078, 4050338691974766598, 17, 4265900686386966534, 4544139105287823782, 0, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 17, 1805950363715405706, 4607294787163243054, 0, 915, 915, 915, 915, 1043, 915, 1043, 915, 915, 915, 915, 915, 511, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 511, 915, 915, 915, 17, 0, 915, 1043, 915, 915, 915, 1043, 915, 1043, 915, 915, 915, 915, 915, 915, 915, 915, 4580475782415679494, 0, 915, 915, 915, 915, 915, 915, 511, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 511, 915, 915, 915, 17, 4139202620725776390, 4607620199383154862, 0, 511, 511, 511, 915, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 4427045754999530142, 0, 915, 915, 915, 511, 915, 1043, 915, 511, 915, 915, 511, 511, 1043, 915, 915, 915, 915, 915, 511, 511, 915, 915, 511, 511, 915, 915, 511, 511, 511, 511] ++ tail) = some tail from by
      intro tail
      rfl) suffix651
  | decide +kernel

theorem ok_root_8_7_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_8.r.v).add T4_7.l.v).add T5_8.l.v) T1_4.l T2_11.l T3_8.r T4_7.l T5_8.l suffix651 = some suffix652 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_8.r.v).add T4_7.l.v).add T5_8.l.v) T1_4.l T2_11.l T3_8.r T4_7.l T5_8.l ([4607426591639691358] ++ tail) = some tail from by
      intro tail
      rfl) suffix652
  | decide +kernel

theorem ok_root_8_7_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_8.r.v).add T4_7.l.v).add T5_8.r.v) T1_4.l T2_11.l T3_8.r T4_7.l T5_8.r suffix652 = some suffix668 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_8.r.v).add T4_7.l.v).add T5_8.r.v) T1_4.l T2_11.l T3_8.r T4_7.l T5_8.r ([0, 4572324923114332166, 4257767260668108806, 4122694795345272838, 4275421693421797382, 4050777805559586822, 9, 9, 4608015216848691662, 4608783805893967942, 4446654802979676166, 4150093848173281286, 4608279056480370758, 4266800822574571526, 4608459041555824886, 4492138575615524870] ++ tail) = some tail from by
      intro tail
      rfl) suffix668
  | decide +kernel

theorem ok_root_8_7_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_8.r.v).add T4_7.r.v).add T5_8.l.v) T1_4.l T2_11.l T3_8.r T4_7.r T5_8.l suffix668 = some suffix669 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_8.r.v).add T4_7.r.v).add T5_8.l.v) T1_4.l T2_11.l T3_8.r T4_7.r T5_8.l ([3985692725774091434] ++ tail) = some tail from by
      intro tail
      rfl) suffix669
  | decide +kernel

theorem ok_root_8_7_8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_8.r.v).add T4_7.r.v).add T5_8.r.v) T1_4.l T2_11.l T3_8.r T4_7.r T5_8.r suffix669 = some suffix826 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_8.r.v).add T4_7.r.v).add T5_8.r.v) T1_4.l T2_11.l T3_8.r T4_7.r T5_8.r ([0, 4607813292786983150, 4437392709940510726, 17, 4607742898009161918, 4607909663313510862, 4518066729706307590, 4185490352291643398, 17, 4464049939309977606, 4608208816350494798, 4347698730324525062, 4607620044806111678, 4608208747438317662, 4607452850767471342, 0, 1043, 511, 1043, 1043, 1043, 1043, 1043, 1043, 1043, 1043, 1043, 1043, 511, 511, 511, 915, 511, 1043, 1043, 1043, 17, 0, 1043, 1043, 1043, 1043, 1043, 1043, 1043, 1043, 1043, 915, 1043, 1043, 1043, 1043, 1043, 4607619693276439502, 4608379503374975606, 17, 4607522764454634554, 4607760645060919646, 0, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 4580167885017629406, 0, 511, 511, 1043, 1043, 511, 511, 1043, 1043, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 1043, 915, 511, 511, 1043, 1043, 511, 511, 511, 511, 511, 511, 511, 511, 4607909886802354710, 4608634658482200734, 4607303557410694022, 0, 1043, 1043, 1043, 1043, 511, 511, 1043, 511, 4608279193709461798, 511, 17, 1043, 511, 511, 1043, 1043, 4608015354203341622, 1043, 17, 1043, 511, 511, 511, 511, 511, 511, 4607743104439124774, 511] ++ tail) = some tail from by
      intro tail
      rfl) suffix826
  | decide +kernel

theorem ok_root_8_7_8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_8.l.v).add T4_7.l.v).add T5_8.l.v) T1_4.l T2_11.r T3_8.l T4_7.l T5_8.l suffix826 = some suffix827 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_8.l.v).add T4_7.l.v).add T5_8.l.v) T1_4.l T2_11.r T3_8.l T4_7.l T5_8.l ([3626781266657353734] ++ tail) = some tail from by
      intro tail
      rfl) suffix827
  | decide +kernel

theorem ok_root_8_7_8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_8.l.v).add T4_7.l.v).add T5_8.r.v) T1_4.l T2_11.r T3_8.l T4_7.l T5_8.r suffix827 = some suffix844 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_8.l.v).add T4_7.l.v).add T5_8.r.v) T1_4.l T2_11.r T3_8.l T4_7.l T5_8.r ([0, 1, 1, 1, 3789674987937079302, 1, 1, 3978158364833841158, 3627484086230982662, 1, 1, 4122282082983034886, 3807627753774899206, 1, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix844
  | decide +kernel

theorem ok_root_8_7_8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_8.l.v).add T4_7.r.v).add T5_8.l.v) T1_4.l T2_11.r T3_8.l T4_7.r T5_8.l suffix844 = some suffix845 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_8.l.v).add T4_7.r.v).add T5_8.l.v) T1_4.l T2_11.r T3_8.l T4_7.r T5_8.l ([4211154551151697926] ++ tail) = some tail from by
      intro tail
      rfl) suffix845
  | decide +kernel

theorem ok_root_8_7_8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_8.l.v).add T4_7.r.v).add T5_8.r.v) T1_4.l T2_11.r T3_8.l T4_7.r T5_8.r suffix845 = some suffix862 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_8.l.v).add T4_7.r.v).add T5_8.r.v) T1_4.l T2_11.r T3_8.l T4_7.r T5_8.r ([0, 4122159212240027654, 3870467445683511302, 4409787536737452038, 4032157699636547590, 4166830642781118470, 3663205517690572806, 4517276544434163718, 3770729782463655942, 4346947939334799366, 3906346752087580678, 4607418472545976454, 4121908892319051782, 3996190518402719750, 3672502704681275398, 4283845291157811206, 3807206648111771654] ++ tail) = some tail from by
      intro tail
      rfl) suffix862
  | decide +kernel

theorem ok_root_8_7_8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_8.r.v).add T4_7.l.v).add T5_8.l.v) T1_4.l T2_11.r T3_8.r T4_7.l T5_8.l suffix862 = some suffix863 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_8.r.v).add T4_7.l.v).add T5_8.l.v) T1_4.l T2_11.r T3_8.r T4_7.l T5_8.l ([3843024099847020550] ++ tail) = some tail from by
      intro tail
      rfl) suffix863
  | decide +kernel

theorem ok_root_8_7_8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_8.r.v).add T4_7.l.v).add T5_8.r.v) T1_4.l T2_11.r T3_8.r T4_7.l T5_8.r suffix863 = some suffix882 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_8.r.v).add T4_7.l.v).add T5_8.r.v) T1_4.l T2_11.r T3_8.r T4_7.l T5_8.r ([0, 4041524852348788742, 3879808295605329926, 4122668535772659718, 3969976731806908422, 4077702831067856902, 3871038097297367046, 4257433751868882950, 3969818565374779398, 4185929577570656262, 4401636548955947014, 4123054889857753094, 1, 1, 1, 3744849866034790406, 1, 4050707750217908230, 3862022282107625478] ++ tail) = some tail from by
      intro tail
      rfl) suffix882
  | decide +kernel

theorem ok_root_8_7_8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_8.r.v).add T4_7.r.v).add T5_8.l.v) T1_4.l T2_11.r T3_8.r T4_7.r T5_8.l suffix882 = some suffix883 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_8.r.v).add T4_7.r.v).add T5_8.l.v) T1_4.l T2_11.r T3_8.r T4_7.r T5_8.l ([4553313481900081158] ++ tail) = some tail from by
      intro tail
      rfl) suffix883
  | decide +kernel

theorem ok_root_8_7_8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_8.r.v).add T4_7.r.v).add T5_8.r.v) T1_4.l T2_11.r T3_8.r T4_7.r T5_8.r suffix883 = some suffix979 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_8.r.v).add T4_7.r.v).add T5_8.r.v) T1_4.l T2_11.r T3_8.r T4_7.r T5_8.r ([0, 4230254176286408710, 3987578362136371206, 4544860101012037638, 4194260606270709766, 4347373897413828614, 4113731627847950342, 4607945431352590422, 4356398671465226246, 3996401255569915910, 3825659967498420230, 3987429300506656774, 4086490617174695942, 3924774077602709510, 4347189608554594310, 4113521019412316166, 4527082828040994822, 4122527969902788614, 4607550053599887654, 0, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 4608226477214007398, 4320747518492680198, 4607664102488310214, 0, 511, 511, 511, 511, 511, 511, 4608042085422104878, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 4140296627244695558, 3852628771533062150, 4454937770609909766, 4041331852943822854, 4275421916487524358, 4014793199203328006, 4608042256927604758, 4248470678626107398] ++ tail) = some tail from by
      intro tail
      rfl) suffix979
  | decide +kernel

theorem ok_root_8_7_8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_8.l.v).add T4_7.l.v).add T5_8.l.v) T1_4.r T2_11.l T3_8.l T4_7.l T5_8.l suffix979 = some suffix1012 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_8.l.v).add T4_7.l.v).add T5_8.l.v) T1_4.r T2_11.l T3_8.l T4_7.l T5_8.l ([0, 4237894494065165490, 4580167774148879110, 17, 4237894442525639810, 4291937612418180386, 4607303532286174126, 4084772140976735754, 4345980704934569194, 4391016967152829206, 4607391716152770878, 4174844270665811042, 4427045729774453438, 4472081623199261558, 4607540983605322230, 4237894553964184754, 4571160711955841798, 3967678688221218442, 4093779315048355290, 17, 3877606687125804746, 4030729040188675850, 4246901565174494834, 3895621085500987274, 3994700174550841154, 4012714821737047418, 4147822699346035786, 3877606858450970194, 3913635664261121450, 4102786702803781090, 4363995232661722298, 3958671548848735898, 4084772244223469050] ++ tail) = some tail from by
      intro tail
      rfl) suffix1012
  | decide +kernel

theorem ok_root_8_7_8_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.l.l T3_8.l.l T4_7.l.l T5_8.r.l suffix1013 = some suffix1037 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.l.l T3_8.l.l T4_7.l.l T5_8.r.l ([0, 9, 9, 9, 9, 9, 9, 9, 4607795846679659054, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 855, 9, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1037
  | decide +kernel

theorem ok_root_8_7_8_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.l.l T3_8.l.l T4_7.l.l T5_8.r.r suffix1037 = some suffix1038 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.l.l T3_8.l.l T4_7.l.l T5_8.r.r ([1267373621310289162] ++ tail) = some tail from by
      intro tail
      rfl) suffix1038
  | decide +kernel

theorem ok_root_8_7_8_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.l.l T3_8.l.l T4_7.l.r T5_8.r.l suffix1038 = some suffix1071 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.l.l T3_8.l.l T4_7.l.r T5_8.r.l ([0, 17, 915, 17, 915, 9, 9, 17, 915, 4607576227645809286, 915, 17, 915, 4607655238015042238, 915, 4607418035401827118, 915, 9, 9, 17, 915, 9, 9, 17, 9, 4607294933241832406, 1176203182287131866, 17, 915, 4607400306137105414, 9, 4553146313404056730, 915] ++ tail) = some tail from by
      intro tail
      rfl) suffix1071
  | decide +kernel

theorem ok_root_8_7_8_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.l.l T3_8.l.l T4_7.l.r T5_8.r.r suffix1071 = some suffix1103 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.l.l T3_8.l.l T4_7.l.r T5_8.r.r ([0, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 9, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915] ++ tail) = some tail from by
      intro tail
      rfl) suffix1103
  | decide +kernel

theorem ok_root_8_7_8_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.l.l T3_8.l.r T4_7.l.l T5_8.r.l suffix1103 = some suffix1104 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.l.l T3_8.l.r T4_7.l.l T5_8.r.l ([4436878465770480326] ++ tail) = some tail from by
      intro tail
      rfl) suffix1104
  | decide +kernel

theorem ok_root_8_7_8_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.l.l T3_8.l.r T4_7.l.l T5_8.r.r suffix1104 = some suffix1105 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.l.l T3_8.l.r T4_7.l.l T5_8.r.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1105
  | decide +kernel

theorem ok_root_8_7_8_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.l.l T3_8.l.r T4_7.l.r T5_8.r.l suffix1105 = some suffix1135 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.l.l T3_8.l.r T4_7.l.r T5_8.r.l ([0, 9, 9, 17, 9, 9, 9, 9, 4607725460872815350, 9, 4607497037189514086, 915, 9, 9, 4607567260064048030, 4607892337699832558, 9, 9, 9, 9, 9, 9, 9, 9, 4607250909986129082, 4607532015822152738, 9, 9, 4607338707866834162, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1135
  | decide +kernel

theorem ok_root_8_7_8_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.l.l T3_8.l.r T4_7.l.r T5_8.r.r suffix1135 = some suffix1161 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.l.l T3_8.l.r T4_7.l.r T5_8.r.r ([0, 9, 915, 915, 915, 9, 915, 915, 915, 915, 915, 9, 9, 915, 915, 915, 915, 9, 9, 9, 915, 915, 915, 9, 9, 915] ++ tail) = some tail from by
      intro tail
      rfl) suffix1161
  | decide +kernel

theorem ok_root_8_7_8_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.l.r T3_8.l.l T4_7.l.l T5_8.r.l suffix1161 = some suffix1194 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.l.r T3_8.l.l T4_7.l.l T5_8.r.l ([0, 1, 9, 855, 4608287955468083318, 9, 9, 4607971605306327470, 4608327392008626406, 855, 1, 855, 855, 1, 1, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855] ++ tail) = some tail from by
      intro tail
      rfl) suffix1194
  | decide +kernel

theorem ok_root_8_7_8_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.l.r T3_8.l.l T4_7.l.l T5_8.r.r suffix1194 = some suffix1195 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.l.r T3_8.l.l T4_7.l.l T5_8.r.r ([1033556074162954730] ++ tail) = some tail from by
      intro tail
      rfl) suffix1195
  | decide +kernel

theorem ok_root_8_7_8_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.l.r T3_8.l.l T4_7.l.r T5_8.r.l suffix1195 = some suffix1228 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.l.r T3_8.l.l T4_7.l.r T5_8.r.l ([0, 4607699381324448182, 915, 4607444629391008294, 915, 4607760782365491710, 4608112222510580006, 4607523596894413422, 915, 855, 855, 4607602984550367534, 915, 855, 855, 4607673130249625990, 915, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855] ++ tail) = some tail from by
      intro tail
      rfl) suffix1228
  | decide +kernel

theorem ok_root_8_7_8_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.l.r T3_8.l.l T4_7.l.r T5_8.r.r suffix1228 = some suffix1261 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.l.r T3_8.l.l T4_7.l.r T5_8.r.r ([0, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 855, 915, 915, 915, 855, 915, 855, 915, 855, 855, 855, 915, 855, 855, 855, 855] ++ tail) = some tail from by
      intro tail
      rfl) suffix1261
  | decide +kernel

theorem ok_root_8_7_8_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.l.r T3_8.l.r T4_7.l.l T5_8.r.l suffix1261 = some suffix1291 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.l.r T3_8.l.r T4_7.l.l T5_8.r.l ([0, 9, 9, 4608024235978056182, 9, 9, 9, 9, 1, 9, 4608173717869109534, 4608555867072299086, 9, 9, 4608235136052306286, 4608608493457432750, 9, 9, 855, 855, 9, 9, 855, 855, 855, 855, 9, 9, 4608015354144842390, 855] ++ tail) = some tail from by
      intro tail
      rfl) suffix1291
  | decide +kernel

theorem ok_root_8_7_8_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.l.r T3_8.l.r T4_7.l.l T5_8.r.r suffix1291 = some suffix1292 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.l.r T3_8.l.r T4_7.l.l T5_8.r.r ([3942778861034512502] ++ tail) = some tail from by
      intro tail
      rfl) suffix1292
  | decide +kernel

theorem ok_root_8_7_8_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.l.r T3_8.l.r T4_7.l.r T5_8.r.l suffix1292 = some suffix1325 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.l.r T3_8.l.r T4_7.l.r T5_8.r.l ([0, 4607830996650091078, 4608173632128975230, 4607602581539963558, 511, 4607892414833287814, 511, 511, 511, 4607971699611222382, 511, 511, 511, 511, 511, 511, 511, 855, 855, 4607338879280120822, 855, 4607672650122429382, 9, 4607426660006110250, 4607760508032172942, 855, 855, 855, 855, 855, 855, 4607549787919172438, 511] ++ tail) = some tail from by
      intro tail
      rfl) suffix1325
  | decide +kernel

theorem ok_root_8_7_8_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.l.r T3_8.l.r T4_7.l.r T5_8.r.r suffix1325 = some suffix1358 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.l.r T3_8.l.r T4_7.l.r T5_8.r.r ([0, 915, 915, 511, 915, 511, 9, 511, 511, 511, 915, 511, 511, 511, 511, 511, 511, 855, 915, 915, 915, 9, 9, 511, 915, 855, 855, 511, 855, 511, 3979141385585443190, 511, 511] ++ tail) = some tail from by
      intro tail
      rfl) suffix1358
  | decide +kernel

theorem ok_root_8_7_8_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.l.l T3_8.l.l T4_7.l.l T5_8.r.l suffix1358 = some suffix1359 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.l.l T3_8.l.l T4_7.l.l T5_8.r.l ([1266930311965013662] ++ tail) = some tail from by
      intro tail
      rfl) suffix1359
  | decide +kernel

theorem ok_root_8_7_8_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.l.l T3_8.l.l T4_7.l.l T5_8.r.r suffix1359 = some suffix1360 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.l.l T3_8.l.l T4_7.l.l T5_8.r.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1360
  | decide +kernel

theorem ok_root_8_7_8_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.l.l T3_8.l.l T4_7.l.r T5_8.r.l suffix1360 = some suffix1361 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.l.l T3_8.l.l T4_7.l.r T5_8.r.l ([1031864050320693230] ++ tail) = some tail from by
      intro tail
      rfl) suffix1361
  | decide +kernel

theorem ok_root_8_7_8_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.l.l T3_8.l.l T4_7.l.r T5_8.r.r suffix1361 = some suffix1375 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.l.l T3_8.l.l T4_7.l.r T5_8.r.r ([0, 9, 9, 9, 9, 915, 915, 9, 9, 915, 915, 855, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1375
  | decide +kernel

theorem ok_root_8_7_8_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.l.l T3_8.l.r T4_7.l.l T5_8.r.l suffix1375 = some suffix1376 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.l.l T3_8.l.r T4_7.l.l T5_8.r.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1376
  | decide +kernel

theorem ok_root_8_7_8_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.l.l T3_8.l.r T4_7.l.l T5_8.r.r suffix1376 = some suffix1377 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.l.l T3_8.l.r T4_7.l.l T5_8.r.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1377
  | decide +kernel

theorem ok_root_8_7_8_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.l.l T3_8.l.r T4_7.l.r T5_8.r.l suffix1377 = some suffix1378 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.l.l T3_8.l.r T4_7.l.r T5_8.r.l ([3958820568178169650] ++ tail) = some tail from by
      intro tail
      rfl) suffix1378
  | decide +kernel

theorem ok_root_8_7_8_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.l.l T3_8.l.r T4_7.l.r T5_8.r.r suffix1378 = some suffix1392 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.l.l T3_8.l.r T4_7.l.r T5_8.r.r ([0, 9, 9, 9, 9, 9, 915, 9, 9, 9, 9, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1392
  | decide +kernel

theorem ok_root_8_7_8_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.l.r T3_8.l.l T4_7.l.l T5_8.r.l suffix1392 = some suffix1424 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.l.r T3_8.l.l T4_7.l.l T5_8.r.l ([0, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855] ++ tail) = some tail from by
      intro tail
      rfl) suffix1424
  | decide +kernel

theorem ok_root_8_7_8_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.l.r T3_8.l.l T4_7.l.l T5_8.r.r suffix1424 = some suffix1438 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.l.r T3_8.l.l T4_7.l.l T5_8.r.r ([0, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855] ++ tail) = some tail from by
      intro tail
      rfl) suffix1438
  | decide +kernel

theorem ok_root_8_7_8_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.l.r T3_8.l.l T4_7.l.r T5_8.r.l suffix1438 = some suffix1471 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.l.r T3_8.l.l T4_7.l.r T5_8.r.l ([0, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855] ++ tail) = some tail from by
      intro tail
      rfl) suffix1471
  | decide +kernel

theorem ok_root_8_7_8_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.l.r T3_8.l.l T4_7.l.r T5_8.r.r suffix1471 = some suffix1503 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.l.r T3_8.l.l T4_7.l.r T5_8.r.r ([0, 855, 855, 855, 915, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855] ++ tail) = some tail from by
      intro tail
      rfl) suffix1503
  | decide +kernel

theorem ok_root_8_7_8_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.l.r T3_8.l.r T4_7.l.l T5_8.r.l suffix1503 = some suffix1529 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.l.r T3_8.l.r T4_7.l.l T5_8.r.l ([0, 855, 855, 855, 9, 855, 855, 855, 855, 855, 9, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855] ++ tail) = some tail from by
      intro tail
      rfl) suffix1529
  | decide +kernel

theorem ok_root_8_7_8_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.l.r T3_8.l.r T4_7.l.l T5_8.r.r suffix1529 = some suffix1543 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.l.r T3_8.l.r T4_7.l.l T5_8.r.r ([0, 855, 9, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855] ++ tail) = some tail from by
      intro tail
      rfl) suffix1543
  | decide +kernel

theorem ok_root_8_7_8_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.l.r T3_8.l.r T4_7.l.r T5_8.r.l suffix1543 = some suffix1576 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.l.r T3_8.l.r T4_7.l.r T5_8.r.l ([0, 855, 855, 855, 855, 855, 855, 4535131777807422938, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855] ++ tail) = some tail from by
      intro tail
      rfl) suffix1576
  | decide +kernel

theorem ok_root_8_7_8_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.l.r T3_8.l.r T4_7.l.r T5_8.r.r suffix1576 = some suffix1609 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.l.r T3_8.l.r T4_7.l.r T5_8.r.r ([0, 855, 855, 855, 855, 855, 9, 855, 915, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855] ++ tail) = some tail from by
      intro tail
      rfl) suffix1609
  | decide +kernel

theorem ok_root_8_7_8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_8.l.v).add T4_7.l.v).add T5_8.r.v) T1_4.r T2_11.l T3_8.l T4_7.l T5_8.r suffix1012 = some suffix1609 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_11.l T3_8.l T4_7.l T5_8.r suffix1013 = some suffix1609
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1358)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1161)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1103)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1038)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1037)
            · exact ok_root_8_7_8_b17_b0
            · exact ok_root_8_7_8_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1071)
            · exact ok_root_8_7_8_b17_b2
            · exact ok_root_8_7_8_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1105)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1104)
            · exact ok_root_8_7_8_b17_b4
            · exact ok_root_8_7_8_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1135)
            · exact ok_root_8_7_8_b17_b6
            · exact ok_root_8_7_8_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1261)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1195)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1194)
            · exact ok_root_8_7_8_b17_b8
            · exact ok_root_8_7_8_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1228)
            · exact ok_root_8_7_8_b17_b10
            · exact ok_root_8_7_8_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1292)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1291)
            · exact ok_root_8_7_8_b17_b12
            · exact ok_root_8_7_8_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1325)
            · exact ok_root_8_7_8_b17_b14
            · exact ok_root_8_7_8_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1392)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1375)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1360)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1359)
            · exact ok_root_8_7_8_b17_b16
            · exact ok_root_8_7_8_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1361)
            · exact ok_root_8_7_8_b17_b18
            · exact ok_root_8_7_8_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1377)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1376)
            · exact ok_root_8_7_8_b17_b20
            · exact ok_root_8_7_8_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1378)
            · exact ok_root_8_7_8_b17_b22
            · exact ok_root_8_7_8_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1503)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1438)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1424)
            · exact ok_root_8_7_8_b17_b24
            · exact ok_root_8_7_8_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1471)
            · exact ok_root_8_7_8_b17_b26
            · exact ok_root_8_7_8_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1543)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1529)
            · exact ok_root_8_7_8_b17_b28
            · exact ok_root_8_7_8_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1576)
            · exact ok_root_8_7_8_b17_b30
            · exact ok_root_8_7_8_b17_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay04_11
