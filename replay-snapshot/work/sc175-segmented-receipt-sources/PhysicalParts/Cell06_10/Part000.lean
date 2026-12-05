import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell06_10
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay06_10
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_6.v).add T2_10.v).add v.v) T1_6 T2_10 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix18 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([2341878988754824478, 1973931242305597094, 1049467010984615934, 653028030213422710, 13, 0, 240353249448623390, 6457451943172970, 13, 1218443609078192658, 7168892341934802, 1777394538936015666, 6080972221426626, 6882914990038838, 1006655189031066710, 4871968011554694, 6706220397448318, 6776967509056550] ++ tail) = some tail from by
      intro tail
      rfl) suffix18
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix18 = some suffix121 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([2594080508034673694, 2612095223286013102, 2558051007739513990, 0, 2269820991786978186, 2161734823909317250, 0, 1594517241606148094, 1757846421604159014, 17, 2558050295566995126, 2828265770409356798, 0, 2080667734575315738, 1702366271804258554, 17, 17, 896222263961542606, 645158246599286526, 5894428925320334, 17, 1558251358621932758, 1747403246662552522, 1675344801441889926, 1685806419120159750, 1352725794870262178, 17, 2567057579963296746, 2314856592974748122, 0, 1288036522389068378, 2099071353914128322, 0, 2721190132061777382, 0, 2316565454609270970, 1811731400042649370, 3071460177042893090, 2783230552259167970, 9, 1533528457435851506, 331102541695023794, 1254701105169434882, 0, 2324663972512570926, 9, 1767812395543022266, 3000414322771426326, 2846896244399250402, 2785081043555846522, 0, 9, 1810752598467649334, 2037255575792434154, 342996908596132174, 17, 9, 952836784439507498, 1732364140479318074, 2513014514486553410, 1972583399637383426, 1261871081009928326, 671556915988936574, 2424959709323463194, 0, 9, 9, 9, 9, 3377705299086348918, 2119137145966807314, 1524767548296116138, 0, 3706854151391971146, 3217681204579026386, 0, 1948255609732199746, 3422978578835305530, 1518150270716999586, 1774994942737475326, 1441856834636871194, 3298070024048079470, 3474667977649811462, 5, 2785608318598031130, 1996819137308283830, 0, 2576065553272722730, 9, 6862025426164010, 346783394622765282, 726655904672478410, 5, 0, 2226924977729261574, 0, 9, 0, 9, 4713369108581782, 0, 1981591062604934114, 567462127454085086] ++ tail) = some tail from by
      intro tail
      rfl) suffix121
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix121 = some suffix255 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([0, 17, 0, 17, 17, 17, 17, 0, 0, 3134511512027807214, 0, 17, 17, 3368716543022908858, 0, 17, 9, 17, 3179944139932310530, 17, 17, 3387390184651176546, 17, 0, 9, 17, 2837731772031089750, 2657130768031349822, 17, 17, 17, 17, 17, 1815207437333489774, 1333072168152577918, 17, 17, 3018209003639184186, 0, 9, 9, 9, 9, 3134723434756446994, 9, 9, 9, 1491581776134030914, 9, 3643779193688676642, 3706469292155066338, 9, 9, 3035433221615483850, 17, 3260613006043929630, 3098483616910293506, 0, 17, 3959346783277401802, 17, 0, 17, 17, 4363993661015499734, 4111792810988147086, 17, 17, 17, 4265864321700368390, 3779718170877399046, 3635500158896072426, 0, 3798135864427488150, 4095048139011768326, 9, 9, 4274256323745703162, 4418037698046927518, 9, 4112922397032309310, 3942717124529623046, 3609416310094852102, 4148806632847949830, 17, 17, 3625404103381895474, 3526325340842329618, 0, 3206569827949036438, 0, 959273957091432066, 17, 0, 9, 9, 3017419038675843666, 9, 1000386432578262322, 9, 3535332866539292290, 9, 1900526451525575690, 17, 2927347071396087810, 2256310584355984482, 0, 3581753027271593990, 9, 4255908626128650494, 4193754548833411078, 2802266430529441798, 3431750195042829150, 1175447941720482290, 0, 9, 3135206962208618634, 3370874441967092158, 3788571457590280694, 0, 0, 9, 1982993594631250878, 2945871497992869346, 2801475449121243854, 9, 3064384402888368134, 2767086053124374534, 3473311417239805958, 3135730938607542278, 1, 0, 0, 1303583975186268614] ++ tail) = some tail from by
      intro tail
      rfl) suffix255
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix255 = some suffix265 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([3044440729893698678, 0, 3125505540697602762, 0, 0, 0, 3215577898753447802, 0, 3086324449059143702, 2910991203789258758] ++ tail) = some tail from by
      intro tail
      rfl) suffix265
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix265 = some suffix266 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([3135749324972081158] ++ tail) = some tail from by
      intro tail
      rfl) suffix266
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix266 = some suffix268 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([3378702472576082406, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix268
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix268 = some suffix314 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([2947020281494792946, 3243924155122788066, 3316931805296680966, 1014650804918819258, 1839626675420141674, 2326691823562528898, 448295625356909370, 9, 2380465948559979730, 0, 2469345748382560622, 2874960805716992006, 2865503722059895774, 3387983577335128214, 9, 0, 1, 3460490656158556166, 6817315537513298, 0, 9, 0, 1604167119664771750, 2234917890400022534, 1121781698925588774, 1794176601294016518, 2207297256643966090, 2765779344565514654, 1567259099731072458, 1981590643397718950, 1658575112534840418, 2298166077293216070, 1207693070753215214, 0, 2730863930953711622, 3207678066548064262, 3397396890355171334, 2648141495847268358, 2884065595133927430, 2045706095471304710, 0, 0, 0, 1612296296988363378, 2476988192501468462, 2828269075298855258] ++ tail) = some tail from by
      intro tail
      rfl) suffix314
  | decide +kernel

noncomputable def run_root_7 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_6.v).add T2_10.v).add T3_7.v).add v.v) T1_6 T2_10 T3_7 v L5

theorem ok_root_7_0 : run_root_7 T4_0 suffix314 = some suffix316 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_0 ([9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix316
  | decide +kernel

theorem ok_root_7_1 : run_root_7 T4_1 suffix316 = some suffix319 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_1 ([9, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix319
  | decide +kernel

theorem ok_root_7_2 : run_root_7 T4_2 suffix319 = some suffix320 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_2 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix320
  | decide +kernel

theorem ok_root_7_3 : run_root_7 T4_3 suffix320 = some suffix320 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix320
  | decide +kernel

theorem ok_root_7_4 : run_root_7 T4_4 suffix320 = some suffix320 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix320
  | decide +kernel

theorem ok_root_7_5 : run_root_7 T4_5 suffix320 = some suffix322 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_5 ([1605386426516838394, 2479682012185630698] ++ tail) = some tail from by
      intro tail
      rfl) suffix322
  | decide +kernel

theorem ok_root_7_6 : run_root_7 T4_6 suffix322 = some suffix327 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_6 ([0, 6803012748671722, 186814039237691858, 1497676648258234626, 2416638604846639154] ++ tail) = some tail from by
      intro tail
      rfl) suffix327
  | decide +kernel

noncomputable def run_root_7_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_10.v).add T3_7.v).add T4_7.v).add v.v) T1_6 T2_10 T3_7 T4_7 v

theorem ok_root_7_7_0 : run_root_7_7 T5_0 suffix327 = some suffix513 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_7 T5_0 ([0, 2848412423397786582, 3343852904165228550, 0, 2387934200904847854, 2181010098287112982, 9, 2730172261795218126, 13, 2613364007635944446, 9, 2415425577896788934, 0, 3153814263775805542, 2649178387002613910, 1, 3127012100185686390, 2469258298553000342, 2784607347218923526, 2280327068068577622, 2631713735549124614, 3415005114969604478, 3608704180059234310, 2964386062625661326, 3198617490001879062, 3464834359170114230, 3735094643694797078, 2883606579715531446, 0, 871, 507, 507, 507, 3563553740086739390, 3653643427899359542, 507, 507, 507, 507, 507, 507, 871, 871, 507, 507, 871, 871, 507, 507, 871, 871, 507, 507, 871, 3932998271313502646, 871, 507, 2838500820287955254, 3072776253815152646, 2721705768858124918, 1819358715860480006, 1929836428946208298, 0, 2181440544204616478, 1625795937403498758, 2370996791214624814, 3852759120740516726, 2776082150610289898, 0, 1580565564369912138, 507, 3361743615962809578, 1909522224121262666, 1414126334693740950, 507, 871, 4410669334085132998, 871, 507, 13, 2193213442774631254, 871, 507, 3672905406060726010, 3970354087544284858, 2732462323353848202, 2542114872471954538, 0, 1535723623659459318, 1896011971445355074, 1713584877568602998, 1387105965984850070, 1416672362282350018, 0, 0, 9, 3090806599622198570, 9, 2937912970839647474, 0, 3707782671781561038, 3896969366920577398, 3315666447013225158, 3527379902022369638, 13, 4131533980679717590, 3370065141279695906, 0, 871, 871, 871, 507, 871, 871, 871, 507, 871, 871, 871, 507, 871, 871, 871, 507, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 3234826005632123510, 3473561066995400974, 3244201923534210022, 2413771585989407038, 3680519181459145762, 3887720240747864822, 3735058600161215994, 4194425831039960218, 9, 3878954989885588150, 3726271303290545602, 4167685802741441650, 2434265975037282290, 0, 13, 0, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 13, 3037739529229526770, 3492840586063234570, 3002757465857829522, 3636876608861284418, 13, 3664100516815095874, 2281038035253249506, 0, 3073276338415887262, 3451658215549264398, 4077860229647459386, 2137213117760448434, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix513
  | decide +kernel

theorem ok_root_7_7_1 : run_root_7_7 T5_1 suffix513 = some suffix615 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_7 T5_1 ([0, 0, 1, 1, 1, 0, 507, 507, 507, 507, 507, 4023026369295130966, 507, 507, 507, 507, 507, 1, 3280399190267781126, 1, 0, 2233782539400458258, 0, 507, 507, 4312645251641508686, 507, 4572834225301537294, 507, 507, 2549033448344789614, 2855278643618967998, 507, 507, 2301335868463854302, 507, 4123680343718715398, 3292056565948721746, 3364185829308549578, 0, 507, 3556750981689688070, 0, 3725622166279086086, 1, 4455872696644460798, 0, 871, 1255, 507, 507, 871, 1255, 507, 507, 507, 507, 871, 507, 507, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 507, 4122589723700756486, 3635822947012206598, 4014494090344013894, 4014732177065943046, 4112948931340296574, 4320220419452395526, 4608862893462946550, 4609109870842659358, 4122220090694861118, 4600163694910956230, 4609373903973593582, 4610773717982146582, 0, 4267609255317202106, 4610297007248147318, 3462639198469032786, 3719969491553041330, 4357997907422716934, 4610517107326325470, 3462920673470557082, 4132562838807095234, 4610331762047530738, 3538910121416690610, 4035150504463465742, 4249920312001247154, 4610543074513549018, 0, 4610610096774189838, 4610600798253413978, 2936344366455115854, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix615
  | decide +kernel

theorem ok_root_7_7_2 : run_root_7_7 T5_2 suffix615 = some suffix616 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_7 T5_2 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix616
  | decide +kernel

theorem ok_root_7_7_3 : run_root_7_7 T5_3 suffix616 = some suffix616 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_7 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix616
  | decide +kernel

theorem ok_root_7_7_4 : run_root_7_7 T5_4 suffix616 = some suffix616 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_7 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix616
  | decide +kernel

theorem ok_root_7_7_5 : run_root_7_7 T5_5 suffix616 = some suffix616 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_7 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix616
  | decide +kernel

theorem ok_root_7_7_6 : run_root_7_7 T5_6 suffix616 = some suffix616 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_7 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix616
  | decide +kernel

theorem ok_root_7_7_7 : run_root_7_7 T5_7 suffix616 = some suffix616 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_7 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix616
  | decide +kernel

theorem ok_root_7_7_8 : run_root_7_7 T5_8 suffix616 = some suffix616 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_7 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix616
  | decide +kernel

theorem ok_root_7_7_9 : run_root_7_7 T5_9 suffix616 = some suffix616 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_7 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix616
  | decide +kernel

theorem ok_root_7_7_10 : run_root_7_7 T5_10 suffix616 = some suffix617 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_7 T5_10 ([60905269070465562] ++ tail) = some tail from by
      intro tail
      rfl) suffix617
  | decide +kernel

theorem ok_root_7_7_11 : run_root_7_7 T5_11 suffix617 = some suffix621 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_7 T5_11 ([0, 1659127956430566882, 2199586213691623298, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix621
  | decide +kernel

theorem ok_root_7_7 : run_root_7 T4_7 suffix327 = some suffix621 := by
  have h12 : allH [] run_root_7_7 suffix621 = some suffix621 := rfl
  have h11 := prepend (f := run_root_7_7) ok_root_7_7_11 h12
  have h10 := prepend (f := run_root_7_7) ok_root_7_7_10 h11
  have h9 := prepend (f := run_root_7_7) ok_root_7_7_9 h10
  have h8 := prepend (f := run_root_7_7) ok_root_7_7_8 h9
  have h7 := prepend (f := run_root_7_7) ok_root_7_7_7 h8
  have h6 := prepend (f := run_root_7_7) ok_root_7_7_6 h7
  have h5 := prepend (f := run_root_7_7) ok_root_7_7_5 h6
  have h4 := prepend (f := run_root_7_7) ok_root_7_7_4 h5
  have h3 := prepend (f := run_root_7_7) ok_root_7_7_3 h4
  have h2 := prepend (f := run_root_7_7) ok_root_7_7_2 h3
  have h1 := prepend (f := run_root_7_7) ok_root_7_7_1 h2
  have h0 := prepend (f := run_root_7_7) ok_root_7_7_0 h1
  exact h0

noncomputable def run_root_7_8 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_10.v).add T3_7.v).add T4_8.v).add v.v) T1_6 T2_10 T3_7 T4_8 v

theorem ok_root_7_8_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.l.v).add T3_7.l.v).add T4_8.l.v).add T5_0.l.v) T1_6.l T2_10.l T3_7.l T4_8.l T5_0.l suffix622 = some suffix623 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.l.v).add T3_7.l.v).add T4_8.l.v).add T5_0.l.v) T1_6.l T2_10.l T3_7.l T4_8.l T5_0.l ([6383137118009006] ++ tail) = some tail from by
      intro tail
      rfl) suffix623
  | decide +kernel

theorem ok_root_7_8_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.l.v).add T3_7.l.v).add T4_8.l.v).add T5_0.r.v) T1_6.l T2_10.l T3_7.l T4_8.l T5_0.r suffix623 = some suffix744 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.l.v).add T3_7.l.v).add T4_8.l.v).add T5_0.r.v) T1_6.l T2_10.l T3_7.l T4_8.l T5_0.r ([0, 1955343041857614038, 2261781527923847174, 1076833801020879158, 1405746296236077062, 1442152337555067350, 1784523009738280966, 221466513779978966, 392674080521711886, 1730409402633326726, 1, 1158685114494349734, 1577643368563118086, 21, 23664891516678342, 2360596304569119158, 2621849321119645742, 1612665038877217270, 1846878865477513310, 457489865936728958, 0, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 788690878993412878, 0, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 2162684280288891230, 2460010074256318470, 1306693037589008798, 1594967660476903430, 1721617003282920086, 0, 507, 507, 507, 507, 507, 507, 507, 507, 735, 507, 507, 507, 507, 507, 507, 507, 507, 507, 735, 507, 735, 507, 735, 507, 735, 507, 338665305230193366, 455750597665034382] ++ tail) = some tail from by
      intro tail
      rfl) suffix744
  | decide +kernel

theorem ok_root_7_8_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.l.v).add T3_7.l.v).add T4_8.r.v).add T5_0.l.v) T1_6.l T2_10.l T3_7.l T4_8.r T5_0.l suffix744 = some suffix745 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.l.v).add T3_7.l.v).add T4_8.r.v).add T5_0.l.v) T1_6.l T2_10.l T3_7.l T4_8.r T5_0.l ([5649217502295586] ++ tail) = some tail from by
      intro tail
      rfl) suffix745
  | decide +kernel

theorem ok_root_7_8_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.l.v).add T3_7.l.v).add T4_8.r.v).add T5_0.r.v) T1_6.l T2_10.l T3_7.l T4_8.r T5_0.r suffix745 = some suffix746 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.l.v).add T3_7.l.v).add T4_8.r.v).add T5_0.r.v) T1_6.l T2_10.l T3_7.l T4_8.r T5_0.r ([136452891605988550] ++ tail) = some tail from by
      intro tail
      rfl) suffix746
  | decide +kernel

theorem ok_root_7_8_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.l.v).add T3_7.r.v).add T4_8.l.v).add T5_0.l.v) T1_6.l T2_10.l T3_7.r T4_8.l T5_0.l suffix746 = some suffix747 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.l.v).add T3_7.r.v).add T4_8.l.v).add T5_0.l.v) T1_6.l T2_10.l T3_7.r T4_8.l T5_0.l ([123717537983502018] ++ tail) = some tail from by
      intro tail
      rfl) suffix747
  | decide +kernel

theorem ok_root_7_8_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.l.v).add T3_7.r.v).add T4_8.l.v).add T5_0.r.v) T1_6.l T2_10.l T3_7.r T4_8.l T5_0.r suffix747 = some suffix882 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.l.v).add T3_7.r.v).add T4_8.l.v).add T5_0.r.v) T1_6.l T2_10.l T3_7.r T4_8.l T5_0.r ([0, 420358125560788018, 949508943552442954, 6247874693797586, 6512177845982834, 8133844254858058, 7541095885019946, 6326164494717962, 96697816583238046, 21, 6688074003519106, 1140924183480251690, 0, 507, 507, 507, 507, 574113323721684786, 507, 6802259190454610, 507, 507, 507, 507, 507, 259072576288978730, 507, 6890237300439386, 507, 507, 507, 507, 507, 871, 507, 871, 507, 507, 507, 507, 507, 2191564175819106538, 507, 735, 507, 6062633077602042, 0, 507, 507, 507, 507, 5, 507, 507, 507, 507, 507, 507, 6864200982034842, 507, 507, 507, 507, 507, 507, 6934337714231818, 507, 5, 507, 507, 507, 507, 507, 507, 507, 735, 507, 584122155914591202, 405319796410244774, 7276294814677826, 7874857508461702, 645897900894524666, 0, 735, 507, 507, 507, 7733357215332026, 735, 507, 507, 735, 507, 507, 507, 735, 507, 735, 507, 735, 507, 735, 507, 735, 507, 6423427321239330, 0, 507, 507, 507, 507, 735, 507, 507, 507, 507, 507, 507, 507, 735, 507, 735, 507, 735, 507, 735, 507, 735, 507, 735, 507, 7894766448081882, 18010752802799086, 21, 7804626530175970] ++ tail) = some tail from by
      intro tail
      rfl) suffix882
  | decide +kernel

theorem ok_root_7_8_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.l.v).add T3_7.r.v).add T4_8.r.v).add T5_0.l.v) T1_6.l T2_10.l T3_7.r T4_8.r T5_0.l suffix882 = some suffix882 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.l.v).add T3_7.r.v).add T4_8.r.v).add T5_0.l.v) T1_6.l T2_10.l T3_7.r T4_8.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix882
  | decide +kernel

theorem ok_root_7_8_0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.l.v).add T3_7.r.v).add T4_8.r.v).add T5_0.r.v) T1_6.l T2_10.l T3_7.r T4_8.r T5_0.r suffix882 = some suffix889 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.l.v).add T3_7.r.v).add T4_8.r.v).add T5_0.r.v) T1_6.l T2_10.l T3_7.r T4_8.r T5_0.r ([0, 21, 6459435420973018, 7418027950807874, 21, 6644144817854426, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix889
  | decide +kernel

theorem ok_root_7_8_0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.r.v).add T3_7.l.v).add T4_8.l.v).add T5_0.l.v) T1_6.l T2_10.r T3_7.l T4_8.l T5_0.l suffix889 = some suffix890 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.r.v).add T3_7.l.v).add T4_8.l.v).add T5_0.l.v) T1_6.l T2_10.r T3_7.l T4_8.l T5_0.l ([285742366021276834] ++ tail) = some tail from by
      intro tail
      rfl) suffix890
  | decide +kernel

theorem ok_root_7_8_0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.r.v).add T3_7.l.v).add T4_8.l.v).add T5_0.r.v) T1_6.l T2_10.r T3_7.l T4_8.l T5_0.r suffix890 = some suffix899 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.r.v).add T3_7.l.v).add T4_8.l.v).add T5_0.r.v) T1_6.l T2_10.r T3_7.l T4_8.l T5_0.r ([0, 1937746251608011030, 2280134430044258310, 978220630349984094, 1361114800023990278, 1424643413746340446, 558444055464353798, 21, 59799005755732070] ++ tail) = some tail from by
      intro tail
      rfl) suffix899
  | decide +kernel

theorem ok_root_7_8_0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.r.v).add T3_7.l.v).add T4_8.r.v).add T5_0.l.v) T1_6.l T2_10.r T3_7.l T4_8.r T5_0.l suffix899 = some suffix899 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.r.v).add T3_7.l.v).add T4_8.r.v).add T5_0.l.v) T1_6.l T2_10.r T3_7.l T4_8.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix899
  | decide +kernel

theorem ok_root_7_8_0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.r.v).add T3_7.l.v).add T4_8.r.v).add T5_0.r.v) T1_6.l T2_10.r T3_7.l T4_8.r T5_0.r suffix899 = some suffix900 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.r.v).add T3_7.l.v).add T4_8.r.v).add T5_0.r.v) T1_6.l T2_10.r T3_7.l T4_8.r T5_0.r ([6529410273670426] ++ tail) = some tail from by
      intro tail
      rfl) suffix900
  | decide +kernel

theorem ok_root_7_8_0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.r.v).add T3_7.r.v).add T4_8.l.v).add T5_0.l.v) T1_6.l T2_10.r T3_7.r T4_8.l T5_0.l suffix900 = some suffix901 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.r.v).add T3_7.r.v).add T4_8.l.v).add T5_0.l.v) T1_6.l T2_10.r T3_7.r T4_8.l T5_0.l ([6993967291234058] ++ tail) = some tail from by
      intro tail
      rfl) suffix901
  | decide +kernel

theorem ok_root_7_8_0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.r.v).add T3_7.r.v).add T4_8.l.v).add T5_0.r.v) T1_6.l T2_10.r T3_7.r T4_8.l T5_0.r suffix901 = some suffix907 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.r.v).add T3_7.r.v).add T4_8.l.v).add T5_0.r.v) T1_6.l T2_10.r T3_7.r T4_8.l T5_0.r ([0, 213851661527667914, 160266279448179182, 21, 6872517229942458, 7699142464613178] ++ tail) = some tail from by
      intro tail
      rfl) suffix907
  | decide +kernel

theorem ok_root_7_8_0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.r.v).add T3_7.r.v).add T4_8.r.v).add T5_0.l.v) T1_6.l T2_10.r T3_7.r T4_8.r T5_0.l suffix907 = some suffix907 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.r.v).add T3_7.r.v).add T4_8.r.v).add T5_0.l.v) T1_6.l T2_10.r T3_7.r T4_8.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix907
  | decide +kernel

theorem ok_root_7_8_0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.r.v).add T3_7.r.v).add T4_8.r.v).add T5_0.r.v) T1_6.l T2_10.r T3_7.r T4_8.r T5_0.r suffix907 = some suffix908 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.r.v).add T3_7.r.v).add T4_8.r.v).add T5_0.r.v) T1_6.l T2_10.r T3_7.r T4_8.r T5_0.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix908
  | decide +kernel

theorem ok_root_7_8_0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.l.v).add T3_7.l.v).add T4_8.l.v).add T5_0.l.v) T1_6.r T2_10.l T3_7.l T4_8.l T5_0.l suffix908 = some suffix925 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.l.v).add T3_7.l.v).add T4_8.l.v).add T5_0.l.v) T1_6.r T2_10.l T3_7.l T4_8.l T5_0.l ([0, 2576706938505970654, 1972882056206881782, 2369875035951215914, 1495772788042462514, 9, 1693931644092945334, 2117933018871997690, 1095260404721366282, 3027075315083617522, 2513278457751725290, 2973427196416886370, 2243387372910720578, 9, 9, 2802558751543395906, 1946457750954288674] ++ tail) = some tail from by
      intro tail
      rfl) suffix925
  | decide +kernel

theorem ok_root_7_8_0_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.l.l.v).add T5_0.r.l.v) T1_6.r.l T2_10.l.l T3_7.l.l T4_8.l.l T5_0.r.l suffix926 = some suffix927 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.l.l.v).add T5_0.r.l.v) T1_6.r.l T2_10.l.l T3_7.l.l T4_8.l.l T5_0.r.l ([2801913505721926350] ++ tail) = some tail from by
      intro tail
      rfl) suffix927
  | decide +kernel

theorem ok_root_7_8_0_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.l.l.v).add T5_0.r.r.v) T1_6.r.l T2_10.l.l T3_7.l.l T4_8.l.l T5_0.r.r suffix927 = some suffix928 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.l.l.v).add T5_0.r.r.v) T1_6.r.l T2_10.l.l T3_7.l.l T4_8.l.l T5_0.r.r ([3036144924508201326] ++ tail) = some tail from by
      intro tail
      rfl) suffix928
  | decide +kernel

theorem ok_root_7_8_0_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.l.r.v).add T5_0.r.l.v) T1_6.r.l T2_10.l.l T3_7.l.l T4_8.l.r T5_0.r.l suffix928 = some suffix929 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.l.r.v).add T5_0.r.l.v) T1_6.r.l T2_10.l.l T3_7.l.l T4_8.l.r T5_0.r.l ([2171049424882676454] ++ tail) = some tail from by
      intro tail
      rfl) suffix929
  | decide +kernel

theorem ok_root_7_8_0_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.l.r.v).add T5_0.r.r.v) T1_6.r.l T2_10.l.l T3_7.l.l T4_8.l.r T5_0.r.r suffix929 = some suffix930 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.l.r.v).add T5_0.r.r.v) T1_6.r.l T2_10.l.l T3_7.l.l T4_8.l.r T5_0.r.r ([2396256043638264206] ++ tail) = some tail from by
      intro tail
      rfl) suffix930
  | decide +kernel

theorem ok_root_7_8_0_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.l.l.v).add T5_0.r.l.v) T1_6.r.l T2_10.l.l T3_7.l.r T4_8.l.l T5_0.r.l suffix930 = some suffix931 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.l.l.v).add T5_0.r.l.v) T1_6.r.l T2_10.l.l T3_7.l.r T4_8.l.l T5_0.r.l ([1366745940335990558] ++ tail) = some tail from by
      intro tail
      rfl) suffix931
  | decide +kernel

theorem ok_root_7_8_0_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.l.l.v).add T5_0.r.r.v) T1_6.r.l T2_10.l.l T3_7.l.r T4_8.l.l T5_0.r.r suffix931 = some suffix964 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.l.l.v).add T5_0.r.r.v) T1_6.r.l T2_10.l.l T3_7.l.r T4_8.l.l T5_0.r.r ([0, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 871, 507, 871, 507, 871, 507, 871, 507, 735, 507, 735, 507, 735, 507, 735, 507] ++ tail) = some tail from by
      intro tail
      rfl) suffix964
  | decide +kernel

theorem ok_root_7_8_0_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.l.r.v).add T5_0.r.l.v) T1_6.r.l T2_10.l.l T3_7.l.r T4_8.l.r T5_0.r.l suffix964 = some suffix965 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.l.r.v).add T5_0.r.l.v) T1_6.r.l T2_10.l.l T3_7.l.r T4_8.l.r T5_0.r.l ([199241136106109206] ++ tail) = some tail from by
      intro tail
      rfl) suffix965
  | decide +kernel

theorem ok_root_7_8_0_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.l.r.v).add T5_0.r.r.v) T1_6.r.l T2_10.l.l T3_7.l.r T4_8.l.r T5_0.r.r suffix965 = some suffix998 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.l.r.v).add T5_0.r.r.v) T1_6.r.l T2_10.l.l T3_7.l.r T4_8.l.r T5_0.r.r ([0, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 871, 507, 871, 507, 735, 507, 871, 507, 735, 507, 735, 507, 507, 507, 735, 507] ++ tail) = some tail from by
      intro tail
      rfl) suffix998
  | decide +kernel

theorem ok_root_7_8_0_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.l.l.v).add T5_0.r.l.v) T1_6.r.l T2_10.l.r T3_7.l.l T4_8.l.l T5_0.r.l suffix998 = some suffix999 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.l.l.v).add T5_0.r.l.v) T1_6.r.l T2_10.l.r T3_7.l.l T4_8.l.l T5_0.r.l ([2649046273808368254] ++ tail) = some tail from by
      intro tail
      rfl) suffix999
  | decide +kernel

theorem ok_root_7_8_0_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.l.l.v).add T5_0.r.r.v) T1_6.r.l T2_10.l.r T3_7.l.l T4_8.l.l T5_0.r.r suffix999 = some suffix1000 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.l.l.v).add T5_0.r.r.v) T1_6.r.l T2_10.l.r T3_7.l.l T4_8.l.l T5_0.r.r ([2928313697458249998] ++ tail) = some tail from by
      intro tail
      rfl) suffix1000
  | decide +kernel

theorem ok_root_7_8_0_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.l.r.v).add T5_0.r.l.v) T1_6.r.l T2_10.l.r T3_7.l.l T4_8.l.r T5_0.r.l suffix1000 = some suffix1001 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.l.r.v).add T5_0.r.l.v) T1_6.r.l T2_10.l.r T3_7.l.l T4_8.l.r T5_0.r.l ([1928127818377605782] ++ tail) = some tail from by
      intro tail
      rfl) suffix1001
  | decide +kernel

theorem ok_root_7_8_0_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.l.r.v).add T5_0.r.r.v) T1_6.r.l T2_10.l.r T3_7.l.l T4_8.l.r T5_0.r.r suffix1001 = some suffix1002 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.l.r.v).add T5_0.r.r.v) T1_6.r.l T2_10.l.r T3_7.l.l T4_8.l.r T5_0.r.r ([2198379238089818406] ++ tail) = some tail from by
      intro tail
      rfl) suffix1002
  | decide +kernel

theorem ok_root_7_8_0_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.l.l.v).add T5_0.r.l.v) T1_6.r.l T2_10.l.r T3_7.l.r T4_8.l.l T5_0.r.l suffix1002 = some suffix1035 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.l.l.v).add T5_0.r.l.v) T1_6.r.l T2_10.l.r T3_7.l.r T4_8.l.l T5_0.r.l ([0, 735, 735, 735, 735, 735, 735, 735, 735, 735, 735, 735, 735, 735, 735, 735, 735, 735, 735, 735, 735, 735, 735, 735, 735, 735, 735, 735, 735, 735, 735, 735, 735] ++ tail) = some tail from by
      intro tail
      rfl) suffix1035
  | decide +kernel

theorem ok_root_7_8_0_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.l.l.v).add T5_0.r.r.v) T1_6.r.l T2_10.l.r T3_7.l.r T4_8.l.l T5_0.r.r suffix1035 = some suffix1068 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.l.l.v).add T5_0.r.r.v) T1_6.r.l T2_10.l.r T3_7.l.r T4_8.l.l T5_0.r.r ([0, 735, 507, 507, 507, 735, 507, 507, 507, 735, 735, 735, 507, 735, 507, 735, 507, 735, 735, 735, 507, 735, 507, 735, 507, 735, 735, 735, 735, 735, 735, 735, 507] ++ tail) = some tail from by
      intro tail
      rfl) suffix1068
  | decide +kernel

theorem ok_root_7_8_0_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.l.r.v).add T5_0.r.l.v) T1_6.r.l T2_10.l.r T3_7.l.r T4_8.l.r T5_0.r.l suffix1068 = some suffix1100 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.l.r.v).add T5_0.r.l.v) T1_6.r.l T2_10.l.r T3_7.l.r T4_8.l.r T5_0.r.l ([0, 735, 735, 735, 735, 735, 735, 735, 735, 735, 735, 735, 735, 735, 735, 735, 735, 735, 735, 735, 735, 735, 735, 735, 735, 735, 735, 735, 735, 735, 735, 735] ++ tail) = some tail from by
      intro tail
      rfl) suffix1100
  | decide +kernel

theorem ok_root_7_8_0_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.l.r.v).add T5_0.r.r.v) T1_6.r.l T2_10.l.r T3_7.l.r T4_8.l.r T5_0.r.r suffix1100 = some suffix1133 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.l.r.v).add T5_0.r.r.v) T1_6.r.l T2_10.l.r T3_7.l.r T4_8.l.r T5_0.r.r ([0, 507, 507, 507, 507, 507, 507, 507, 507, 735, 507, 735, 507, 735, 507, 735, 507, 735, 507, 735, 507, 735, 507, 735, 507, 735, 507, 735, 507, 735, 507, 735, 507] ++ tail) = some tail from by
      intro tail
      rfl) suffix1133
  | decide +kernel

theorem ok_root_7_8_0_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.l.l.v).add T5_0.r.l.v) T1_6.r.r T2_10.l.l T3_7.l.l T4_8.l.l T5_0.r.l suffix1133 = some suffix1134 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.l.l.v).add T5_0.r.l.v) T1_6.r.r T2_10.l.l T3_7.l.l T4_8.l.l T5_0.r.l ([3243283466252928010] ++ tail) = some tail from by
      intro tail
      rfl) suffix1134
  | decide +kernel

theorem ok_root_7_8_0_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.l.l.v).add T5_0.r.r.v) T1_6.r.r T2_10.l.l T3_7.l.l T4_8.l.l T5_0.r.r suffix1134 = some suffix1135 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.l.l.v).add T5_0.r.r.v) T1_6.r.r T2_10.l.l T3_7.l.l T4_8.l.l T5_0.r.r ([3464004077567115998] ++ tail) = some tail from by
      intro tail
      rfl) suffix1135
  | decide +kernel

theorem ok_root_7_8_0_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.l.r.v).add T5_0.r.l.v) T1_6.r.r T2_10.l.l T3_7.l.l T4_8.l.r T5_0.r.l suffix1135 = some suffix1136 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.l.r.v).add T5_0.r.l.v) T1_6.r.r T2_10.l.l T3_7.l.l T4_8.l.r T5_0.r.l ([2711463384253785098] ++ tail) = some tail from by
      intro tail
      rfl) suffix1136
  | decide +kernel

theorem ok_root_7_8_0_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.l.r.v).add T5_0.r.r.v) T1_6.r.r T2_10.l.l T3_7.l.l T4_8.l.r T5_0.r.r suffix1136 = some suffix1137 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.l.r.v).add T5_0.r.r.v) T1_6.r.r T2_10.l.l T3_7.l.l T4_8.l.r T5_0.r.r ([2936669977239536350] ++ tail) = some tail from by
      intro tail
      rfl) suffix1137
  | decide +kernel

theorem ok_root_7_8_0_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.l.l.v).add T5_0.r.l.v) T1_6.r.r T2_10.l.l T3_7.l.r T4_8.l.l T5_0.r.l suffix1137 = some suffix1138 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.l.l.v).add T5_0.r.l.v) T1_6.r.r T2_10.l.l T3_7.l.r T4_8.l.l T5_0.r.l ([2231041042656864782] ++ tail) = some tail from by
      intro tail
      rfl) suffix1138
  | decide +kernel

theorem ok_root_7_8_0_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.l.l.v).add T5_0.r.r.v) T1_6.r.r T2_10.l.l T3_7.l.r T4_8.l.l T5_0.r.r suffix1138 = some suffix1171 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.l.l.v).add T5_0.r.r.v) T1_6.r.r T2_10.l.l T3_7.l.r T4_8.l.l T5_0.r.r ([0, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 735, 523, 871, 871, 735, 735, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 523, 871, 871, 871, 871] ++ tail) = some tail from by
      intro tail
      rfl) suffix1171
  | decide +kernel

theorem ok_root_7_8_0_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.l.r.v).add T5_0.r.l.v) T1_6.r.r T2_10.l.l T3_7.l.r T4_8.l.r T5_0.r.l suffix1171 = some suffix1203 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.l.r.v).add T5_0.r.l.v) T1_6.r.r T2_10.l.l T3_7.l.r T4_8.l.r T5_0.r.l ([0, 871, 871, 871, 871, 871, 871, 871, 871, 871, 735, 2342089659857634078, 871, 871, 735, 871, 735, 871, 871, 2891554790358680574, 871, 871, 871, 871, 871, 871, 2846606772195042270, 871, 871, 871, 2747703107116393682, 871] ++ tail) = some tail from by
      intro tail
      rfl) suffix1203
  | decide +kernel

theorem ok_root_7_8_0_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.l.r.v).add T5_0.r.r.v) T1_6.r.r T2_10.l.l T3_7.l.r T4_8.l.r T5_0.r.r suffix1203 = some suffix1236 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.l.r.v).add T5_0.r.r.v) T1_6.r.r T2_10.l.l T3_7.l.r T4_8.l.r T5_0.r.r ([0, 871, 871, 871, 871, 871, 871, 871, 871, 735, 523, 735, 523, 735, 507, 735, 507, 871, 871, 871, 871, 871, 871, 871, 871, 871, 523, 871, 523, 871, 523, 871, 523] ++ tail) = some tail from by
      intro tail
      rfl) suffix1236
  | decide +kernel

theorem ok_root_7_8_0_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.l.l.v).add T5_0.r.l.v) T1_6.r.r T2_10.l.r T3_7.l.l T4_8.l.l T5_0.r.l suffix1236 = some suffix1237 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.l.l.v).add T5_0.r.l.v) T1_6.r.r T2_10.l.r T3_7.l.l T4_8.l.l T5_0.r.l ([3153475408035636174] ++ tail) = some tail from by
      intro tail
      rfl) suffix1237
  | decide +kernel

theorem ok_root_7_8_0_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.l.l.v).add T5_0.r.r.v) T1_6.r.r T2_10.l.r T3_7.l.l T4_8.l.l T5_0.r.r suffix1237 = some suffix1238 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.l.l.v).add T5_0.r.r.v) T1_6.r.r T2_10.l.r T3_7.l.l T4_8.l.l T5_0.r.r ([3414737229269009046] ++ tail) = some tail from by
      intro tail
      rfl) suffix1238
  | decide +kernel

theorem ok_root_7_8_0_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.l.r.v).add T5_0.r.l.v) T1_6.r.r T2_10.l.r T3_7.l.l T4_8.l.r T5_0.r.l suffix1238 = some suffix1239 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.l.r.v).add T5_0.r.l.v) T1_6.r.r T2_10.l.r T3_7.l.l T4_8.l.r T5_0.r.l ([2549615349954454470] ++ tail) = some tail from by
      intro tail
      rfl) suffix1239
  | decide +kernel

theorem ok_root_7_8_0_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.l.r.v).add T5_0.r.r.v) T1_6.r.r T2_10.l.r T3_7.l.l T4_8.l.r T5_0.r.r suffix1239 = some suffix1240 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.l.r.v).add T5_0.r.r.v) T1_6.r.r T2_10.l.r T3_7.l.l T4_8.l.r T5_0.r.r ([2810859553232020110] ++ tail) = some tail from by
      intro tail
      rfl) suffix1240
  | decide +kernel

theorem ok_root_7_8_0_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.l.l.v).add T5_0.r.l.v) T1_6.r.r T2_10.l.r T3_7.l.r T4_8.l.l T5_0.r.l suffix1240 = some suffix1264 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.l.l.v).add T5_0.r.l.v) T1_6.r.r T2_10.l.r T3_7.l.r T4_8.l.l T5_0.r.l ([0, 871, 871, 871, 735, 871, 735, 735, 735, 735, 735, 735, 735, 735, 735, 871, 9, 871, 871, 871, 871, 9, 9, 735] ++ tail) = some tail from by
      intro tail
      rfl) suffix1264
  | decide +kernel

theorem ok_root_7_8_0_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.l.l.v).add T5_0.r.r.v) T1_6.r.r T2_10.l.r T3_7.l.r T4_8.l.l T5_0.r.r suffix1264 = some suffix1297 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.l.l.v).add T5_0.r.r.v) T1_6.r.r T2_10.l.r T3_7.l.r T4_8.l.l T5_0.r.r ([0, 735, 871, 735, 523, 735, 735, 735, 735, 735, 735, 735, 523, 735, 735, 735, 735, 871, 871, 871, 523, 871, 871, 735, 523, 871, 871, 735, 523, 871, 871, 735, 523] ++ tail) = some tail from by
      intro tail
      rfl) suffix1297
  | decide +kernel

theorem ok_root_7_8_0_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.l.r.v).add T5_0.r.l.v) T1_6.r.r T2_10.l.r T3_7.l.r T4_8.l.r T5_0.r.l suffix1297 = some suffix1330 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.l.r.v).add T5_0.r.l.v) T1_6.r.r T2_10.l.r T3_7.l.r T4_8.l.r T5_0.r.l ([0, 735, 735, 2243098471935386358, 735, 735, 735, 735, 735, 735, 735, 735, 735, 735, 735, 735, 735, 9, 871, 2783653160204878782, 871, 3405703027554780498, 735, 2648729511380165818, 735, 9, 735, 9, 735, 9, 735, 2513727135804851354, 735] ++ tail) = some tail from by
      intro tail
      rfl) suffix1330
  | decide +kernel

theorem ok_root_7_8_0_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.l.r.v).add T5_0.r.r.v) T1_6.r.r T2_10.l.r T3_7.l.r T4_8.l.r T5_0.r.r suffix1330 = some suffix1363 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.l.r.v).add T5_0.r.r.v) T1_6.r.r T2_10.l.r T3_7.l.r T4_8.l.r T5_0.r.r ([0, 735, 523, 735, 523, 735, 507, 735, 507, 735, 523, 735, 523, 735, 523, 735, 523, 523, 523, 523, 523, 735, 523, 735, 523, 523, 523, 523, 523, 735, 523, 735, 523] ++ tail) = some tail from by
      intro tail
      rfl) suffix1363
  | decide +kernel

theorem ok_root_7_8_0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.l.v).add T3_7.l.v).add T4_8.l.v).add T5_0.r.v) T1_6.r T2_10.l T3_7.l T4_8.l T5_0.r suffix925 = some suffix1363 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_10.l T3_7.l T4_8.l T5_0.r suffix926 = some suffix1363
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1133)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix998)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix930)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix928)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix927)
            · exact ok_root_7_8_0_b17_b0
            · exact ok_root_7_8_0_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix929)
            · exact ok_root_7_8_0_b17_b2
            · exact ok_root_7_8_0_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix964)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix931)
            · exact ok_root_7_8_0_b17_b4
            · exact ok_root_7_8_0_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix965)
            · exact ok_root_7_8_0_b17_b6
            · exact ok_root_7_8_0_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1002)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1000)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix999)
            · exact ok_root_7_8_0_b17_b8
            · exact ok_root_7_8_0_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1001)
            · exact ok_root_7_8_0_b17_b10
            · exact ok_root_7_8_0_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1068)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1035)
            · exact ok_root_7_8_0_b17_b12
            · exact ok_root_7_8_0_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1100)
            · exact ok_root_7_8_0_b17_b14
            · exact ok_root_7_8_0_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1236)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1137)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1135)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1134)
            · exact ok_root_7_8_0_b17_b16
            · exact ok_root_7_8_0_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1136)
            · exact ok_root_7_8_0_b17_b18
            · exact ok_root_7_8_0_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1171)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1138)
            · exact ok_root_7_8_0_b17_b20
            · exact ok_root_7_8_0_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1203)
            · exact ok_root_7_8_0_b17_b22
            · exact ok_root_7_8_0_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1240)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1238)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1237)
            · exact ok_root_7_8_0_b17_b24
            · exact ok_root_7_8_0_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1239)
            · exact ok_root_7_8_0_b17_b26
            · exact ok_root_7_8_0_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1297)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1264)
            · exact ok_root_7_8_0_b17_b28
            · exact ok_root_7_8_0_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1330)
            · exact ok_root_7_8_0_b17_b30
            · exact ok_root_7_8_0_b17_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay06_10
