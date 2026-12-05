import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell02_11
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay02_11
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_2.v).add T2_11.v).add v.v) T1_2 T2_11 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix43 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([0, 0, 3100783527617108802, 0, 4274985861570895158, 4149021879274839222, 4518518255144410718, 4329508473516596702, 5, 3870519505373371502, 3762547922743335938, 0, 4607424980756643422, 4607548688389168518, 4536070412425412270, 4608181392508149350, 4607697289938222494, 4014001413796404366, 3960099410758605722, 4185375011265060238, 4193994753182260630, 4077447602293972110, 4608269139348364526, 0, 1218516532867374846, 5, 0, 4176509780849859966, 0, 4608313999170305446, 4607918003597327258, 21, 3996550488475573130, 4608529486978275946, 0, 1479178682454941694, 1043315711709027926, 5, 4609384746370479514, 4608799003718669378, 862757211146518526, 4608411936970982862, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix43
  | decide +kernel

noncomputable def run_root_1 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_2.v).add T2_11.v).add T3_1.v).add v.v) T1_2 T2_11 T3_1 v L5

theorem ok_root_1_0 : run_root_1 T4_0 suffix43 = some suffix44 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_0 ([762484167983644670] ++ tail) = some tail from by
      intro tail
      rfl) suffix44
  | decide +kernel

theorem ok_root_1_1 : run_root_1 T4_1 suffix44 = some suffix44 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix44
  | decide +kernel

theorem ok_root_1_2 : run_root_1 T4_2 suffix44 = some suffix44 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix44
  | decide +kernel

theorem ok_root_1_3 : run_root_1 T4_3 suffix44 = some suffix44 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix44
  | decide +kernel

theorem ok_root_1_4 : run_root_1 T4_4 suffix44 = some suffix46 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_4 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix46
  | decide +kernel

theorem ok_root_1_5 : run_root_1 T4_5 suffix46 = some suffix172 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_5 ([1415980922620091926, 0, 0, 4607223233048067598, 4607469961307250054, 4607829703406108398, 4284490627271368150, 4608076573193690798, 4237893659469373214, 3896776311477115974, 3896978947702791082, 3888023880903695686, 2613770502442881022, 3224583598778875894, 2014066821414252542, 0, 17, 4102785439810608158, 4382007478755090102, 4323461858697145970, 0, 4608154884444486426, 17, 3508310571862314118, 4282990517286870454, 4301348418288098374, 3913634419018029698, 3422742445909248818, 4283368092081331982, 3913633195329773006, 0, 4608634503366228866, 4608269405644954386, 4590699535839271690, 4608353251862239850, 4607988179709148098, 17, 4608137983672097570, 4607566280961522266, 4609029992205057166, 4608678054301301782, 4591103855080512542, 4608775120390167434, 4608467171193027926, 4607864587738881230, 4608625844187946174, 4608058470875692026, 5, 4608537763808066226, 5, 4599618808825518602, 4491259747516816178, 4607741949678664394, 4455371966957755018, 4607918176280435162, 4402066977183505362, 4608898051174603706, 4339096047709068114, 4581973536679140114, 4401627258565958798, 4608163715156655206, 4374755529138904026, 3337359436262940278, 0, 4607926658849626482, 17, 4608260171507497842, 4608361670015204002, 4607908697372203370, 4553144145065901010, 4607363631612197562, 17, 4608137516099664378, 4608243378327714058, 4454083142684973490, 4607267368912640138, 4608510946099665666, 4608066726566459914, 4608616842653882922, 4608190249683261674, 4607460028235389802, 4156827790375848346, 3454267819570514514, 4373000825900976194, 2864295688526990654, 17, 0, 4354986130106974046, 17, 4607346377809493750, 3805547752873733074, 17, 4571309215154445074, 3895620046655781186, 4166169326417616686, 3580367548678388830, 2198398000370778110, 0, 1119, 1119, 1119, 1119, 1119, 311, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1873504938070289582, 1900526467417491946, 0, 17, 3152525936207497754, 3314655780423690530, 17, 0, 3724482788026141154] ++ tail) = some tail from by
      intro tail
      rfl) suffix172
  | decide +kernel

theorem ok_root_1_6 : run_root_1 T4_6 suffix172 = some suffix367 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_6 ([6468146283417206, 1361990147150716798, 0, 0, 4608253044205919870, 4607470723924664134, 3861425345102093350, 3950719449941679638, 0, 4318958565303491490, 0, 21, 17, 4609039294567472182, 4608696195760946018, 21, 4608582133811125414, 4608049979268414378, 4608270224872577746, 0, 21, 21, 4607381554099911202, 4607663406727559394, 4607989573623651350, 4607549838271539338, 3931649271272000654, 0, 4607224828398955630, 3940656900082763938, 4319653508434369258, 0, 4527737380995603074, 4608441491831077306, 4608270199756561026, 4607742503268333938, 4528141747443735450, 4608872203637938914, 4608986857596926522, 4608775716794883094, 4607203448386526206, 4608934364020030322, 4608459426981345818, 4554688661869828434, 4608085611092547818, 5, 4519029038416665178, 4474098908615678370, 4347874982169156386, 0, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 1119, 711, 311, 1119, 311, 311, 711, 311, 311, 311, 311, 311, 311, 311, 4338991220056398458, 4608740988033235298, 0, 4608041312875747450, 17, 4608476371235617202, 4608041016573655066, 4608617439264463034, 21, 4607592737792612714, 4309950808731256674, 4607848219350431762, 4580167112782546298, 4608344846812624906, 4607478818549626682, 4608722747806439730, 4608313781398402962, 4608855028344789042, 4608459281862891058, 0, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 4608252342126122594, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 4607205959495841386, 4608164964724111170, 4607496668417393794, 4041448498930013834, 4608325414615286642, 0, 4607742682503380390, 4066756866029464346, 4490095634393479722, 4147821883444467770, 2558937389003447646, 0, 311, 311, 311, 311, 311, 1119, 311, 311, 1119, 1119, 311, 311, 311, 1119, 311, 311, 4410398512886324002, 4607391784321267938, 1909534100212377818, 0, 17, 3670440683071317818, 17, 0, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 3152526674858411546, 3778527297780811226, 3323663804295914530, 17, 2017620731963975042, 0, 0, 0, 3904627270855206858, 4607347795050070646, 4174843369213363706, 4499780631497990150, 3062454870639732506] ++ tail) = some tail from by
      intro tail
      rfl) suffix367
  | decide +kernel

theorem ok_root_1_7 : run_root_1 T4_7 suffix367 = some suffix370 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_7 ([0, 0, 3771019805573373958] ++ tail) = some tail from by
      intro tail
      rfl) suffix370
  | decide +kernel

theorem ok_root_1_8 : run_root_1 T4_8 suffix370 = some suffix373 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_8 ([4607348429346088418, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix373
  | decide +kernel

theorem ok_root_1_9 : run_root_1 T4_9 suffix373 = some suffix381 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_9 ([0, 0, 2603088137507154282, 17, 2143721087083785018, 17, 0, 1846483426004601666] ++ tail) = some tail from by
      intro tail
      rfl) suffix381
  | decide +kernel

theorem ok_root_1_10 : run_root_1 T4_10 suffix381 = some suffix385 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_10 ([0, 2179750265951571326, 0, 1630310914364345550] ++ tail) = some tail from by
      intro tail
      rfl) suffix385
  | decide +kernel

theorem ok_root_1_11 : run_root_1 T4_11 suffix385 = some suffix387 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_11 ([2361930237224164870, 1757318645966593790] ++ tail) = some tail from by
      intro tail
      rfl) suffix387
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix43 = some suffix387 := by
  have h12 : allH [] run_root_1 suffix387 = some suffix387 := rfl
  have h11 := prepend (f := run_root_1) ok_root_1_11 h12
  have h10 := prepend (f := run_root_1) ok_root_1_10 h11
  have h9 := prepend (f := run_root_1) ok_root_1_9 h10
  have h8 := prepend (f := run_root_1) ok_root_1_8 h9
  have h7 := prepend (f := run_root_1) ok_root_1_7 h8
  have h6 := prepend (f := run_root_1) ok_root_1_6 h7
  have h5 := prepend (f := run_root_1) ok_root_1_5 h6
  have h4 := prepend (f := run_root_1) ok_root_1_4 h5
  have h3 := prepend (f := run_root_1) ok_root_1_3 h4
  have h2 := prepend (f := run_root_1) ok_root_1_2 h3
  have h1 := prepend (f := run_root_1) ok_root_1_1 h2
  have h0 := prepend (f := run_root_1) ok_root_1_0 h1
  exact h0

theorem ok_root_2 : run_root T3_2 suffix387 = some suffix433 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([69404590869520382, 5949807895661926, 6652735212317838, 6441938209139674, 2044641672412801978, 851187565684911598, 0, 0, 0, 1468181224808820070, 0, 1675346588759141242, 4959694055608006, 950267083564224502, 1783767385582456830, 0, 0, 1900526866044209978, 17, 0, 0, 0, 0, 1612296481453984274, 1270023167153081234, 1963577165927410578, 0, 1414138063573822106, 986296330742500290, 833173926391409610, 4863764758518746, 4934090678713298, 17, 0, 0, 887217653572840934, 0, 409835947604847990, 112598338191002942, 5408924839701510, 5505621926202306, 1576267761064914078, 0, 1370716372640587774, 1082455480817508350, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix433
  | decide +kernel

noncomputable def run_root_3 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_2.v).add T2_11.v).add T3_3.v).add v.v) T1_2 T2_11 T3_3 v L5

theorem ok_root_3_0 : run_root_3 T4_0 suffix433 = some suffix435 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_0 ([6424174182730674, 232694938336501758] ++ tail) = some tail from by
      intro tail
      rfl) suffix435
  | decide +kernel

theorem ok_root_3_1 : run_root_3 T4_1 suffix435 = some suffix436 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_1 ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix436
  | decide +kernel

theorem ok_root_3_2 : run_root_3 T4_2 suffix436 = some suffix436 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix436
  | decide +kernel

theorem ok_root_3_3 : run_root_3 T4_3 suffix436 = some suffix437 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_3 ([4899405043709234] ++ tail) = some tail from by
      intro tail
      rfl) suffix437
  | decide +kernel

theorem ok_root_3_4 : run_root_3 T4_4 suffix437 = some suffix447 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_4 ([0, 2928931858301144134, 3590068200593669806, 2713040551230983294, 3509381639526719374, 0, 4066958124693593990, 3451095913143999798, 3432551337718456022, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix447
  | decide +kernel

theorem ok_root_3_5 : run_root_3 T4_5 suffix447 = some suffix680 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_5 ([0, 2585072279928638686, 2305849480787692638, 0, 2098683116731092542, 13, 2278905077317971966, 1576545751141003118, 2071660965109214958, 1693481106284081150, 1927546348137975454, 2089868362453503998, 1261408186614263702, 1837473776021827430, 1396393167555014654, 0, 2531028809748581886, 2395921061328309646, 17, 2675143538380336862, 2963374502724087286, 2476985571228642814, 2765216368119049558, 2449964248291954038, 2350892474385125374, 2702165213420392118, 2170740259931729654, 2522021584665390598, 2449964050857512518, 2296841895346236886, 2576065329823558990, 2585071580284800822, 2945360164419460678, 2350884816105803350, 2720180432033459614, 2017618375045033598, 2350885082309873086, 2161855750930714622, 2603086073249984270, 1945560287270539110, 2404928028797283926, 0, 17, 1351084835978514142, 1927546279376858590, 17, 1531228949813047078, 1657330310442020422, 1513215508795911510, 1130434954218950566, 0, 17, 17, 2323863493018398014, 2612094178264853710, 17, 17, 17, 17, 2026625505488268830, 2377906671358512494, 1918539440731540838, 17, 2170741294666272118, 17, 2170741148721302926, 2540036644415073550, 2026626209661447390, 2395921610882731150, 1891517834477800990, 2233791663704763766, 17, 1783431134317637254, 2242798725562502590, 1639316289721839046, 2107690959987559726, 0, 2215776290523188990, 1495454878773047294, 1990596317870387054, 0, 1639315383743983446, 2089675891647917638, 17, 1233991391687069678, 1837474321222536886, 1103387470477053702, 1702366650111667726, 0, 1909838838245453822, 1558259412531941342, 1094792850277044222, 0, 2188755538690960942, 2522022177286622614, 2476985240876421022, 2918338644048305814, 2197762471825444526, 2657130106045083118, 2242798725662985742, 1963803049300029438, 2485992547471757158, 1675344344113852382, 2251805701696794286, 2386930905031647230, 2918338747227889406, 2053647343979671326, 2603087005089603142, 2368899034578403278, 1423248421210107902, 2089676192521400086, 752309250409647486, 0, 2377907117976063310, 1981590016003575270, 2449964720645737814, 1792439097849908518, 2269820907274341574, 2089676510047317446, 1468179194887278334, 2062654800689434126, 1279028371206073910, 1882511047430753662, 1765417302709857862, 2341878432751799718, 2116698631688285446, 1103387676752490374, 1837474896739298934, 1594280765877341654, 1405849225083637758, 301747200753856454, 0, 2738194993533963366, 2495000828220050446, 0, 2972382234345032926, 2774223533022465358, 3215576554244005270, 2999403909468798238, 2927345757328490006, 2738194796191608214, 2972382225830493446, 0, 17, 2639115724497849574, 17, 2828267243804142774, 17, 2495000613798481142, 17, 2585072589157543206, 2828267157930020022, 2449964746281585854, 17, 2936353746123680798, 2152727187896093838, 0, 2413935202282237526, 0, 2413935434000969094, 17, 2269820280368664022, 2585072520438123822, 2143719705450122590, 2458971885398437086, 1, 1693359390685474390, 2116698047514488206, 0, 2251806585923357894, 0, 3260612653672111590, 3008411203271302494, 5, 2891317054882463334, 2675144478801554910, 2981389528231320902, 3035432929959738806, 2873302776740830926, 2603086987926519350, 2990396856427044254, 3342275967312731478, 0, 2810252939834088686, 3089476279889206430, 2639116257006349446, 2422943071350402366, 2495000673986522478, 2810252853968346350, 2332871241936309502, 2666137768888011934, 2792238661650562358, 2585073190385458366, 2377907186846215614, 2792238584383126838, 2170741767103892806, 2603087511619075286, 2963375653330304270, 1540237844950134142, 0, 2251805675935387326, 1, 2035632979846647598, 2531029342399364678, 0, 0, 2071661957002882614, 2476986206774381950, 1900525394392214966, 2332871181806791966, 1432150311960571774, 1, 1252006661739122398, 1828467731618123262, 1801446065385746078, 2332871130476555734, 1576266324434939422, 2134712918570503534, 932312403442429950, 1612294803768815374, 626006399660552086, 1387115088571035270, 0, 2774223971058527470, 2648123293069200550, 2242799120498093390, 2720180921659366718, 2558051446642732262, 1954568899107679678, 0, 2576066333918825894, 2332872489872501958, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix680
  | decide +kernel

theorem ok_root_3_6 : run_root_3 T4_6 suffix680 = some suffix716 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_6 ([0, 1702367130938927786, 0, 17, 17, 17, 17, 17, 1567259193422408782, 1468180499995577162, 4712897048235302, 0, 2504008199110142762, 0, 17, 17, 17, 1576266066552868302, 17, 2359893096648551394, 0, 2179748991977745550, 17, 1972583538051534022, 0, 1747403204546391358, 2188756131086175422, 1067359377547349582, 1666338368262196614, 1342079367074688406, 1945561897346026750, 21, 1148424557328059902, 0, 1756410695791570246, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix716
  | decide +kernel

theorem ok_root_3_7 : run_root_3 T4_7 suffix716 = some suffix717 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_7 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix717
  | decide +kernel

theorem ok_root_3_8 : run_root_3 T4_8 suffix717 = some suffix717 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix717
  | decide +kernel

theorem ok_root_3_9 : run_root_3 T4_9 suffix717 = some suffix719 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_9 ([4591085958442390, 175649067621092494] ++ tail) = some tail from by
      intro tail
      rfl) suffix719
  | decide +kernel

theorem ok_root_3_10 : run_root_3 T4_10 suffix719 = some suffix721 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_10 ([0, 5409328473894070] ++ tail) = some tail from by
      intro tail
      rfl) suffix721
  | decide +kernel

theorem ok_root_3_11 : run_root_3 T4_11 suffix721 = some suffix723 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_11 ([0, 78896033016057854] ++ tail) = some tail from by
      intro tail
      rfl) suffix723
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix433 = some suffix723 := by
  have h12 : allH [] run_root_3 suffix723 = some suffix723 := rfl
  have h11 := prepend (f := run_root_3) ok_root_3_11 h12
  have h10 := prepend (f := run_root_3) ok_root_3_10 h11
  have h9 := prepend (f := run_root_3) ok_root_3_9 h10
  have h8 := prepend (f := run_root_3) ok_root_3_8 h9
  have h7 := prepend (f := run_root_3) ok_root_3_7 h8
  have h6 := prepend (f := run_root_3) ok_root_3_6 h7
  have h5 := prepend (f := run_root_3) ok_root_3_5 h6
  have h4 := prepend (f := run_root_3) ok_root_3_4 h5
  have h3 := prepend (f := run_root_3) ok_root_3_3 h4
  have h2 := prepend (f := run_root_3) ok_root_3_2 h3
  have h1 := prepend (f := run_root_3) ok_root_3_1 h2
  have h0 := prepend (f := run_root_3) ok_root_3_0 h1
  exact h0

noncomputable def run_root_4 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_2.v).add T2_11.v).add T3_4.v).add v.v) T1_2 T2_11 T3_4 v L5

theorem ok_root_4_0 : run_root_4 T4_0 suffix723 = some suffix723 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix723
  | decide +kernel

theorem ok_root_4_1 : run_root_4 T4_1 suffix723 = some suffix723 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix723
  | decide +kernel

theorem ok_root_4_2 : run_root_4 T4_2 suffix723 = some suffix727 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_2 ([0, 21, 8309527319513786, 1026817362911947746] ++ tail) = some tail from by
      intro tail
      rfl) suffix727
  | decide +kernel

theorem ok_root_4_3 : run_root_4 T4_3 suffix727 = some suffix733 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_3 ([3075083341134584754, 0, 0, 7366176434360326, 279174805484792466, 2255349044133866098] ++ tail) = some tail from by
      intro tail
      rfl) suffix733
  | decide +kernel

theorem ok_root_4_4 : run_root_4 T4_4 suffix733 = some suffix795 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_4 ([0, 0, 13, 13, 13, 0, 3144546088599891638, 3117533287104597790, 3896076245061935102, 3235968280600087574, 4591253070465211934, 13, 3180390167866322942, 13, 13, 3461702415317437114, 13, 0, 2361645431028403478, 13, 13, 0, 3090538077820452750, 3671274886392716998, 3236109018247539734, 4123081646498913406, 2361469509251714550, 3063393523673661438, 13, 3344213001272159558, 3108627269099708414, 5, 3281356120921160718, 3798990050092391234, 2226405501046541894, 2973444891285626878, 2398641797713603482, 3362456098434563478, 2382399996023261162, 0, 3444572023821174986, 4611304355801651394, 3512469065985075242, 4395140786706978810, 13, 3620889871181334842, 0, 2260802740338466250, 0, 4302732784113294974, 0, 3888754917749299890, 5, 3699946248560712626, 3917205132600679130, 3461948706004320190, 3512803745552407694, 3227122702620752910, 2927347992352868978, 2684153475875006410, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix795
  | decide +kernel

noncomputable def run_root_4_5 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_11.v).add T3_4.v).add T4_5.v).add v.v) T1_2 T2_11 T3_4 T4_5 v

theorem ok_root_4_5_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_4.l.v).add T4_5.l.v).add T5_0.l.v) T1_2.l T2_11.l T3_4.l T4_5.l T5_0.l suffix796 = some suffix890 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_4.l.v).add T4_5.l.v).add T5_0.l.v) T1_2.l T2_11.l T3_4.l T4_5.l T5_0.l ([0, 2397164054711094646, 1793875218724088950, 2144333555330125382, 13, 13, 0, 607, 607, 607, 607, 607, 607, 607, 291, 607, 13, 607, 607, 607, 607, 607, 1847716104146414966, 13, 13, 2226097637724196254, 1505750395780975742, 0, 291, 291, 291, 291, 291, 291, 291, 291, 607, 291, 291, 291, 607, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 2398333934433200834, 1767953132021717394, 0, 291, 291, 291, 291, 13, 13, 291, 607, 607, 291, 607, 607, 291, 291, 291, 291, 13, 291, 291, 291, 13, 291, 291, 291, 13, 13, 291, 13, 1541568086609186198, 13, 1785835589077011138] ++ tail) = some tail from by
      intro tail
      rfl) suffix890
  | decide +kernel

theorem ok_root_4_5_0_b1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.r.l.v) T1_2.l.l T2_11.l.l T3_4.l.l T4_5.l.l T5_0.r.l suffix891 = some suffix892 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.r.l.v) T1_2.l.l T2_11.l.l T3_4.l.l T4_5.l.l T5_0.r.l ([3044692849621200894] ++ tail) = some tail from by
      intro tail
      rfl) suffix892
  | decide +kernel

theorem ok_root_4_5_0_b1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.r.r.v) T1_2.l.l T2_11.l.l T3_4.l.l T4_5.l.l T5_0.r.r suffix892 = some suffix893 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.r.r.v) T1_2.l.l T2_11.l.l T3_4.l.l T4_5.l.l T5_0.r.r ([3544338360699707222] ++ tail) = some tail from by
      intro tail
      rfl) suffix893
  | decide +kernel

theorem ok_root_4_5_0_b1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.r.l.v) T1_2.l.l T2_11.l.l T3_4.l.l T4_5.l.r T5_0.r.l suffix893 = some suffix926 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.r.l.v) T1_2.l.l T2_11.l.l T3_4.l.l T4_5.l.r T5_0.r.l ([0, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 291, 607, 291, 291, 291, 607, 291, 291, 607, 607, 607, 607, 607, 607, 607, 607] ++ tail) = some tail from by
      intro tail
      rfl) suffix926
  | decide +kernel

theorem ok_root_4_5_0_b1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.r.r.v) T1_2.l.l T2_11.l.l T3_4.l.l T4_5.l.r T5_0.r.r suffix926 = some suffix955 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.r.r.v) T1_2.l.l T2_11.l.l T3_4.l.l T4_5.l.r T5_0.r.r ([0, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607] ++ tail) = some tail from by
      intro tail
      rfl) suffix955
  | decide +kernel

theorem ok_root_4_5_0_b1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.r.l.v) T1_2.l.l T2_11.l.l T3_4.l.r T4_5.l.l T5_0.r.l suffix955 = some suffix956 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.r.l.v) T1_2.l.l T2_11.l.l T3_4.l.r T4_5.l.l T5_0.r.l ([3199490882870905934] ++ tail) = some tail from by
      intro tail
      rfl) suffix956
  | decide +kernel

theorem ok_root_4_5_0_b1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.r.r.v) T1_2.l.l T2_11.l.l T3_4.l.r T4_5.l.l T5_0.r.r suffix956 = some suffix957 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.r.r.v) T1_2.l.l T2_11.l.l T3_4.l.r T4_5.l.l T5_0.r.r ([4608414239437643470] ++ tail) = some tail from by
      intro tail
      rfl) suffix957
  | decide +kernel

theorem ok_root_4_5_0_b1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.r.l.v) T1_2.l.l T2_11.l.l T3_4.l.r T4_5.l.r T5_0.r.l suffix957 = some suffix988 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.r.l.v) T1_2.l.l T2_11.l.l T3_4.l.r T4_5.l.r T5_0.r.l ([0, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 291, 291, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607] ++ tail) = some tail from by
      intro tail
      rfl) suffix988
  | decide +kernel

theorem ok_root_4_5_0_b1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.r.r.v) T1_2.l.l T2_11.l.l T3_4.l.r T4_5.l.r T5_0.r.r suffix988 = some suffix1009 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.r.r.v) T1_2.l.l T2_11.l.l T3_4.l.r T4_5.l.r T5_0.r.r ([0, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607] ++ tail) = some tail from by
      intro tail
      rfl) suffix1009
  | decide +kernel

theorem ok_root_4_5_0_b1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.r.l.v) T1_2.l.l T2_11.l.r T3_4.l.l T4_5.l.l T5_0.r.l suffix1009 = some suffix1010 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.r.l.v) T1_2.l.l T2_11.l.r T3_4.l.l T4_5.l.l T5_0.r.l ([2451026930357628494] ++ tail) = some tail from by
      intro tail
      rfl) suffix1010
  | decide +kernel

theorem ok_root_4_5_0_b1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.r.r.v) T1_2.l.l T2_11.l.r T3_4.l.l T4_5.l.l T5_0.r.r suffix1010 = some suffix1011 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.r.r.v) T1_2.l.l T2_11.l.r T3_4.l.l T4_5.l.l T5_0.r.r ([3044719461062348798] ++ tail) = some tail from by
      intro tail
      rfl) suffix1011
  | decide +kernel

theorem ok_root_4_5_0_b1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.r.l.v) T1_2.l.l T2_11.l.r T3_4.l.l T4_5.l.r T5_0.r.l suffix1011 = some suffix1012 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.r.l.v) T1_2.l.l T2_11.l.r T3_4.l.l T4_5.l.r T5_0.r.l ([2225169650229194614] ++ tail) = some tail from by
      intro tail
      rfl) suffix1012
  | decide +kernel

theorem ok_root_4_5_0_b1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.r.r.v) T1_2.l.l T2_11.l.r T3_4.l.l T4_5.l.r T5_0.r.r suffix1012 = some suffix1013 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.r.r.v) T1_2.l.l T2_11.l.r T3_4.l.l T4_5.l.r T5_0.r.r ([2765215367534595902] ++ tail) = some tail from by
      intro tail
      rfl) suffix1013
  | decide +kernel

theorem ok_root_4_5_0_b1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.r.l.v) T1_2.l.l T2_11.l.r T3_4.l.r T4_5.l.l T5_0.r.l suffix1013 = some suffix1014 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.r.l.v) T1_2.l.l T2_11.l.r T3_4.l.r T4_5.l.l T5_0.r.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1014
  | decide +kernel

theorem ok_root_4_5_0_b1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.r.r.v) T1_2.l.l T2_11.l.r T3_4.l.r T4_5.l.l T5_0.r.r suffix1014 = some suffix1015 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.r.r.v) T1_2.l.l T2_11.l.r T3_4.l.r T4_5.l.l T5_0.r.r ([3307524497126280566] ++ tail) = some tail from by
      intro tail
      rfl) suffix1015
  | decide +kernel

theorem ok_root_4_5_0_b1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.r.l.v) T1_2.l.l T2_11.l.r T3_4.l.r T4_5.l.r T5_0.r.l suffix1015 = some suffix1031 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.r.l.v) T1_2.l.l T2_11.l.r T3_4.l.r T4_5.l.r T5_0.r.l ([0, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607] ++ tail) = some tail from by
      intro tail
      rfl) suffix1031
  | decide +kernel

theorem ok_root_4_5_0_b1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.r.r.v) T1_2.l.l T2_11.l.r T3_4.l.r T4_5.l.r T5_0.r.r suffix1031 = some suffix1050 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.r.r.v) T1_2.l.l T2_11.l.r T3_4.l.r T4_5.l.r T5_0.r.r ([0, 607, 607, 607, 607, 607, 419, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607] ++ tail) = some tail from by
      intro tail
      rfl) suffix1050
  | decide +kernel

theorem ok_root_4_5_0_b1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.r.l.v) T1_2.l.r T2_11.l.l T3_4.l.l T4_5.l.l T5_0.r.l suffix1050 = some suffix1051 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.r.l.v) T1_2.l.r T2_11.l.l T3_4.l.l T4_5.l.l T5_0.r.l ([2900709723300229118] ++ tail) = some tail from by
      intro tail
      rfl) suffix1051
  | decide +kernel

theorem ok_root_4_5_0_b1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.r.r.v) T1_2.l.r T2_11.l.l T3_4.l.l T4_5.l.l T5_0.r.r suffix1051 = some suffix1052 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.r.r.v) T1_2.l.r T2_11.l.l T3_4.l.l T4_5.l.l T5_0.r.r ([3571360057407168446] ++ tail) = some tail from by
      intro tail
      rfl) suffix1052
  | decide +kernel

theorem ok_root_4_5_0_b1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.r.l.v) T1_2.l.r T2_11.l.l T3_4.l.l T4_5.l.r T5_0.r.l suffix1052 = some suffix1085 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.r.l.v) T1_2.l.r T2_11.l.l T3_4.l.l T4_5.l.r T5_0.r.l ([0, 291, 291, 291, 291, 291, 291, 291, 291, 291, 607, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291] ++ tail) = some tail from by
      intro tail
      rfl) suffix1085
  | decide +kernel

theorem ok_root_4_5_0_b1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.r.r.v) T1_2.l.r T2_11.l.l T3_4.l.l T4_5.l.r T5_0.r.r suffix1085 = some suffix1118 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.r.r.v) T1_2.l.r T2_11.l.l T3_4.l.l T4_5.l.r T5_0.r.r ([0, 607, 607, 291, 379, 291, 419, 291, 607, 419, 419, 379, 379, 419, 419, 291, 419, 291, 419, 291, 291, 291, 419, 291, 291, 419, 419, 291, 379, 291, 419, 291, 291] ++ tail) = some tail from by
      intro tail
      rfl) suffix1118
  | decide +kernel

theorem ok_root_4_5_0_b1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.r.l.v) T1_2.l.r T2_11.l.l T3_4.l.r T4_5.l.l T5_0.r.l suffix1118 = some suffix1148 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.r.l.v) T1_2.l.r T2_11.l.l T3_4.l.r T4_5.l.l T5_0.r.l ([0, 13, 419, 607, 419, 13, 4610819814918736330, 13, 607, 419, 607, 419, 419, 607, 419, 13, 419, 291, 291, 13, 419, 3817667106101106734, 419, 419, 419, 419, 419, 419, 13, 419] ++ tail) = some tail from by
      intro tail
      rfl) suffix1148
  | decide +kernel

theorem ok_root_4_5_0_b1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.r.r.v) T1_2.l.r T2_11.l.l T3_4.l.r T4_5.l.l T5_0.r.r suffix1148 = some suffix1174 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.r.r.v) T1_2.l.r T2_11.l.l T3_4.l.r T4_5.l.l T5_0.r.r ([0, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419] ++ tail) = some tail from by
      intro tail
      rfl) suffix1174
  | decide +kernel

theorem ok_root_4_5_0_b1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.r.l.v) T1_2.l.r T2_11.l.l T3_4.l.r T4_5.l.r T5_0.r.l suffix1174 = some suffix1207 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.r.l.v) T1_2.l.r T2_11.l.l T3_4.l.r T4_5.l.r T5_0.r.l ([0, 291, 291, 291, 291, 291, 607, 291, 291, 291, 419, 291, 291, 607, 607, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291] ++ tail) = some tail from by
      intro tail
      rfl) suffix1207
  | decide +kernel

theorem ok_root_4_5_0_b1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.r.r.v) T1_2.l.r T2_11.l.l T3_4.l.r T4_5.l.r T5_0.r.r suffix1207 = some suffix1240 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.r.r.v) T1_2.l.r T2_11.l.l T3_4.l.r T4_5.l.r T5_0.r.r ([0, 419, 419, 291, 607, 607, 419, 291, 607, 419, 419, 291, 419, 419, 419, 607, 419, 291, 419, 291, 291, 291, 419, 291, 291, 291, 419, 291, 291, 419, 419, 291, 291] ++ tail) = some tail from by
      intro tail
      rfl) suffix1240
  | decide +kernel

theorem ok_root_4_5_0_b1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.r.l.v) T1_2.l.r T2_11.l.r T3_4.l.l T4_5.l.l T5_0.r.l suffix1240 = some suffix1241 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.r.l.v) T1_2.l.r T2_11.l.r T3_4.l.l T4_5.l.l T5_0.r.l ([2261919726607330958] ++ tail) = some tail from by
      intro tail
      rfl) suffix1241
  | decide +kernel

theorem ok_root_4_5_0_b1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.r.r.v) T1_2.l.r T2_11.l.r T3_4.l.l T4_5.l.l T5_0.r.r suffix1241 = some suffix1242 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.r.r.v) T1_2.l.r T2_11.l.r T3_4.l.l T4_5.l.l T5_0.r.r ([2900718759726821374] ++ tail) = some tail from by
      intro tail
      rfl) suffix1242
  | decide +kernel

theorem ok_root_4_5_0_b1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.r.l.v) T1_2.l.r T2_11.l.r T3_4.l.l T4_5.l.r T5_0.r.l suffix1242 = some suffix1275 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.r.l.v) T1_2.l.r T2_11.l.r T3_4.l.l T4_5.l.r T5_0.r.l ([0, 607, 607, 607, 607, 607, 419, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 419, 291, 291, 607, 419, 291, 291, 607, 607, 607, 607, 607, 419, 607, 607] ++ tail) = some tail from by
      intro tail
      rfl) suffix1275
  | decide +kernel

theorem ok_root_4_5_0_b1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.r.r.v) T1_2.l.r T2_11.l.r T3_4.l.l T4_5.l.r T5_0.r.r suffix1275 = some suffix1308 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.r.r.v) T1_2.l.r T2_11.l.r T3_4.l.l T4_5.l.r T5_0.r.r ([0, 419, 419, 607, 607, 419, 419, 419, 419, 607, 419, 607, 607, 419, 419, 607, 419, 419, 419, 419, 379, 419, 419, 291, 419, 419, 419, 607, 419, 419, 419, 419, 419] ++ tail) = some tail from by
      intro tail
      rfl) suffix1308
  | decide +kernel

theorem ok_root_4_5_0_b1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.r.l.v) T1_2.l.r T2_11.l.r T3_4.l.r T4_5.l.l T5_0.r.l suffix1308 = some suffix1319 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.r.l.v) T1_2.l.r T2_11.l.r T3_4.l.r T4_5.l.l T5_0.r.l ([0, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419] ++ tail) = some tail from by
      intro tail
      rfl) suffix1319
  | decide +kernel

theorem ok_root_4_5_0_b1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.r.r.v) T1_2.l.r T2_11.l.r T3_4.l.r T4_5.l.l T5_0.r.r suffix1319 = some suffix1337 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.r.r.v) T1_2.l.r T2_11.l.r T3_4.l.r T4_5.l.l T5_0.r.r ([0, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419] ++ tail) = some tail from by
      intro tail
      rfl) suffix1337
  | decide +kernel

theorem ok_root_4_5_0_b1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.r.l.v) T1_2.l.r T2_11.l.r T3_4.l.r T4_5.l.r T5_0.r.l suffix1337 = some suffix1367 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.r.l.v) T1_2.l.r T2_11.l.r T3_4.l.r T4_5.l.r T5_0.r.l ([0, 607, 419, 607, 607, 607, 419, 607, 607, 419, 607, 607, 607, 607, 607, 607, 419, 291, 291, 607, 419, 291, 291, 607, 419, 607, 419, 419, 607, 419] ++ tail) = some tail from by
      intro tail
      rfl) suffix1367
  | decide +kernel

theorem ok_root_4_5_0_b1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.r.r.v) T1_2.l.r T2_11.l.r T3_4.l.r T4_5.l.r T5_0.r.r suffix1367 = some suffix1400 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.r.r.v) T1_2.l.r T2_11.l.r T3_4.l.r T4_5.l.r T5_0.r.r ([0, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 291, 419, 419, 419, 291, 419, 419, 419, 419, 419, 419, 419, 419, 419] ++ tail) = some tail from by
      intro tail
      rfl) suffix1400
  | decide +kernel

theorem ok_root_4_5_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_4.l.v).add T4_5.l.v).add T5_0.r.v) T1_2.l T2_11.l T3_4.l T4_5.l T5_0.r suffix890 = some suffix1400 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.l T2_11.l T3_4.l T4_5.l T5_0.r suffix891 = some suffix1400
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1050)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1009)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix955)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix893)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix892)
            · exact ok_root_4_5_0_b1_b0
            · exact ok_root_4_5_0_b1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix926)
            · exact ok_root_4_5_0_b1_b2
            · exact ok_root_4_5_0_b1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix957)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix956)
            · exact ok_root_4_5_0_b1_b4
            · exact ok_root_4_5_0_b1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix988)
            · exact ok_root_4_5_0_b1_b6
            · exact ok_root_4_5_0_b1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1013)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1011)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1010)
            · exact ok_root_4_5_0_b1_b8
            · exact ok_root_4_5_0_b1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1012)
            · exact ok_root_4_5_0_b1_b10
            · exact ok_root_4_5_0_b1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1015)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1014)
            · exact ok_root_4_5_0_b1_b12
            · exact ok_root_4_5_0_b1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1031)
            · exact ok_root_4_5_0_b1_b14
            · exact ok_root_4_5_0_b1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1240)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1118)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1052)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1051)
            · exact ok_root_4_5_0_b1_b16
            · exact ok_root_4_5_0_b1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1085)
            · exact ok_root_4_5_0_b1_b18
            · exact ok_root_4_5_0_b1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1174)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1148)
            · exact ok_root_4_5_0_b1_b20
            · exact ok_root_4_5_0_b1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1207)
            · exact ok_root_4_5_0_b1_b22
            · exact ok_root_4_5_0_b1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1308)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1242)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1241)
            · exact ok_root_4_5_0_b1_b24
            · exact ok_root_4_5_0_b1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1275)
            · exact ok_root_4_5_0_b1_b26
            · exact ok_root_4_5_0_b1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1337)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1319)
            · exact ok_root_4_5_0_b1_b28
            · exact ok_root_4_5_0_b1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1367)
            · exact ok_root_4_5_0_b1_b30
            · exact ok_root_4_5_0_b1_b31

theorem ok_root_4_5_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_4.l.v).add T4_5.r.v).add T5_0.l.v) T1_2.l T2_11.l T3_4.l T4_5.r T5_0.l suffix1400 = some suffix1522 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_4.l.v).add T4_5.r.v).add T5_0.l.v) T1_2.l T2_11.l T3_4.l T4_5.r T5_0.l ([0, 1360962306958343374, 1819459025317334558, 1666337423756119102, 1668557281022171370, 0, 1181790289446624010, 607, 978873219727219490, 1439, 1439, 1439, 607, 607, 607, 1218725083397199978, 1042257865860569826, 291, 807859579206318826, 291, 1264183291993372490, 607, 1201018797150959306, 1439, 607, 607, 763034689022450474, 607, 13, 607, 607, 0, 1439, 1439, 771043532256017614, 5, 573408584721758954, 1439, 599194744345353302, 1439, 1218506040140625346, 564036279071489158, 302458133773548734, 1061108253326309250, 5, 1450805601086934598, 1031346639907036750, 1713417355334556314, 1181587979391441354, 897267467325603022, 0, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 644230740618145710, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 1139416276203932774, 1272495600612055130, 0, 291, 291, 291, 291, 291, 291, 1115538459642033786, 291, 291, 291, 591977068044819218, 291, 13, 291, 944322337249949610, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 2018862901854466550, 978068377844113006, 500265094714056158, 1308330883475249714, 736154155105646786] ++ tail) = some tail from by
      intro tail
      rfl) suffix1522
  | decide +kernel

theorem ok_root_4_5_0_b3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.l.l T2_11.l.l T3_4.l.l T4_5.r.l T5_0.r.l suffix1523 = some suffix1556 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.l.l T2_11.l.l T3_4.l.l T4_5.r.l T5_0.r.l ([0, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 291, 291, 291, 291, 291, 291, 291, 291, 607, 379, 607, 379, 291, 607, 607, 379] ++ tail) = some tail from by
      intro tail
      rfl) suffix1556
  | decide +kernel

theorem ok_root_4_5_0_b3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.l.l T2_11.l.l T3_4.l.l T4_5.r.l T5_0.r.r suffix1556 = some suffix1588 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.l.l T2_11.l.l T3_4.l.l T4_5.r.l T5_0.r.r ([0, 607, 607, 379, 607, 607, 607, 607, 607, 607, 379, 379, 607, 607, 607, 607, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379] ++ tail) = some tail from by
      intro tail
      rfl) suffix1588
  | decide +kernel

theorem ok_root_4_5_0_b3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.l.l T2_11.l.l T3_4.l.l T4_5.r.r T5_0.r.l suffix1588 = some suffix1614 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.l.l T2_11.l.l T3_4.l.l T4_5.r.r T5_0.r.l ([0, 17, 1439, 1439, 17, 607, 607, 607, 607, 17, 17, 17, 379, 17, 1439, 379, 17, 17, 607, 379, 17, 379, 607, 379, 17, 379] ++ tail) = some tail from by
      intro tail
      rfl) suffix1614
  | decide +kernel

theorem ok_root_4_5_0_b3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.l.l T2_11.l.l T3_4.l.l T4_5.r.r T5_0.r.r suffix1614 = some suffix1628 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.l.l T2_11.l.l T3_4.l.l T4_5.r.r T5_0.r.r ([0, 17, 607, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379] ++ tail) = some tail from by
      intro tail
      rfl) suffix1628
  | decide +kernel

theorem ok_root_4_5_0_b3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.l.l T2_11.l.l T3_4.l.r T4_5.r.l T5_0.r.l suffix1628 = some suffix1661 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.l.l T2_11.l.l T3_4.l.r T4_5.r.l T5_0.r.l ([0, 607, 607, 607, 607, 607, 607, 1439, 607, 607, 607, 607, 607, 607, 607, 607, 607, 291, 291, 291, 291, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607] ++ tail) = some tail from by
      intro tail
      rfl) suffix1661
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay02_11
