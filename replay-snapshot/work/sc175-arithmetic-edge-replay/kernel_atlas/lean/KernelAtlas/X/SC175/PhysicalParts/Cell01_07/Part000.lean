import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell01_07
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay01_07
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_1.v).add T2_7.v).add v.v) T1_1 T2_7 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix7 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([6995431029485190, 881637677832915042, 7433754534898306, 7127235728967962, 7109291020699970, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix7
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix7 = some suffix26 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([1, 1, 1096893366882278998, 1191574409110887926, 0, 0, 0, 0, 21, 21, 0, 3517503216712256926, 0, 8299756009929522, 8027793924324258, 8264176517271062, 0, 7751266213067926, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix26
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix26 = some suffix88 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([3414465413682409310, 3544587009896918718, 2344328976207453326, 0, 1570551212038859958, 1633764334274800610, 720272481749036310, 0, 1417024779434389502, 1462526710143881214, 2442958603345260542, 2767945762881482054, 720000746751102974, 3137029826269768458, 0, 3672509581467683498, 3924482462483286946, 4419993952216684522, 0, 4553144239203633618, 0, 0, 3377705994135464122, 0, 4455847969937167326, 4249193238709587974, 3788727042049053858, 0, 4419493099581251622, 3298898008814288902, 3071981723603173406, 0, 0, 2307869493829050374, 21, 0, 0, 8072049242167954, 7984534426565410, 7857488291765382, 2874864835217755262, 0, 0, 8396667425504050, 8142323128007650, 791925455701502786, 8484190092742078, 8546363863407354, 8318476333800478, 792101377369156282, 8783316789738886, 8010811422067490, 8282829249596494, 8134136643357530, 8485181860908062, 0, 7949358086634766, 7948645365026790, 9, 260431939070214006, 8002040804847014, 8336385986342318] ++ tail) = some tail from by
      intro tail
      rfl) suffix88
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix88 = some suffix229 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([0, 3536481062284889018, 3573398819661945794, 0, 882604377954282466, 0, 2093395771934019182, 1026711730252304070, 3442871069430198270, 13, 0, 3592027138959611626, 3289844350713416514, 4086340689816794914, 4582025996479616674, 4064577905846125154, 4112670475113359698, 0, 0, 4075815975539352818, 4427456256368362946, 4535966281390055430, 3868597898852066954, 0, 4607330041033847574, 4239288966766034950, 4301112358138413062, 3224584371706783682, 3526326332794594698, 4580168777539474958, 0, 4112056497266270526, 3725212465113452566, 0, 1, 3978703886027194374, 1, 1, 4571547852531064958, 3360857027624050694, 3762549314507300870, 1, 4427045576090436038, 3535982773056233566, 3960347109854167046, 3163587452022095878, 2974348143684812806, 3517317583469364062, 3670439266878943558, 0, 4048743061044036454, 3625650085195227430, 4176088900648591366, 3352421908370620422, 3527666366711431174, 3180950630708678662, 3008411263276820162, 0, 3305649302865684330, 4093780144195138062, 2855896133621186718, 3188555626462054338, 2774223954299340458, 3769520618409804858, 3062507502490395062, 2891318360075061458, 2350886001358039074, 2485993982018433222, 2882310439183222498, 2909331736509720074, 0, 17, 2819259924627154690, 3562354790503073138, 3098483385159951246, 17, 3404728597277886010, 3089476065419658434, 17, 2476986704874121314, 17, 2765216909303739286, 2981390009094001310, 0, 0, 3407029118273691654, 3473181308859236582, 3431751383922230054, 0, 0, 1, 1, 0, 3627837269284487174, 1, 1, 2839513159636508678, 0, 3528204469795201030, 1, 3806944033357905926, 2830101795679313926, 1, 1, 3242600002812569002, 2269821912641651694, 3216946720597836078, 2163420294451789830, 2028294065215410182, 2217999810767380486, 0, 4157604842977140742, 3081854765528449030, 3474636279472136198, 1, 4481090028807348286, 3378524950128074758, 3708550858395385862, 3028752845469622278, 3170542039210624722, 2513016000117908882, 3432613727270675006, 2478052298437017606, 17, 2657130973260850826, 3652674382475248430, 2900502395537666054, 2441908237758861318, 2496818427238363142, 2199817938657284102, 2820333803215589382, 0, 2163260758341234694, 0, 170141564615453658, 0, 53546223314156114, 0, 8828306081315834, 0, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix229
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix229 = some suffix269 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([9, 4031921087660288210, 0, 4508111471893332870, 0, 4039012632717186838, 3128305799311398970, 3573105906265519682, 3834718557607962042, 3323662516167009602, 3787972279588717586, 0, 3598417930241929222, 3342459964105379846, 2828267458248181250, 2846281607922463930, 2891317861785130018, 0, 0, 0, 3190213585816080390, 3001361133839929350, 2963375979368870622, 2873374055425986566, 2847518698690351110, 2541695591570124806, 2963375430011793998, 2856437246154403846, 3017674107433472006, 1, 0, 2639978025017118726, 2388898324933849094, 5, 2847099996585005062, 0, 0, 3960857142896133898, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix269
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix269 = some suffix284 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([4141801538096783766, 4591000803915563014, 0, 4030729585432388126, 0, 0, 0, 0, 0, 0, 2920850845563416582, 3236173359527260166, 0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix284
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix284 = some suffix310 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([0, 0, 3491577190676619270, 0, 0, 0, 0, 3308925080568999942, 0, 0, 0, 3101847433180594182, 3237012716555067398, 3381497039299129350, 3092897606040092678, 3030198822622105606, 1, 2939419140000321542, 2660310398413180934, 0, 0, 1, 2570796631363420166, 0, 4177249116044902406, 3771362664197390342] ++ tail) = some tail from by
      intro tail
      rfl) suffix310
  | decide +kernel

noncomputable def run_root_7 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_1.v).add T2_7.v).add T3_7.v).add v.v) T1_1 T2_7 T3_7 v L5

theorem ok_root_7_0 : run_root_7 T4_0 suffix310 = some suffix310 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix310
  | decide +kernel

theorem ok_root_7_1 : run_root_7 T4_1 suffix310 = some suffix310 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix310
  | decide +kernel

theorem ok_root_7_2 : run_root_7 T4_2 suffix310 = some suffix310 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix310
  | decide +kernel

theorem ok_root_7_3 : run_root_7 T4_3 suffix310 = some suffix310 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix310
  | decide +kernel

theorem ok_root_7_4 : run_root_7 T4_4 suffix310 = some suffix310 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix310
  | decide +kernel

theorem ok_root_7_5 : run_root_7 T4_5 suffix310 = some suffix310 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix310
  | decide +kernel

theorem ok_root_7_6 : run_root_7 T4_6 suffix310 = some suffix310 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix310
  | decide +kernel

theorem ok_root_7_7 : run_root_7 T4_7 suffix310 = some suffix310 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix310
  | decide +kernel

theorem ok_root_7_8 : run_root_7 T4_8 suffix310 = some suffix313 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_8 ([0, 0, 3556226669338882054] ++ tail) = some tail from by
      intro tail
      rfl) suffix313
  | decide +kernel

theorem ok_root_7_9 : run_root_7 T4_9 suffix313 = some suffix519 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_9 ([0, 1, 3236647619110223878, 1, 3825193611460644870, 3519696839578959878, 0, 3209955247727513606, 2984872178160259078, 3218895253049806854, 0, 2895671032104144902, 3120851313860087814, 3255897094610087942, 1, 2939924339781652486, 0, 2967869294499967190, 2994889857471205734, 2796451343197712390, 2724102701125201974, 0, 1, 1, 1, 2742592062963126278, 1, 2580401045644988422, 1, 3021701830799245318, 2904520348486500358, 3165500351334612998, 3084751710396297222, 1, 0, 139, 2400415836385055030, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 1, 1, 139, 1, 139, 139, 139, 139, 139, 1, 1, 1, 2795923638404214790, 2642818955062915078, 0, 2598573884990599310, 2427437168041963582, 2427436193269346694, 2193249167457792318, 2850775798828560518, 2535523429775888918, 2697653480410353710, 2319350725181231558, 2796731748912402726, 2328286400576746382, 0, 2202257212313121238, 1203, 2157221241859559846, 1905019396510364262, 1203, 1203, 139, 1589722854021133150, 1203, 1203, 139, 1203, 139, 1203, 139, 139, 2166228518390182238, 1932041080127812110, 1, 1877997910423712230, 1896012029877891566, 1203, 139, 1544625456928518902, 1203, 1203, 2328358379752550654, 2076156542980723126, 1203, 1203, 139, 1203, 2013087332286067502, 2670315463899426822, 5, 2517131590014078982, 2130199858726596638, 2526058903028707334, 2057578494879068854, 2282864712330440710, 1742414628090016334, 4257441005738913974, 3271689214272845402, 0, 2579854507332481646, 2372979195643933014, 3529618299160702982, 3273118578844160390, 4275465373746470918, 0, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 2693895854996064858, 3224722958357030874, 2459787839436425802, 2749439788430913742, 1, 2443635080413671430, 2008611064256563690, 0, 1940044293376513370, 2507106420126176754, 2101615328004323354, 0, 139, 139, 139, 139, 1203, 139, 139, 139, 1203, 139, 139, 1562199750525056034, 139, 139, 1203, 139, 139, 139, 1203, 139, 139, 1813508097289222106, 2253198400066423530, 2001040801566558994, 13, 2137072774517093562, 1677819566605940610, 1777066459785065478, 1272680455652505378, 1846480459890260970, 1459311741219724274, 1171819918702034054, 3019824123933323270, 3001879793336176646, 2347684497454678022, 0, 2264208508502945798, 2057139837378105350, 1507770587794108854, 3350684439829893422, 3008550849690465290, 3009185139025088518, 0, 1793841240958039170, 1433958080017593262, 961273122047129250, 0, 2300939193120969734, 2245369876618230002, 1588259348822356598, 1140488750443264218] ++ tail) = some tail from by
      intro tail
      rfl) suffix519
  | decide +kernel

theorem ok_root_7_10 : run_root_7 T4_10 suffix519 = some suffix627 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_10 ([0, 3290479700620886022, 0, 0, 1, 1, 1, 0, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 2589171412038942726, 1, 0, 1941047708802207998, 2517448000212807686, 2049134816497570174, 2337207352843988998, 1769911717161677118, 0, 139, 1841969010375848510, 139, 139, 139, 139, 151, 139, 151, 139, 139, 139, 139, 1, 139, 1472550322302874334, 139, 2013106156854595982, 139, 151, 139, 139, 139, 139, 1625786689559458550, 2031120246784897094, 1220471656921682630, 1, 1832909610113822726, 2021620913005998086, 1355131594695766558, 1778400291095818246, 954328970621350382, 494636905144037454, 0, 3402158781887344658, 0, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 0, 139, 2135581443150948946, 2119622489963835398, 1639351156745349578, 0, 1867995495674885306, 1417279291229034434, 1417855435565462534, 953505286884882354, 1658767230121282386, 1406935086618713010, 1271484050714921882, 1335916195613766518, 808915444911044338, 872239145819304670, 322606056351987418, 1094784329071172530, 608861169473027342, 0, 1, 610240244016476182, 2505727818305982470, 0, 1015422579483079438, 502099680373503578, 0, 702390411175392338, 1200745869787470218, 6176243963107682] ++ tail) = some tail from by
      intro tail
      rfl) suffix627
  | decide +kernel

theorem ok_root_7_11 : run_root_7 T4_11 suffix627 = some suffix628 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_11 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix628
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix310 = some suffix628 := by
  have h12 : allH [] run_root_7 suffix628 = some suffix628 := rfl
  have h11 := prepend (f := run_root_7) ok_root_7_11 h12
  have h10 := prepend (f := run_root_7) ok_root_7_10 h11
  have h9 := prepend (f := run_root_7) ok_root_7_9 h10
  have h8 := prepend (f := run_root_7) ok_root_7_8 h9
  have h7 := prepend (f := run_root_7) ok_root_7_7 h8
  have h6 := prepend (f := run_root_7) ok_root_7_6 h7
  have h5 := prepend (f := run_root_7) ok_root_7_5 h6
  have h4 := prepend (f := run_root_7) ok_root_7_4 h5
  have h3 := prepend (f := run_root_7) ok_root_7_3 h4
  have h2 := prepend (f := run_root_7) ok_root_7_2 h3
  have h1 := prepend (f := run_root_7) ok_root_7_1 h2
  have h0 := prepend (f := run_root_7) ok_root_7_0 h1
  exact h0

theorem ok_root_8 : run_root T3_8 suffix628 = some suffix654 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([0, 0, 3307339780259440874, 4076615289740421010, 3986314599428736586, 4535966281390055430, 4130360780298715254, 4228885894753158154, 3967676451158020926, 3716327319308105586, 4156828215294042830, 0, 3323662163719530482, 0, 3053445563483253330, 2666768704199158698, 2540036558416259378, 2215776998891547314, 0, 4410024207701147654, 0, 0, 2846323961483299458, 2108304758604950678, 1630309219333352322, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix654
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix654 = some suffix693 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([3450808456227596666, 3905249805825190298, 3571817660890916210, 3949662129780770714, 3715617229000433870, 3859590983140746490, 3598383604979834894, 3778526610130019770, 3643418784807085162, 3188556209802806314, 0, 0, 0, 3253782796218425350, 3942347886835974806, 3244711597739935906, 0, 4086209407304331270, 4139428970527454094, 4093779020522935674, 3643418362713905170, 0, 3379997539098820614, 3924500870438793222, 3398231221928239110, 4463645610510577670, 3636210308792041478, 4400022331976078426, 4491079290031656966, 0, 3951558069743779846, 4130962578230314218, 3509526774727748026, 0, 0, 3850582842655578098, 4355451438520087762, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix693
  | decide +kernel

noncomputable def run_root_10 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_1.v).add T2_7.v).add T3_10.v).add v.v) T1_1 T2_7 T3_10 v L5

theorem ok_root_10_0 : run_root_10 T4_0 suffix693 = some suffix693 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix693
  | decide +kernel

theorem ok_root_10_1 : run_root_10 T4_1 suffix693 = some suffix693 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix693
  | decide +kernel

theorem ok_root_10_2 : run_root_10 T4_2 suffix693 = some suffix693 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix693
  | decide +kernel

theorem ok_root_10_3 : run_root_10 T4_3 suffix693 = some suffix694 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_3 ([3490295994336061162] ++ tail) = some tail from by
      intro tail
      rfl) suffix694
  | decide +kernel

theorem ok_root_10_4 : run_root_10 T4_4 suffix694 = some suffix695 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_4 ([3490296646919799826] ++ tail) = some tail from by
      intro tail
      rfl) suffix695
  | decide +kernel

theorem ok_root_10_5 : run_root_10 T4_5 suffix695 = some suffix698 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_5 ([3571362170063536486, 3234146751260966918, 3499303931356939594] ++ tail) = some tail from by
      intro tail
      rfl) suffix698
  | decide +kernel

theorem ok_root_10_6 : run_root_10 T4_6 suffix698 = some suffix701 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_6 ([3224585139697353834, 3342110597417902086, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix701
  | decide +kernel

theorem ok_root_10_7 : run_root_10 T4_7 suffix701 = some suffix704 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_7 ([2945362297061287634, 3171440131817866150, 3163527711635832838] ++ tail) = some tail from by
      intro tail
      rfl) suffix704
  | decide +kernel

theorem ok_root_10_8 : run_root_10 T4_8 suffix704 = some suffix725 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_8 ([2749336689346045802, 0, 3118350727411520586, 3118737610712612870, 2641356212182771130, 2695716634859454510, 3536266885721776942, 2964965041983743186, 2533322959924846598, 13, 0, 2875824169938141190, 2614782968272527366, 3343302227042426886, 2911291283699458462, 2838917030573293582, 0, 3754402596157420174, 3254457669117937802, 2659824188157512122, 1173011789397625990] ++ tail) = some tail from by
      intro tail
      rfl) suffix725
  | decide +kernel

noncomputable def run_root_10_9 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_7.v).add T3_10.v).add T4_9.v).add v.v) T1_1 T2_7 T3_10 T4_9 v

theorem ok_root_10_9_0 : run_root_10_9 T5_0 suffix725 = some suffix725 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_9 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix725
  | decide +kernel

theorem ok_root_10_9_1 : run_root_10_9 T5_1 suffix725 = some suffix726 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_9 T5_1 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix726
  | decide +kernel

theorem ok_root_10_9_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.l.v).add T3_10.l.v).add T4_9.l.v).add T5_2.l.v) T1_1.l T2_7.l T3_10.l T4_9.l T5_2.l suffix727 = some suffix729 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.l.v).add T3_10.l.v).add T4_9.l.v).add T5_2.l.v) T1_1.l T2_7.l T3_10.l T4_9.l T5_2.l ([0, 2559020357679110314] ++ tail) = some tail from by
      intro tail
      rfl) suffix729
  | decide +kernel

theorem ok_root_10_9_2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.l.v).add T3_10.l.v).add T4_9.l.v).add T5_2.r.v) T1_1.l T2_7.l T3_10.l T4_9.l T5_2.r suffix729 = some suffix821 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.l.v).add T3_10.l.v).add T4_9.l.v).add T5_2.r.v) T1_1.l T2_7.l T3_10.l T4_9.l T5_2.r ([0, 4149664576276631558, 1, 4158380980656140710, 3519740630629855238, 3037444470706769926, 2677824038673809414, 2676664297156456478, 0, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 4445868773173359730, 4212582909744984070, 4346560436552857130, 4446444059459842318, 3378649213250532810, 3298477078649651206, 0, 1015, 1015, 1015, 1015, 759, 759, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 0, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 2290365169351999494, 2947222765107396614, 2990794768834254234, 2811736759085236230] ++ tail) = some tail from by
      intro tail
      rfl) suffix821
  | decide +kernel

theorem ok_root_10_9_2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.l.v).add T3_10.l.v).add T4_9.r.v).add T5_2.l.v) T1_1.l T2_7.l T3_10.l T4_9.r T5_2.l suffix821 = some suffix822 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.l.v).add T3_10.l.v).add T4_9.r.v).add T5_2.l.v) T1_1.l T2_7.l T3_10.l T4_9.r T5_2.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix822
  | decide +kernel

theorem ok_root_10_9_2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.l.v).add T3_10.l.v).add T4_9.r.v).add T5_2.r.v) T1_1.l T2_7.l T3_10.l T4_9.r T5_2.r suffix822 = some suffix996 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.l.v).add T3_10.l.v).add T4_9.r.v).add T5_2.r.v) T1_1.l T2_7.l T3_10.l T4_9.r T5_2.r ([0, 3950915849967104982, 0, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 319, 3879552079164862606, 0, 759, 759, 759, 759, 759, 759, 759, 759, 0, 1015, 1015, 759, 1015, 759, 1015, 759, 759, 759, 1015, 759, 319, 759, 759, 759, 759, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 759, 1015, 76675068477831266, 0, 1015, 759, 759, 759, 319, 319, 759, 319, 759, 319, 759, 4220168972550535114, 0, 1015, 1015, 319, 1015, 1015, 1015, 319, 1015, 319, 1015, 1015, 1015, 319, 1015, 1015, 1015, 1015, 0, 319, 319, 319, 319, 319, 319, 319, 1015, 0, 759, 759, 759, 759, 759, 759, 759, 759, 759, 759, 759, 759, 1015, 759, 0, 759, 1015, 759, 319, 759, 759, 759, 319, 759, 1015, 759, 319, 759, 759, 759, 319, 1015, 1015, 1015, 1015, 1015, 1015, 759, 759, 1015, 1015, 1015, 1015, 1015, 1015, 759, 759, 0, 759, 759, 759, 759, 759, 759, 0, 319, 319, 319, 319, 759, 319, 759, 319, 319, 319, 319, 319, 759, 319, 319, 319, 1015, 759, 759, 759, 759, 319, 319, 759, 759, 759, 319, 1848906960496746502, 2378736229860692078, 1513288638110380846] ++ tail) = some tail from by
      intro tail
      rfl) suffix996
  | decide +kernel

theorem ok_root_10_9_2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.l.v).add T3_10.r.v).add T4_9.l.v).add T5_2.l.v) T1_1.l T2_7.l T3_10.r T4_9.l T5_2.l suffix996 = some suffix997 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.l.v).add T3_10.r.v).add T4_9.l.v).add T5_2.l.v) T1_1.l T2_7.l T3_10.r T4_9.l T5_2.l ([893168475964954478] ++ tail) = some tail from by
      intro tail
      rfl) suffix997
  | decide +kernel

theorem ok_root_10_9_2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.l.v).add T3_10.r.v).add T4_9.l.v).add T5_2.r.v) T1_1.l T2_7.l T3_10.r T4_9.l T5_2.r suffix997 = some suffix1076 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.l.v).add T3_10.r.v).add T4_9.l.v).add T5_2.r.v) T1_1.l T2_7.l T3_10.r T4_9.l T5_2.r ([0, 1704678426706773146, 1687306109659627526, 565043420339094462, 0, 602444410018288094, 1, 359170865315615510, 602857363167113222, 430960178184893826, 1, 250772212641715786, 152190000703255430, 1015, 1015, 1015, 1015, 628749125454534498, 512165709158692002, 466593150623660034, 340976146760463738, 404140890883384006, 1, 908042671188313194, 1015, 1015, 1015, 13, 521146520151258162, 466584354564282250, 358964156999382282, 1106280219512382438, 610426863169759306, 610822688051684730, 2118288312138631138, 2010800056392508414, 1429118822017836594, 0, 1015, 1015, 759, 1015, 13, 727881093948897002, 1015, 1015, 1015, 1015, 1015, 1015, 13, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 13, 13, 1015, 1015, 1015, 1015, 1015, 1015, 13, 1015, 1015, 1015, 13, 1042288641752697386, 970626872605034442, 1, 1164668685237649694, 1983716886161859302, 1658798005318510594, 1569262575317533810, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1076
  | decide +kernel

theorem ok_root_10_9_2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.l.v).add T3_10.r.v).add T4_9.r.v).add T5_2.l.v) T1_1.l T2_7.l T3_10.r T4_9.r T5_2.l suffix1076 = some suffix1077 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.l.v).add T3_10.r.v).add T4_9.r.v).add T5_2.l.v) T1_1.l T2_7.l T3_10.r T4_9.r T5_2.l ([140952989868862138] ++ tail) = some tail from by
      intro tail
      rfl) suffix1077
  | decide +kernel

theorem ok_root_10_9_2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.l.v).add T3_10.r.v).add T4_9.r.v).add T5_2.r.v) T1_1.l T2_7.l T3_10.r T4_9.r T5_2.r suffix1077 = some suffix1237 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.l.v).add T3_10.r.v).add T4_9.r.v).add T5_2.r.v) T1_1.l T2_7.l T3_10.r T4_9.r T5_2.r ([0, 0, 759, 759, 759, 759, 759, 759, 759, 759, 759, 0, 759, 1015, 759, 759, 759, 7995621986849922, 759, 759, 759, 759, 759, 759, 759, 759, 759, 759, 169883341541061606, 107505736993230854, 8259316235415982, 7951667283260466, 1015, 1015, 759, 759, 295429976588466202, 1015, 759, 759, 0, 759, 0, 759, 759, 759, 759, 759, 759, 759, 759, 759, 759, 759, 759, 759, 51945325322381714, 70346752536889098, 21, 0, 759, 759, 759, 759, 759, 759, 759, 759, 759, 759, 759, 759, 759, 759, 759, 759, 0, 759, 759, 759, 759, 759, 759, 759, 759, 759, 759, 759, 759, 759, 759, 759, 759, 759, 1015, 759, 759, 759, 1015, 759, 759, 759, 1015, 759, 759, 759, 1015, 759, 759, 5250367356844642, 0, 759, 319, 759, 319, 759, 759, 759, 759, 759, 319, 759, 319, 759, 759, 759, 759, 759, 759, 759, 759, 759, 759, 759, 759, 759, 759, 759, 759, 759, 759, 759, 546866294789917498, 493210127983225106, 15423946917981238, 6803750539721282, 547578779558109966, 7041142555723066, 142316385678403090, 1149759306374130026, 582107841775297350, 0, 759, 759, 759, 759, 759, 759, 547174158733445106, 51751811695200546] ++ tail) = some tail from by
      intro tail
      rfl) suffix1237
  | decide +kernel

theorem ok_root_10_9_2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.r.v).add T3_10.l.v).add T4_9.l.v).add T5_2.l.v) T1_1.l T2_7.r T3_10.l T4_9.l T5_2.l suffix1237 = some suffix1238 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.r.v).add T3_10.l.v).add T4_9.l.v).add T5_2.l.v) T1_1.l T2_7.r T3_10.l T4_9.l T5_2.l ([3260807972211824906] ++ tail) = some tail from by
      intro tail
      rfl) suffix1238
  | decide +kernel

theorem ok_root_10_9_2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.r.v).add T3_10.l.v).add T4_9.l.v).add T5_2.r.v) T1_1.l T2_7.r T3_10.l T4_9.l T5_2.r suffix1238 = some suffix1275 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.r.v).add T3_10.l.v).add T4_9.l.v).add T5_2.r.v) T1_1.l T2_7.r T3_10.l T4_9.l T5_2.r ([0, 4607646559255835714, 4607399779184408066, 3360159542249744802, 3823846350495225130, 3305729241319004954, 0, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 3305650119917603594, 3414265075663315918, 3323665308919616906, 3170542285992167874] ++ tail) = some tail from by
      intro tail
      rfl) suffix1275
  | decide +kernel

theorem ok_root_10_9_2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.r.v).add T3_10.l.v).add T4_9.r.v).add T5_2.l.v) T1_1.l T2_7.r T3_10.l T4_9.r T5_2.l suffix1275 = some suffix1275 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.r.v).add T3_10.l.v).add T4_9.r.v).add T5_2.l.v) T1_1.l T2_7.r T3_10.l T4_9.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1275
  | decide +kernel

theorem ok_root_10_9_2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.r.v).add T3_10.l.v).add T4_9.r.v).add T5_2.r.v) T1_1.l T2_7.r T3_10.l T4_9.r T5_2.r suffix1275 = some suffix1346 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.r.v).add T3_10.l.v).add T4_9.r.v).add T5_2.r.v) T1_1.l T2_7.r T3_10.l T4_9.r T5_2.r ([0, 17, 4463073072894662570, 4093777637619243298, 3008412222380526614, 0, 1015, 1015, 759, 319, 759, 1015, 759, 319, 1015, 1015, 1015, 1015, 1015, 1015, 759, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 759, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 2684152749090491590, 0, 759, 319, 319, 319, 759, 319, 759, 319, 1015, 319, 319, 759, 319, 759, 319, 1015, 1015, 319, 759, 759, 759, 319, 1015, 759, 1015, 759, 17, 3062455435457563610, 2819260789681581182, 2882312030540171210, 2476987652237953410, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1346
  | decide +kernel

theorem ok_root_10_9_2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.r.v).add T3_10.r.v).add T4_9.l.v).add T5_2.l.v) T1_1.l T2_7.r T3_10.r T4_9.l T5_2.l suffix1346 = some suffix1347 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.r.v).add T3_10.r.v).add T4_9.l.v).add T5_2.l.v) T1_1.l T2_7.r T3_10.r T4_9.l T5_2.l ([2577250440855644538] ++ tail) = some tail from by
      intro tail
      rfl) suffix1347
  | decide +kernel

theorem ok_root_10_9_2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.r.v).add T3_10.r.v).add T4_9.l.v).add T5_2.r.v) T1_1.l T2_7.r T3_10.r T4_9.l T5_2.r suffix1347 = some suffix1390 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.r.v).add T3_10.r.v).add T4_9.l.v).add T5_2.r.v) T1_1.l T2_7.r T3_10.r T4_9.l T5_2.r ([0, 13, 2307263575042598842, 2171456296067443718, 0, 1015, 1015, 1015, 1015, 13, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 13, 1015, 1015, 1015, 1015, 1015, 1015, 13, 1015, 1015, 1015, 1015, 1015, 1015, 13, 1015, 1015, 13, 13, 1343906671710374386, 2342461140939598818, 13, 13, 1973812484982613970, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1390
  | decide +kernel

theorem ok_root_10_9_2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.r.v).add T3_10.r.v).add T4_9.r.v).add T5_2.l.v) T1_1.l T2_7.r T3_10.r T4_9.r T5_2.l suffix1390 = some suffix1390 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.r.v).add T3_10.r.v).add T4_9.r.v).add T5_2.l.v) T1_1.l T2_7.r T3_10.r T4_9.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1390
  | decide +kernel

theorem ok_root_10_9_2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.r.v).add T3_10.r.v).add T4_9.r.v).add T5_2.r.v) T1_1.l T2_7.r T3_10.r T4_9.r T5_2.r suffix1390 = some suffix1475 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.r.v).add T3_10.r.v).add T4_9.r.v).add T5_2.r.v) T1_1.l T2_7.r T3_10.r T4_9.r T5_2.r ([0, 1747933213459819870, 0, 759, 759, 759, 759, 759, 759, 759, 759, 1015, 1015, 759, 759, 1015, 1015, 759, 759, 1015, 1015, 759, 759, 1015, 1015, 759, 759, 1015, 1015, 759, 1015, 1015, 1015, 759, 759, 1225304550854848214, 0, 759, 319, 759, 319, 759, 759, 759, 759, 759, 759, 759, 319, 759, 759, 759, 759, 759, 759, 759, 759, 759, 759, 759, 759, 759, 759, 759, 759, 759, 759, 759, 759, 1059757682335394998, 934043921490742018, 591356933162012046, 483657570759736322, 2018017250025090350, 1612482177643679374, 1352368513029942414, 978534559862828382, 1468868367152743934, 540440628924504014, 978983160816953834, 537604009315535586, 2035978872157014978, 1666481392866651374, 13, 1032450212093054054] ++ tail) = some tail from by
      intro tail
      rfl) suffix1475
  | decide +kernel

theorem ok_root_10_9_2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_10.l.v).add T4_9.l.v).add T5_2.l.v) T1_1.r T2_7.l T3_10.l T4_9.l T5_2.l suffix1475 = some suffix1475 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_10.l.v).add T4_9.l.v).add T5_2.l.v) T1_1.r T2_7.l T3_10.l T4_9.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1475
  | decide +kernel

theorem ok_root_10_9_2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_10.l.v).add T4_9.l.v).add T5_2.r.v) T1_1.r T2_7.l T3_10.l T4_9.l T5_2.r suffix1475 = some suffix1476 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_10.l.v).add T4_9.l.v).add T5_2.r.v) T1_1.r T2_7.l T3_10.l T4_9.l T5_2.r ([2487609579184857094] ++ tail) = some tail from by
      intro tail
      rfl) suffix1476
  | decide +kernel

theorem ok_root_10_9_2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_10.l.v).add T4_9.r.v).add T5_2.l.v) T1_1.r T2_7.l T3_10.l T4_9.r T5_2.l suffix1476 = some suffix1476 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_10.l.v).add T4_9.r.v).add T5_2.l.v) T1_1.r T2_7.l T3_10.l T4_9.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1476
  | decide +kernel

theorem ok_root_10_9_2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_10.l.v).add T4_9.r.v).add T5_2.r.v) T1_1.r T2_7.l T3_10.l T4_9.r T5_2.r suffix1476 = some suffix1477 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_10.l.v).add T4_9.r.v).add T5_2.r.v) T1_1.r T2_7.l T3_10.l T4_9.r T5_2.r ([1613097905725219214] ++ tail) = some tail from by
      intro tail
      rfl) suffix1477
  | decide +kernel

theorem ok_root_10_9_2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_10.r.v).add T4_9.l.v).add T5_2.l.v) T1_1.r T2_7.l T3_10.r T4_9.l T5_2.l suffix1477 = some suffix1477 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_10.r.v).add T4_9.l.v).add T5_2.l.v) T1_1.r T2_7.l T3_10.r T4_9.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1477
  | decide +kernel

theorem ok_root_10_9_2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_10.r.v).add T4_9.l.v).add T5_2.r.v) T1_1.r T2_7.l T3_10.r T4_9.l T5_2.r suffix1477 = some suffix1478 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_10.r.v).add T4_9.l.v).add T5_2.r.v) T1_1.r T2_7.l T3_10.r T4_9.l T5_2.r ([1713351375089754590] ++ tail) = some tail from by
      intro tail
      rfl) suffix1478
  | decide +kernel

theorem ok_root_10_9_2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_10.r.v).add T4_9.r.v).add T5_2.l.v) T1_1.r T2_7.l T3_10.r T4_9.r T5_2.l suffix1478 = some suffix1478 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_10.r.v).add T4_9.r.v).add T5_2.l.v) T1_1.r T2_7.l T3_10.r T4_9.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1478
  | decide +kernel

theorem ok_root_10_9_2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_10.r.v).add T4_9.r.v).add T5_2.r.v) T1_1.r T2_7.l T3_10.r T4_9.r T5_2.r suffix1478 = some suffix1479 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_10.r.v).add T4_9.r.v).add T5_2.r.v) T1_1.r T2_7.l T3_10.r T4_9.r T5_2.r ([546584820904559858] ++ tail) = some tail from by
      intro tail
      rfl) suffix1479
  | decide +kernel

theorem ok_root_10_9_2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_10.l.v).add T4_9.l.v).add T5_2.l.v) T1_1.r T2_7.r T3_10.l T4_9.l T5_2.l suffix1479 = some suffix1479 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_10.l.v).add T4_9.l.v).add T5_2.l.v) T1_1.r T2_7.r T3_10.l T4_9.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1479
  | decide +kernel

theorem ok_root_10_9_2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_10.l.v).add T4_9.l.v).add T5_2.r.v) T1_1.r T2_7.r T3_10.l T4_9.l T5_2.r suffix1479 = some suffix1480 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_10.l.v).add T4_9.l.v).add T5_2.r.v) T1_1.r T2_7.r T3_10.l T4_9.l T5_2.r ([2936707594102498286] ++ tail) = some tail from by
      intro tail
      rfl) suffix1480
  | decide +kernel

theorem ok_root_10_9_2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_10.l.v).add T4_9.r.v).add T5_2.l.v) T1_1.r T2_7.r T3_10.l T4_9.r T5_2.l suffix1480 = some suffix1480 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_10.l.v).add T4_9.r.v).add T5_2.l.v) T1_1.r T2_7.r T3_10.l T4_9.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1480
  | decide +kernel

theorem ok_root_10_9_2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_10.l.v).add T4_9.r.v).add T5_2.r.v) T1_1.r T2_7.r T3_10.l T4_9.r T5_2.r suffix1480 = some suffix1481 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_10.l.v).add T4_9.r.v).add T5_2.r.v) T1_1.r T2_7.r T3_10.l T4_9.r T5_2.r ([2458973700924999330] ++ tail) = some tail from by
      intro tail
      rfl) suffix1481
  | decide +kernel

theorem ok_root_10_9_2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_10.r.v).add T4_9.l.v).add T5_2.l.v) T1_1.r T2_7.r T3_10.r T4_9.l T5_2.l suffix1481 = some suffix1481 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_10.r.v).add T4_9.l.v).add T5_2.l.v) T1_1.r T2_7.r T3_10.r T4_9.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1481
  | decide +kernel

theorem ok_root_10_9_2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_10.r.v).add T4_9.l.v).add T5_2.r.v) T1_1.r T2_7.r T3_10.r T4_9.l T5_2.r suffix1481 = some suffix1482 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_10.r.v).add T4_9.l.v).add T5_2.r.v) T1_1.r T2_7.r T3_10.r T4_9.l T5_2.r ([2333920135290946898] ++ tail) = some tail from by
      intro tail
      rfl) suffix1482
  | decide +kernel

theorem ok_root_10_9_2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_10.r.v).add T4_9.r.v).add T5_2.l.v) T1_1.r T2_7.r T3_10.r T4_9.r T5_2.l suffix1482 = some suffix1482 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_10.r.v).add T4_9.r.v).add T5_2.l.v) T1_1.r T2_7.r T3_10.r T4_9.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1482
  | decide +kernel

theorem ok_root_10_9_2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_10.r.v).add T4_9.r.v).add T5_2.r.v) T1_1.r T2_7.r T3_10.r T4_9.r T5_2.r suffix1482 = some suffix1483 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_10.r.v).add T4_9.r.v).add T5_2.r.v) T1_1.r T2_7.r T3_10.r T4_9.r T5_2.r ([923752492355323638] ++ tail) = some tail from by
      intro tail
      rfl) suffix1483
  | decide +kernel

theorem ok_root_10_9_2 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_7.v).add T3_10.v).add T4_9.v).add T5_2.v) T1_1 T2_7 T3_10 T4_9 T5_2 suffix726 = some suffix1483 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_1 T2_7 T3_10 T4_9 T5_2 suffix727 = some suffix1483
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1475)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1237)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix996)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix821)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix729)
            · exact ok_root_10_9_2_b0
            · exact ok_root_10_9_2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix822)
            · exact ok_root_10_9_2_b2
            · exact ok_root_10_9_2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1076)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix997)
            · exact ok_root_10_9_2_b4
            · exact ok_root_10_9_2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1077)
            · exact ok_root_10_9_2_b6
            · exact ok_root_10_9_2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1346)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1275)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1238)
            · exact ok_root_10_9_2_b8
            · exact ok_root_10_9_2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1275)
            · exact ok_root_10_9_2_b10
            · exact ok_root_10_9_2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1390)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1347)
            · exact ok_root_10_9_2_b12
            · exact ok_root_10_9_2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1390)
            · exact ok_root_10_9_2_b14
            · exact ok_root_10_9_2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1479)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1477)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1476)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1475)
            · exact ok_root_10_9_2_b16
            · exact ok_root_10_9_2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1476)
            · exact ok_root_10_9_2_b18
            · exact ok_root_10_9_2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1478)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1477)
            · exact ok_root_10_9_2_b20
            · exact ok_root_10_9_2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1478)
            · exact ok_root_10_9_2_b22
            · exact ok_root_10_9_2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1481)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1480)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1479)
            · exact ok_root_10_9_2_b24
            · exact ok_root_10_9_2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1480)
            · exact ok_root_10_9_2_b26
            · exact ok_root_10_9_2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1482)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1481)
            · exact ok_root_10_9_2_b28
            · exact ok_root_10_9_2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1482)
            · exact ok_root_10_9_2_b30
            · exact ok_root_10_9_2_b31

theorem ok_root_10_9_3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.l.v).add T3_10.l.v).add T4_9.l.v).add T5_3.l.v) T1_1.l T2_7.l T3_10.l T4_9.l T5_3.l suffix1484 = some suffix1530 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.l.v).add T3_10.l.v).add T4_9.l.v).add T5_3.l.v) T1_1.l T2_7.l T3_10.l T4_9.l T5_3.l ([0, 1, 1, 2425894718155227142, 1, 1, 3627739009292374022, 1, 2812826448768073734, 1, 0, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 2569957129698017286, 1, 1, 1, 2542425925197594630, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1530
  | decide +kernel

theorem ok_root_10_9_3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.l.v).add T3_10.l.v).add T4_9.l.v).add T5_3.r.v) T1_1.l T2_7.l T3_10.l T4_9.l T5_3.r suffix1530 = some suffix1531 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.l.v).add T3_10.l.v).add T4_9.l.v).add T5_3.r.v) T1_1.l T2_7.l T3_10.l T4_9.l T5_3.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1531
  | decide +kernel

theorem ok_root_10_9_3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.l.v).add T3_10.l.v).add T4_9.r.v).add T5_3.l.v) T1_1.l T2_7.l T3_10.l T4_9.r T5_3.l suffix1531 = some suffix1771 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.l.v).add T3_10.l.v).add T4_9.r.v).add T5_3.l.v) T1_1.l T2_7.l T3_10.l T4_9.r T5_3.l ([0, 3182339820192964614, 1, 3272376057439842310, 0, 1015, 1015, 1, 1015, 1, 1015, 1, 1015, 1015, 319, 319, 1015, 1015, 319, 319, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 2272983188284465158, 0, 319, 1525970565231919110, 1724120015203631110, 319, 319, 319, 319, 319, 319, 319, 319, 1015, 1015, 1015, 2047899809609736198, 0, 1015, 1015, 319, 319, 319, 319, 319, 319, 1015, 1015, 319, 319, 319, 319, 319, 319, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 319, 3299380582390095878, 0, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 3425436837692428294, 0, 319, 319, 319, 319, 1015, 1015, 319, 319, 319, 319, 319, 319, 1015, 319, 319, 319, 1015, 1015, 1015, 319, 1015, 1015, 1015, 1015, 1015, 1015, 319, 319, 1015, 1015, 1015, 319, 0, 1015, 319, 319, 1015, 1, 319, 319, 319, 1015, 319, 319, 1015, 1015, 319, 319, 1015, 1015, 1015, 1015, 1015, 319, 1015, 1015, 1015, 319, 1015, 0, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 0, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 2056476669939744774, 1642163105387675654, 3406799002735357958, 1, 3546102255792345094, 0, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 2290575838076338182, 0, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 319, 2020351030304276486] ++ tail) = some tail from by
      intro tail
      rfl) suffix1771
  | decide +kernel

theorem ok_root_10_9_3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.l.v).add T3_10.l.v).add T4_9.r.v).add T5_3.r.v) T1_1.l T2_7.l T3_10.l T4_9.r T5_3.r suffix1771 = some suffix1778 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.l.v).add T3_10.l.v).add T4_9.r.v).add T5_3.r.v) T1_1.l T2_7.l T3_10.l T4_9.r T5_3.r ([0, 1, 3092505051817361414, 2408073567714443270, 2246040558019534854, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1778
  | decide +kernel

theorem ok_root_10_9_3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.l.v).add T3_10.r.v).add T4_9.l.v).add T5_3.l.v) T1_1.l T2_7.l T3_10.r T4_9.l T5_3.l suffix1778 = some suffix1827 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.l.v).add T3_10.r.v).add T4_9.l.v).add T5_3.l.v) T1_1.l T2_7.l T3_10.r T4_9.l T5_3.l ([0, 1, 1507425355325505542, 1, 692336082738319958, 1975413272024121350, 1, 0, 1015, 1015, 1015, 1015, 602316866652206130, 1, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 719392864786060362, 1015, 1015, 1015, 1015, 1015, 1, 1, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1, 1015, 1015, 1768572578287607814, 1380947020424844198, 971066677918504218, 1034556877927133766, 1, 1, 1542847908802003062, 1, 1024995524271522822, 1106464938375655734] ++ tail) = some tail from by
      intro tail
      rfl) suffix1827
  | decide +kernel

theorem ok_root_10_9_3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.l.v).add T3_10.r.v).add T4_9.l.v).add T5_3.r.v) T1_1.l T2_7.l T3_10.r T4_9.l T5_3.r suffix1827 = some suffix1828 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.l.v).add T3_10.r.v).add T4_9.l.v).add T5_3.r.v) T1_1.l T2_7.l T3_10.r T4_9.l T5_3.r ([2335656386053562374] ++ tail) = some tail from by
      intro tail
      rfl) suffix1828
  | decide +kernel

theorem ok_root_10_9_3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.l.v).add T3_10.r.v).add T4_9.r.v).add T5_3.l.v) T1_1.l T2_7.l T3_10.r T4_9.r T5_3.l suffix1828 = some suffix2003 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.l.v).add T3_10.r.v).add T4_9.r.v).add T5_3.l.v) T1_1.l T2_7.l T3_10.r T4_9.r T5_3.l ([0, 719467288470986758, 1399518915206717446, 7867761347846670, 728702679707164678, 160849754233500698, 305417941645021406, 7542331071649322, 7986654556541774, 0, 1015, 1015, 319, 319, 1015, 1015, 759, 1015, 1015, 1015, 319, 319, 1015, 1015, 759, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 759, 1015, 1015, 1015, 759, 1015, 1015, 1015, 759, 1015, 0, 1015, 1, 319, 1, 1015, 1, 1015, 342105947692650518, 1015, 1015, 319, 319, 1015, 278941641643921622, 1015, 1015, 1015, 1015, 1015, 1015, 1, 1015, 1, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 0, 319, 319, 319, 319, 759, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 759, 319, 319, 319, 759, 1015, 759, 759, 319, 319, 319, 319, 759, 759, 759, 319, 0, 319, 319, 319, 319, 319, 197964379927638206, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 1015, 319, 319, 1015, 179914848585773150, 319, 17767704174088454, 319, 319, 319, 319, 319, 1015, 319, 319, 502648336391313042, 575145735621120990, 7217193218095106, 97720194805650802, 863296637707468806, 1, 7656955704533270, 259779412412629838, 21, 875391488328065030, 1318045730561425414, 0, 1015, 1015, 1015, 1015, 1015, 1015, 759, 1015, 1015, 1015, 759, 319, 759, 1015, 759, 1015, 1015, 1015, 494001778028740622, 574582785144014202, 665059398460953302, 106164443616843490, 205639460036777066] ++ tail) = some tail from by
      intro tail
      rfl) suffix2003
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay01_07
