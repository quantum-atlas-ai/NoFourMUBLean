import MUB6Joint.FirstArithmetic.Parts.Slab08_04.Part000

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab08_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_1_9_3 : run_root_1_9 T5_3 suffix597 = some suffix701 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_9 T5_3 ([0, 8396265330300426, 1723614548581474310, 0, 1, 5, 8687288304173710, 7802914932168330, 0, 1, 1220472883278848110, 8441633195716654, 1, 1650897788133724166, 1, 0, 5, 925140054806886210, 1739624011450545530, 5, 5, 2982102525307515606, 2757326563576902126, 6335303622072482, 672685311270289438, 0, 6854668364465738, 6018875568748826, 0, 21, 21, 1142624912781107206, 762396962777592662, 21, 1793161287970795526, 1, 2702625246241206278, 21, 21, 709233377627439998, 824994358526469930, 21, 1369102514572768538, 2334064912266780678, 2179750738995000346, 2260815540357731554, 996104756440609350, 0, 21, 5, 92273823067403226, 21, 1450510086995704298, 5, 1873812525829584522, 2467980427164276034, 2467980710388700602, 5, 21, 21, 21, 21, 21, 21, 1576267675476801650, 21, 2116699896788997978, 2206772026565670706, 2053649312633182442, 5, 1270120439280039346, 2594081330089594902, 0, 3260613485175444446, 2540037544972072610, 2819261005110269426, 2648124124428752794, 5, 21, 21, 698295435624277682, 21, 0, 21, 21, 21, 21, 1927548849903278194, 21, 1891519889357003146, 21, 21, 21, 21, 21, 21, 21, 21, 2413937301461394858, 576630223122949394, 2359894113785108210, 869423424751899478, 0, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix701
  | decide +kernel

theorem ok_root_1_9_4 : run_root_1_9 T5_4 suffix701 = some suffix702 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_9 T5_4 ([1469769426591379462] ++ tail) = some tail from by
      intro tail
      rfl) suffix702
  | decide +kernel

theorem ok_root_1_9_5 : run_root_1_9 T5_5 suffix702 = some suffix702 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_9 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix702
  | decide +kernel

theorem ok_root_1_9_6 : run_root_1_9 T5_6 suffix702 = some suffix702 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_9 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix702
  | decide +kernel

theorem ok_root_1_9_7 : run_root_1_9 T5_7 suffix702 = some suffix702 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_9 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix702
  | decide +kernel

theorem ok_root_1_9_8 : run_root_1_9 T5_8 suffix702 = some suffix702 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_9 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix702
  | decide +kernel

theorem ok_root_1_9_9 : run_root_1_9 T5_9 suffix702 = some suffix702 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_9 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix702
  | decide +kernel

theorem ok_root_1_9_10 : run_root_1_9 T5_10 suffix702 = some suffix702 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_9 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix702
  | decide +kernel

theorem ok_root_1_9_11 : run_root_1_9 T5_11 suffix702 = some suffix702 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_9 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix702
  | decide +kernel

theorem ok_root_1_9 : run_root_1 T4_9 suffix9 = some suffix702 := by
  have h12 : allH [] run_root_1_9 suffix702 = some suffix702 := rfl
  have h11 := prepend (f := run_root_1_9) ok_root_1_9_11 h12
  have h10 := prepend (f := run_root_1_9) ok_root_1_9_10 h11
  have h9 := prepend (f := run_root_1_9) ok_root_1_9_9 h10
  have h8 := prepend (f := run_root_1_9) ok_root_1_9_8 h9
  have h7 := prepend (f := run_root_1_9) ok_root_1_9_7 h8
  have h6 := prepend (f := run_root_1_9) ok_root_1_9_6 h7
  have h5 := prepend (f := run_root_1_9) ok_root_1_9_5 h6
  have h4 := prepend (f := run_root_1_9) ok_root_1_9_4 h5
  have h3 := prepend (f := run_root_1_9) ok_root_1_9_3 h4
  have h2 := prepend (f := run_root_1_9) ok_root_1_9_2 h3
  have h1 := prepend (f := run_root_1_9) ok_root_1_9_1 h2
  have h0 := prepend (f := run_root_1_9) ok_root_1_9_0 h1
  exact h0

theorem ok_root_1_10 : run_root_1 T4_10 suffix702 = some suffix823 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_10 ([0, 0, 2156340220950497610, 0, 1895430509373622730, 1462785877405735346, 2668629076259436450, 0, 1814330532068920154, 1363935385227750854, 2389880889038080970, 0, 1142819198861716482, 7125005581745574, 1263145352474959814, 0, 169738298657038334, 5, 466589532398026630, 1235083971893656646, 961642709817229062, 1587738777168165998, 1902604048788356118, 5, 5, 21, 21, 105519925547401214, 21, 465684646969909246, 735705758930304902, 1315488861324835966, 1271247932066102766, 1738555071060245346, 1424502311983513110, 5, 0, 13, 13, 13, 2389625801905203858, 13, 13, 0, 3010005446107846978, 2099781514232331358, 2531793599574571754, 2540037114670504306, 2324874409963158530, 3463721728486668418, 5, 0, 43630091873701886, 538796068975603710, 1246947347739143566, 664782904050274302, 862703912790212606, 492969914205220862, 0, 21, 5931393749426126, 21, 419764498530549758, 21, 653407016571633606, 1504210003269729234, 951040183933861710, 1414137902979325142, 1, 21, 481892832051331030, 21, 1, 0, 1749745219138219270, 2093061127916096322, 1947727680622193990, 13, 1803515734827400846, 2938123774742915642, 13, 1158999929586094078, 1723656007384272206, 1370361660772937726, 1352505677133021182, 2533820155329170162, 2819855906088680726, 2432757443570966174, 0, 1621538954379525598, 17, 2071662117978578014, 2260814333010819578, 1927960234194631966, 2125706257971829514, 3008410488703539626, 17, 2747351105997372218, 17, 1828468485499837518, 17, 1621302730347617726, 17, 17, 17, 17, 17, 2422942699867626702, 13, 0, 3414665308545035050, 3134511647904889178, 0, 0, 0, 1369594290946177434, 2549044494707939330, 1423145356538403442, 2440958395834095858, 0, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix823
  | decide +kernel

theorem ok_root_1_11 : run_root_1 T4_11 suffix823 = some suffix823 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix823
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix6 = some suffix823 := by
  have h12 : allH [] run_root_1 suffix823 = some suffix823 := rfl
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

noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_8.v).add T2_4.v).add T3_2.v).add v.v) T1_8 T2_4 T3_2 v L5

theorem ok_root_2_0 : run_root_2 T4_0 suffix823 = some suffix823 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix823
  | decide +kernel

theorem ok_root_2_1 : run_root_2 T4_1 suffix823 = some suffix823 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix823
  | decide +kernel

theorem ok_root_2_2 : run_root_2 T4_2 suffix823 = some suffix823 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix823
  | decide +kernel

theorem ok_root_2_3 : run_root_2 T4_3 suffix823 = some suffix823 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix823
  | decide +kernel

theorem ok_root_2_4 : run_root_2 T4_4 suffix823 = some suffix823 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix823
  | decide +kernel

theorem ok_root_2_5 : run_root_2 T4_5 suffix823 = some suffix823 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix823
  | decide +kernel

theorem ok_root_2_6 : run_root_2 T4_6 suffix823 = some suffix824 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_6 ([303522126062149638] ++ tail) = some tail from by
      intro tail
      rfl) suffix824
  | decide +kernel

theorem ok_root_2_7 : run_root_2 T4_7 suffix824 = some suffix826 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_7 ([2272439046817648646, 1993180418599100422] ++ tail) = some tail from by
      intro tail
      rfl) suffix826
  | decide +kernel

theorem ok_root_2_8 : run_root_2 T4_8 suffix826 = some suffix829 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_8 ([3172990698664237186, 0, 2462187690298638342] ++ tail) = some tail from by
      intro tail
      rfl) suffix829
  | decide +kernel

noncomputable def run_root_2_9 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_8.v).add T2_4.v).add T3_2.v).add T4_9.v).add v.v) T1_8 T2_4 T3_2 T4_9 v

theorem ok_root_2_9_0 : run_root_2_9 T5_0 suffix829 = some suffix829 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_9 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix829
  | decide +kernel

theorem ok_root_2_9_1 : run_root_2_9 T5_1 suffix829 = some suffix832 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_9 T5_1 ([0, 3309859860233287962, 3245847349834029754] ++ tail) = some tail from by
      intro tail
      rfl) suffix832
  | decide +kernel

theorem ok_root_2_9_2_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_2.l.v).add T4_9.l.v).add T5_2.l.v) T1_8.l T2_4.l T3_2.l T4_9.l T5_2.l suffix833 = some suffix834 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_2.l.v).add T4_9.l.v).add T5_2.l.v) T1_8.l T2_4.l T3_2.l T4_9.l T5_2.l ([2247293399877759822] ++ tail) = some tail from by
      intro tail
      rfl) suffix834
  | decide +kernel

theorem ok_root_2_9_2_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_2.l.v).add T4_9.l.v).add T5_2.r.v) T1_8.l T2_4.l T3_2.l T4_9.l T5_2.r suffix834 = some suffix839 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_2.l.v).add T4_9.l.v).add T5_2.r.v) T1_8.l T2_4.l T3_2.l T4_9.l T5_2.r ([0, 1, 2148214294050329494, 1, 2499495520054432302] ++ tail) = some tail from by
      intro tail
      rfl) suffix839
  | decide +kernel

theorem ok_root_2_9_2_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_2.l.v).add T4_9.r.v).add T5_2.l.v) T1_8.l T2_4.l T3_2.l T4_9.r T5_2.l suffix839 = some suffix852 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_2.l.v).add T4_9.r.v).add T5_2.l.v) T1_8.l T2_4.l T3_2.l T4_9.r T5_2.l ([0, 2373393385786680730, 2463464939761338090, 17, 2337364477450155922, 2229278343974123130, 2436443179140032714, 2310342629899175922, 2589566824937502050, 2742688829202933482, 2805738546903504058, 2850439921659315890, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix852
  | decide +kernel

theorem ok_root_2_9_2_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_2.l.v).add T4_9.r.v).add T5_2.r.v) T1_8.l T2_4.l T3_2.l T4_9.r T5_2.r suffix852 = some suffix1037 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_2.l.v).add T4_9.r.v).add T5_2.r.v) T1_8.l T2_4.l T3_2.l T4_9.r T5_2.r ([0, 2328357664290472994, 1, 2418429200993052074, 2499494354686141174, 2652617365389705934, 2805739408309781602, 3120991965700260046, 0, 2328357510287332802, 2382400843296740522, 2328357252384044650, 2382400559590151514, 17, 1, 17, 2580559243732997218, 2670630858805392538, 1, 2697652147147699514, 2895810573785695126, 2841767592862766194, 1, 2175235269044139602, 2184242635878126914, 2130199032047023882, 2039, 2301336277620159930, 2364386895808762986, 2274314477745288810, 2047, 2553537388844881170, 2697652714519098230, 2562544278677722562, 2742688324044780554, 2688645626748802138, 1, 2715666949408920826, 3021911870224888494, 0, 1, 2526515945226339158, 1, 2877797141203501446, 1, 2229278932933800806, 1, 2039, 2039, 2517509695573660142, 1, 2039, 2209946918462033926, 1, 3228962923855536134, 1, 3426462480372809734, 1, 0, 2328356968639702850, 2382400215615710810, 2328356659050113090, 2391398214514182082, 17, 2625594938881303890, 17, 2679637755765384898, 2724673392477472266, 2958790195733357722, 13, 2895308791822222938, 2895810461667861826, 3292127220219708182, 2922761398202754650, 3318902243232662730, 2094169959856891898, 2039, 2049133645370149154, 2043, 2247292630521001818, 2043, 2220270748811233410, 2043, 2562543917636593330, 2087, 2526259913216804834, 2043, 2742688211843110362, 2099, 2760702231934568210, 4300484650514903546, 0, 2039, 3075040721170255878, 2607342297438709394, 2794555604595635634, 3120991180899164654, 3501991041508274182, 3476774888196813726, 3289424690908492906, 3530501057679630678, 1, 3408226567664403554, 5, 3881351661450633222, 4610784441570799678, 4041129635772101158, 2039, 2039, 2039, 2039, 2039, 2039, 2043, 2039, 2039, 2039, 2043, 2039, 2099, 3932841708436705286, 2043, 2637444451701616934, 4120026657141432326, 2796135552894156806, 0, 17, 17, 17, 17, 17, 17, 9, 21, 3629897604371169662, 17, 3891105892252353206, 17, 3819050813873275218, 17, 3503578297082680490, 17, 17, 17, 9, 2940846930303743226, 3575854675197477310, 2985882591016846898, 3882098898979742510, 21, 3972128041459429382, 17, 4521610788470669534, 0, 3638624448554164230, 1, 3782079867935519446, 3545840173981660118, 1, 9, 1, 4610121680507211814, 1, 3417737913719095302, 3617643940074106950, 2989763946349339378, 3099399450506532242, 3709843574181634054, 3770757531378462910, 9, 9, 3970497035800567814, 1, 4609260504718389446, 3959041407145997054, 1, 4609050145667215518, 4292132329838604782, 3012904387586736470, 3056556231341703174, 3147607128221459514, 3682036913486008326, 3390943804928385030, 4071250384262144174, 3934046197545615366] ++ tail) = some tail from by
      intro tail
      rfl) suffix1037
  | decide +kernel

theorem ok_root_2_9_2_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_2.r.v).add T4_9.l.v).add T5_2.l.v) T1_8.l T2_4.l T3_2.r T4_9.l T5_2.l suffix1037 = some suffix1037 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_2.r.v).add T4_9.l.v).add T5_2.l.v) T1_8.l T2_4.l T3_2.r T4_9.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1037
  | decide +kernel

theorem ok_root_2_9_2_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_2.r.v).add T4_9.l.v).add T5_2.r.v) T1_8.l T2_4.l T3_2.r T4_9.l T5_2.r suffix1037 = some suffix1037 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_2.r.v).add T4_9.l.v).add T5_2.r.v) T1_8.l T2_4.l T3_2.r T4_9.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1037
  | decide +kernel

theorem ok_root_2_9_2_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_2.r.v).add T4_9.r.v).add T5_2.l.v) T1_8.l T2_4.l T3_2.r T4_9.r T5_2.l suffix1037 = some suffix1038 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_2.r.v).add T4_9.r.v).add T5_2.l.v) T1_8.l T2_4.l T3_2.r T4_9.r T5_2.l ([3539826928784598026] ++ tail) = some tail from by
      intro tail
      rfl) suffix1038
  | decide +kernel

theorem ok_root_2_9_2_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_2.r.v).add T4_9.r.v).add T5_2.r.v) T1_8.l T2_4.l T3_2.r T4_9.r T5_2.r suffix1038 = some suffix1039 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_2.r.v).add T4_9.r.v).add T5_2.r.v) T1_8.l T2_4.l T3_2.r T4_9.r T5_2.r ([2922834269562634430] ++ tail) = some tail from by
      intro tail
      rfl) suffix1039
  | decide +kernel

theorem ok_root_2_9_2_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_2.l.v).add T4_9.l.v).add T5_2.l.v) T1_8.l T2_4.r T3_2.l T4_9.l T5_2.l suffix1039 = some suffix1039 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_2.l.v).add T4_9.l.v).add T5_2.l.v) T1_8.l T2_4.r T3_2.l T4_9.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1039
  | decide +kernel

theorem ok_root_2_9_2_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_2.l.v).add T4_9.l.v).add T5_2.r.v) T1_8.l T2_4.r T3_2.l T4_9.l T5_2.r suffix1039 = some suffix1039 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_2.l.v).add T4_9.l.v).add T5_2.r.v) T1_8.l T2_4.r T3_2.l T4_9.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1039
  | decide +kernel

theorem ok_root_2_9_2_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_2.l.v).add T4_9.r.v).add T5_2.l.v) T1_8.l T2_4.r T3_2.l T4_9.r T5_2.l suffix1039 = some suffix1039 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_2.l.v).add T4_9.r.v).add T5_2.l.v) T1_8.l T2_4.r T3_2.l T4_9.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1039
  | decide +kernel

theorem ok_root_2_9_2_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_2.l.v).add T4_9.r.v).add T5_2.r.v) T1_8.l T2_4.r T3_2.l T4_9.r T5_2.r suffix1039 = some suffix1040 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_2.l.v).add T4_9.r.v).add T5_2.r.v) T1_8.l T2_4.r T3_2.l T4_9.r T5_2.r ([2895028421130641414] ++ tail) = some tail from by
      intro tail
      rfl) suffix1040
  | decide +kernel

theorem ok_root_2_9_2_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_2.r.v).add T4_9.l.v).add T5_2.l.v) T1_8.l T2_4.r T3_2.r T4_9.l T5_2.l suffix1040 = some suffix1040 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_2.r.v).add T4_9.l.v).add T5_2.l.v) T1_8.l T2_4.r T3_2.r T4_9.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1040
  | decide +kernel

theorem ok_root_2_9_2_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_2.r.v).add T4_9.l.v).add T5_2.r.v) T1_8.l T2_4.r T3_2.r T4_9.l T5_2.r suffix1040 = some suffix1040 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_2.r.v).add T4_9.l.v).add T5_2.r.v) T1_8.l T2_4.r T3_2.r T4_9.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1040
  | decide +kernel

theorem ok_root_2_9_2_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_2.r.v).add T4_9.r.v).add T5_2.l.v) T1_8.l T2_4.r T3_2.r T4_9.r T5_2.l suffix1040 = some suffix1040 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_2.r.v).add T4_9.r.v).add T5_2.l.v) T1_8.l T2_4.r T3_2.r T4_9.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1040
  | decide +kernel

theorem ok_root_2_9_2_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_2.r.v).add T4_9.r.v).add T5_2.r.v) T1_8.l T2_4.r T3_2.r T4_9.r T5_2.r suffix1040 = some suffix1040 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_2.r.v).add T4_9.r.v).add T5_2.r.v) T1_8.l T2_4.r T3_2.r T4_9.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1040
  | decide +kernel

theorem ok_root_2_9_2_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_2.l.v).add T4_9.l.v).add T5_2.l.v) T1_8.r T2_4.l T3_2.l T4_9.l T5_2.l suffix1040 = some suffix1041 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_2.l.v).add T4_9.l.v).add T5_2.l.v) T1_8.r T2_4.l T3_2.l T4_9.l T5_2.l ([2444458357612877506] ++ tail) = some tail from by
      intro tail
      rfl) suffix1041
  | decide +kernel

theorem ok_root_2_9_2_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_2.l.v).add T4_9.l.v).add T5_2.r.v) T1_8.r T2_4.l T3_2.l T4_9.l T5_2.r suffix1041 = some suffix1052 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_2.l.v).add T4_9.l.v).add T5_2.r.v) T1_8.r T2_4.l T3_2.l T4_9.l T5_2.r ([0, 1976857975553266882, 1796697292086972542, 2399968062661989358, 2480857776042184710, 2823270617019584966, 1, 1958069924425373370, 1759415511122187346, 2723237581364925650, 3091284964487237782] ++ tail) = some tail from by
      intro tail
      rfl) suffix1052
  | decide +kernel

theorem ok_root_2_9_2_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_2.l.v).add T4_9.r.v).add T5_2.l.v) T1_8.r T2_4.l T3_2.l T4_9.r T5_2.l suffix1052 = some suffix1094 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_2.l.v).add T4_9.r.v).add T5_2.l.v) T1_8.r T2_4.l T3_2.l T4_9.r T5_2.l ([0, 5, 2022112997668935610, 2256299391848020482, 2067148422087694722, 2472280038641243826, 2679638349031143738, 2643609882389387354, 2859781828816942546, 2805351149111916794, 2904351176051927066, 3219736453114238122, 3719969347683677762, 1949361096338970874, 2084925575536843538, 0, 5, 1472673761194195578, 1310543942328703906, 5, 1445652244522900274, 5, 1932040519723252098, 1959061790747384410, 1805939429169855170, 5, 2067148817685371122, 2049134058063518202, 1941047761428806194, 5, 5, 1769796901772728898, 1526716510020918234, 5, 1688846474395425594, 2435952251156568554, 2687660769297831898, 2814384822850427522, 3012226538650212986, 5, 5, 3511889783016134794] ++ tail) = some tail from by
      intro tail
      rfl) suffix1094
  | decide +kernel

theorem ok_root_2_9_2_b19_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_2.l.l.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_8.r.l T2_4.l.l T3_2.l.l T4_9.r.l T5_2.r.l suffix1095 = some suffix1128 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_2.l.l.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_8.r.l T2_4.l.l T3_2.l.l T4_9.r.l T5_2.r.l ([0, 2004098650783045354, 1959062886554981874, 1914026447564412866, 2047, 2139206871490295378, 2148205566818784530, 2058141906151749410, 2047, 2427436754006111642, 2544530529244533742, 2391407656155182690, 2047, 2571552195451319522, 2760606923601482486, 2562544742575699354, 2850775363766948654, 1841890131322083218, 1751695328563697370, 1661825104730077322, 2047, 5, 1976699688551716402, 1823954983297521642, 2047, 2292179493604824650, 2355027904833787138, 2193249487424730914, 2047, 2427129461846578634, 2562009130323678298, 2382339455496230490, 2047] ++ tail) = some tail from by
      intro tail
      rfl) suffix1128
  | decide +kernel

theorem ok_root_2_9_2_b19_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_2.l.l.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_8.r.l T2_4.l.l T3_2.l.l T4_9.r.l T5_2.r.r suffix1128 = some suffix1161 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_2.l.l.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_8.r.l T2_4.l.l T3_2.l.l T4_9.r.l T5_2.r.r ([0, 1887005739420054538, 1805634208438325254, 2039, 2039, 2220096636485374686, 2408413278415360006, 2047, 2047, 2814535864846250182, 1, 2047, 2083, 3102406141997690886, 1, 2047, 2083, 1598300889548854666, 1264389529276519022, 2047, 2047, 1958360539042157714, 1966529322068078870, 2047, 2047, 2525716751665074806, 2767562120702488582, 2047, 2079, 2867753301003211110, 3109572075343286278, 2047, 2083] ++ tail) = some tail from by
      intro tail
      rfl) suffix1161
  | decide +kernel

theorem ok_root_2_9_2_b19_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_2.l.l.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_8.r.l T2_4.l.l T3_2.l.l T4_9.r.r T5_2.r.l suffix1161 = some suffix1194 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_2.l.l.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_8.r.l T2_4.l.l T3_2.l.l T4_9.r.r T5_2.r.l ([0, 1805939789913733338, 2043, 1706860288446573106, 2043, 1977076893438638130, 2043, 2043, 2043, 2337364099556267898, 2047, 2283188678716393682, 2043, 2535522826636162722, 2047, 2508500841813698570, 2043, 1472673692416276954, 2047, 2103, 2043, 2047, 2047, 2103, 2043, 2079, 2047, 2087, 2079, 2103, 2047, 2103, 2087] ++ tail) = some tail from by
      intro tail
      rfl) suffix1194
  | decide +kernel

theorem ok_root_2_9_2_b19_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_2.l.l.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_8.r.l T2_4.l.l T3_2.l.l T4_9.r.r T5_2.r.r suffix1194 = some suffix1227 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_2.l.l.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_8.r.l T2_4.l.l T3_2.l.l T4_9.r.r T5_2.r.r ([0, 2039, 2039, 2043, 2039, 2043, 2039, 2043, 2039, 2047, 2039, 2043, 2039, 2047, 2039, 2043, 2039, 2047, 2047, 2043, 2091, 2047, 2047, 2043, 2047, 2047, 2079, 2079, 2083, 2047, 2047, 2047, 2047] ++ tail) = some tail from by
      intro tail
      rfl) suffix1227
  | decide +kernel

theorem ok_root_2_9_2_b19_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_2.l.r.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_8.r.l T2_4.l.l T3_2.l.r T4_9.r.l T5_2.r.l suffix1227 = some suffix1250 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_2.l.r.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_8.r.l T2_4.l.l T3_2.l.r T4_9.r.l T5_2.r.l ([0, 5, 2355195536887256186, 2220271767522571898, 2310344223917970642, 2391408828148135378, 2589471030162494438, 2697521352734151778, 2940566559925473878, 2742689041119073474, 3193040628854296990, 2913817348592899062, 3427008396501455054, 5, 5, 2021727257701127738, 2291785206123730298, 5, 2733005479163728838, 2544284701892285882, 2832146260654298030, 5, 3057177086167880430] ++ tail) = some tail from by
      intro tail
      rfl) suffix1250
  | decide +kernel

theorem ok_root_2_9_2_b19_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_2.l.r.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_8.r.l T2_4.l.l T3_2.l.r T4_9.r.l T5_2.r.r suffix1250 = some suffix1270 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_2.l.r.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_8.r.l T2_4.l.l T3_2.l.r T4_9.r.l T5_2.r.r ([0, 2544136293659447798, 1, 2670378528901435446, 2902231307878441190, 3093189471454367750, 1, 3511306337790201862, 1, 1, 2273436891544032198, 2102059221964034934, 2415411539547538490, 2615241181377933926, 3155812539653165190, 1, 3443251881064304646, 3450487388149735710, 3627767730147094534, 3617243719471767806] ++ tail) = some tail from by
      intro tail
      rfl) suffix1270
  | decide +kernel

theorem ok_root_2_9_2_b19_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_2.l.r.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_8.r.l T2_4.l.l T3_2.l.r T4_9.r.r T5_2.r.l suffix1270 = some suffix1303 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_2.l.r.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_8.r.l T2_4.l.l T3_2.l.r T4_9.r.r T5_2.r.l ([0, 2166228408341149570, 2047, 2103177798180956386, 2043, 17, 2634603894223033530, 17, 2670632784008398586, 2751695977957594554, 2099, 2099, 2099, 2976876332820337874, 3972146217810726918, 3021912070658381354, 4611622023881834822, 1859983951549143170, 2047, 1706861400322464298, 2103, 2076157077092374466, 2156959146698610282, 1959063400085018978, 1913686093930068370, 2526516301623613090, 2099, 2103, 2099, 2760659922487088570, 3467145732648079958, 2742689280299669330, 2103] ++ tail) = some tail from by
      intro tail
      rfl) suffix1303
  | decide +kernel

theorem ok_root_2_9_2_b19_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_2.l.r.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_8.r.l T2_4.l.l T3_2.l.r T4_9.r.r T5_2.r.r suffix1303 = some suffix1336 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_2.l.r.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_8.r.l T2_4.l.l T3_2.l.r T4_9.r.r T5_2.r.r ([0, 2047, 2784139359881733234, 2043, 2657528267291662130, 3209294118087361006, 3090436911058953206, 2875156364713018994, 9, 2099, 3967697656728670398, 2099, 3431751227295945994, 4086747553643618310, 4022004734980395254, 4238942226475160174, 3679449464323093578, 2047, 2333621067730060970, 2047, 2243091677633157266, 2488076063265547666, 2657950609560929778, 2370287580511594538, 2576472399242540978, 2047, 2047, 2047, 2047, 3752787114393936302, 3431954019129353142, 3535871061158540554, 3197564338847454722] ++ tail) = some tail from by
      intro tail
      rfl) suffix1336
  | decide +kernel

theorem ok_root_2_9_2_b19_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_2.l.l.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_8.r.l T2_4.l.r T3_2.l.l T4_9.r.l T5_2.r.l suffix1336 = some suffix1359 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_2.l.l.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_8.r.l T2_4.l.r T3_2.l.l T4_9.r.l T5_2.r.l ([0, 2913825196211368970, 3237961396180414878, 2949853589352723650, 3463167138763116982, 3075955074837533478, 1, 3148012299324036030, 3809830527654268934, 4106592426986000446, 1, 2805527990979531978, 3093468384109531830, 2850774543797155154, 3228479164952908566, 2913456408684926026, 3264420889873093118, 3030787051185247346, 3647288053078167838, 3512565825376916366, 3979977564193853798, 21, 4241046154680913926] ++ tail) = some tail from by
      intro tail
      rfl) suffix1359
  | decide +kernel

theorem ok_root_2_9_2_b19_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_2.l.l.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_8.r.l T2_4.l.r T3_2.l.l T4_9.r.l T5_2.r.r suffix1359 = some suffix1378 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_2.l.l.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_8.r.l T2_4.l.r T3_2.l.l T4_9.r.l T5_2.r.r ([0, 1, 3754446447304941574, 1, 3826161680414916614, 1, 1, 3461827516988600374, 1, 3798752995258277894, 3841850890774904838, 3592186070424965126, 1, 3897604166592495622, 3968022375075086342, 4266599375798263814, 1, 4239499162524844038, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1378
  | decide +kernel

theorem ok_root_2_9_2_b19_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_2.l.l.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_8.r.l T2_4.l.r T3_2.l.l T4_9.r.r T5_2.r.l suffix1378 = some suffix1411 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_2.l.l.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_8.r.l T2_4.l.r T3_2.l.l T4_9.r.r T5_2.r.l ([0, 2895563879470863882, 3363524824479941630, 2787108051991717754, 2087, 3211062238530737330, 4233080192568922206, 3093599117198632562, 2087, 3291449638130058514, 3898877036061213374, 13, 3655295627440735490, 21, 4556411566787477510, 3466940489559311698, 4384843582627234470, 2787574245688473266, 2079, 2643010456219125842, 2079, 3093968828800226666, 2079, 2103, 2087, 3309428852476888426, 4159716378927407774, 3128941819213735682, 3798962214923462018, 3764556297824531366, 4609901038086234270, 3502907714061108682, 4609399273411658510] ++ tail) = some tail from by
      intro tail
      rfl) suffix1411
  | decide +kernel

theorem ok_root_2_9_2_b19_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_2.l.l.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_8.r.l T2_4.l.r T3_2.l.l T4_9.r.r T5_2.r.r suffix1411 = some suffix1444 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_2.l.l.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_8.r.l T2_4.l.r T3_2.l.l T4_9.r.r T5_2.r.r ([0, 4303093416166203398, 4183851134193709190, 2087, 2083, 2099, 4300945316824723526, 2087, 3715477158470890578, 4608872075122901006, 4589218669048442886, 4608260479611654774, 4021721109110797238, 4527649780627226630, 1, 4608129469812969950, 4084771967523803966, 2079, 2079, 2079, 2083, 2079, 2083, 2087, 2107, 4607874384293249270, 3814556042108539734, 4445058546957767654, 3458771593767351722, 4607866335058837638, 3931649967209444046, 4553145762228736742, 3580369084169442586] ++ tail) = some tail from by
      intro tail
      rfl) suffix1444
  | decide +kernel

theorem ok_root_2_9_2_b19_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_2.l.r.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_8.r.l T2_4.l.r T3_2.l.r T4_9.r.l T5_2.r.l suffix1444 = some suffix1445 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_2.l.r.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_8.r.l T2_4.l.r T3_2.l.r T4_9.r.l T5_2.r.l ([3863391298866270214] ++ tail) = some tail from by
      intro tail
      rfl) suffix1445
  | decide +kernel

theorem ok_root_2_9_2_b19_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_2.l.r.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_8.r.l T2_4.l.r T3_2.l.r T4_9.r.l T5_2.r.r suffix1445 = some suffix1446 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_2.l.r.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_8.r.l T2_4.l.r T3_2.l.r T4_9.r.l T5_2.r.r ([3663276934799581190] ++ tail) = some tail from by
      intro tail
      rfl) suffix1446
  | decide +kernel

theorem ok_root_2_9_2_b19_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_2.l.r.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_8.r.l T2_4.l.r T3_2.l.r T4_9.r.r T5_2.r.l suffix1446 = some suffix1478 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_2.l.r.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_8.r.l T2_4.l.r T3_2.l.r T4_9.r.r T5_2.r.l ([0, 3467767829464937342, 4286605508939431942, 3557839340368430306, 2099, 21, 21, 21, 4610201086729396510, 21, 21, 21, 21, 21, 21, 21, 3382199685828662306, 2099, 2103, 2099, 21, 4376032298295545862, 3801034561816114282, 2111, 21, 4609708343908728870, 21, 4609233122131927622, 21, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1478
  | decide +kernel

theorem ok_root_2_9_2_b19_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_2.l.r.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_8.r.l T2_4.l.r T3_2.l.r T4_9.r.r T5_2.r.r suffix1478 = some suffix1505 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_2.l.r.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_8.r.l T2_4.l.r T3_2.l.r T4_9.r.r T5_2.r.r ([0, 4311609824143302662, 1, 2099, 3868599884915037118, 1, 4608060714839658798, 4021722538357371678, 1, 4608086141880734054, 1, 1, 2099, 3733492257470321414, 2099, 3386714879551698306, 4454947721561956358, 3931650872835039822, 2099, 3562355462440793314, 4607910821994430518, 1, 4607268706399359542, 3697462923438126226, 1, 4607427431000838590, 3832571113980064774] ++ tail) = some tail from by
      intro tail
      rfl) suffix1505
  | decide +kernel

theorem ok_root_2_9_2_b19_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_2.l.l.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_8.r.r T2_4.l.l T3_2.l.l T4_9.r.l T5_2.r.l suffix1505 = some suffix1531 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_2.l.l.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_8.r.r T2_4.l.l T3_2.l.l T4_9.r.l T5_2.r.l ([0, 5, 1625216676238727098, 1463508726467008858, 2047, 5, 5, 1499037108050860106, 5, 2210473332854232610, 2021822838486341634, 2079, 5, 2408500058363270522, 2210807266242729810, 2079, 5, 5, 1034867408214432298, 5, 2129008686553634562, 1922339464349227194, 1813616061040302170, 5, 5, 2110730834498557802] ++ tail) = some tail from by
      intro tail
      rfl) suffix1531
  | decide +kernel

theorem ok_root_2_9_2_b19_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_2.l.l.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_8.r.r T2_4.l.l T3_2.l.l T4_9.r.l T5_2.r.r suffix1531 = some suffix1563 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_2.l.l.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_8.r.r T2_4.l.l T3_2.l.l T4_9.r.l T5_2.r.r ([0, 1408622420494915306, 1069802822868129114, 376977860046362930, 1050627338894256178, 1759731959463941634, 13, 1088248066168854386, 1694589308756543242, 2290892429605213250, 2487416359144157510, 2079, 865742261518426922, 2623992036797190990, 2919709146184724790, 2622972879670612670, 2693583583748064362, 1309046674496165890, 1181768290499417954, 223020539424340698, 1122416651969202506, 5, 1078563730692045066, 13, 2146179613825439162, 2261774582263182498, 1595492526465374074, 2053826146207778602, 2461343888569275602, 2640129727180813318, 2244107629180179994, 2432269252151969354] ++ tail) = some tail from by
      intro tail
      rfl) suffix1563
  | decide +kernel

theorem ok_root_2_9_2_b19_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_2.l.l.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_8.r.r T2_4.l.l T3_2.l.l T4_9.r.r T5_2.r.l suffix1563 = some suffix1596 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_2.l.l.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_8.r.r T2_4.l.l T3_2.l.l T4_9.r.r T5_2.r.l ([0, 1098875254123764498, 2047, 747594237839408406, 2103, 1292530415898229346, 2047, 972774669910867054, 2103, 2079, 2079, 2103, 2079, 2103, 2079, 2103, 2103, 828422271579200526, 7994225463541158, 90069203343982390, 7347617198870270, 5, 494264740164410438, 360285696088440422, 7339572255059758, 2115, 2079, 2115, 2115, 2115, 2115, 2103, 2103] ++ tail) = some tail from by
      intro tail
      rfl) suffix1596
  | decide +kernel

theorem ok_root_2_9_2_b19_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_2.l.l.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_8.r.r T2_4.l.l T3_2.l.l T4_9.r.r T5_2.r.r suffix1596 = some suffix1629 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_2.l.l.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_8.r.r T2_4.l.l T3_2.l.l T4_9.r.r T5_2.r.r ([0, 2047, 6095656231852458, 2115, 932315488102816770, 2047, 1630918788652820722, 2047, 1549449374456830586, 2079, 2079, 2079, 2091, 2047, 2047, 2047, 2047, 96013751145696534, 1049831291679673034, 5391915980189398, 959416250963934214, 942699276915952386, 1531778024308402602, 789088705614064830, 1432399764844931802, 2079, 1927549142052825330, 2115, 1837476934338017818, 2115, 2260815677502408722, 2115, 2134714655613925714] ++ tail) = some tail from by
      intro tail
      rfl) suffix1629
  | decide +kernel

theorem ok_root_2_9_2_b19_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_2.l.r.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_8.r.r T2_4.l.l T3_2.l.r T4_9.r.l T5_2.r.l suffix1629 = some suffix1636 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_2.l.r.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_8.r.r T2_4.l.l T3_2.l.r T4_9.r.l T5_2.r.l ([0, 1805123844894103418, 5, 5, 2561438148328428874, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1636
  | decide +kernel

theorem ok_root_2_9_2_b19_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_2.l.r.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_8.r.r T2_4.l.l T3_2.l.r T4_9.r.l T5_2.r.r suffix1636 = some suffix1647 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_2.l.r.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_8.r.r T2_4.l.l T3_2.l.r T4_9.r.l T5_2.r.r ([0, 13, 1750039879687009826, 2903101152029577854, 13, 3055248143215342158, 2990944304230310886, 3307484906351251966, 13, 2631513953779946802, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1647
  | decide +kernel

theorem ok_root_2_9_2_b19_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_2.l.r.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_8.r.r T2_4.l.l T3_2.l.r T4_9.r.r T5_2.r.l suffix1647 = some suffix1675 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_2.l.r.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_8.r.r T2_4.l.l T3_2.l.r T4_9.r.r T5_2.r.l ([0, 1580585256518424962, 2103, 1229480312233647018, 8461785875586918, 5, 1760027112556730434, 1526718334039685842, 1282395591850834842, 2103, 2103, 2103, 2103, 2471963791424755466, 2894463473461237010, 3696257741803756026, 2103, 1043554687246146250, 783475008222534950, 322557125795282550, 1133090709420489742, 5, 2119, 2103, 2103, 2497610565434742538, 2039513120019323394, 2226779323825551810] ++ tail) = some tail from by
      intro tail
      rfl) suffix1675
  | decide +kernel

theorem ok_root_2_9_2_b19_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_2.l.r.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_8.r.r T2_4.l.l T3_2.l.r T4_9.r.r T5_2.r.r suffix1675 = some suffix1702 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_2.l.r.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_8.r.r T2_4.l.l T3_2.l.r T4_9.r.r T5_2.r.r ([0, 2047, 2054318726159288314, 1614830733658082042, 1972893292478675306, 2100432243978127234, 1991835678683810146, 2288242023350642850, 2047, 2810254960639108626, 2047, 2612096284553811938, 3072510474330006738, 3044609266929034618, 2111, 2855290818899605298, 1496686011371465122, 1361142615220972338, 1801774099034147322, 1766567736670087706, 2119, 2549054978436736850, 2115, 2386916372038789282, 2685068965064615586, 2495521955787466874, 2621103681368442890] ++ tail) = some tail from by
      intro tail
      rfl) suffix1702
  | decide +kernel

theorem ok_root_2_9_2_b19_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_2.l.l.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_8.r.r T2_4.l.r T3_2.l.l T4_9.r.l T5_2.r.l suffix1702 = some suffix1728 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_2.l.l.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_8.r.r T2_4.l.r T3_2.l.l T4_9.r.l T5_2.r.l ([0, 9, 9, 2670208861507425890, 3011774841981285490, 5, 3074817118865199990, 2814157357389452722, 3290813884729922390, 9, 3408640407226094714, 3862321577979376270, 9, 3530106153784578990, 4294597245908889758, 9, 9, 2525636778921039698, 2776928658521069066, 5, 5, 3020026727742051594, 3237029190532339106, 9, 3326991674063721722, 4203910153914864110] ++ tail) = some tail from by
      intro tail
      rfl) suffix1728
  | decide +kernel

theorem ok_root_2_9_2_b19_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_2.l.l.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_8.r.r T2_4.l.r T3_2.l.l T4_9.r.l T5_2.r.r suffix1728 = some suffix1755 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_2.l.l.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_8.r.r T2_4.l.r T3_2.l.l T4_9.r.l T5_2.r.r ([0, 9, 9, 3626561674821890390, 3278628627526583126, 3681757295823441926, 3734371937180590086, 4022742750608625670, 3544341280134103694, 9, 4508787264710082566, 3796542064991740566, 9, 4445860504318615558, 3949664714105594358, 9, 9, 3377708112831738734, 2909333560934802818, 3537018147691303318, 3652621606910738758, 3751639226446975526, 3161535337443083458, 9, 9, 4418039127800750366, 3562355240498275326] ++ tail) = some tail from by
      intro tail
      rfl) suffix1755
  | decide +kernel

theorem ok_root_2_9_2_b19_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_2.l.l.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_8.r.r T2_4.l.r T3_2.l.l T4_9.r.r T5_2.r.l suffix1755 = some suffix1788 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_2.l.l.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_8.r.r T2_4.l.r T3_2.l.l T4_9.r.r T5_2.r.l ([0, 2634566250893678522, 2079, 2115, 2079, 2868481473827051162, 2079, 2103, 2103, 3363410475680896490, 4285096292919722822, 3110817469704816578, 2123, 3944700309124682726, 4609180389935743390, 2123, 2123, 2381697001663240426, 2079, 2115, 2115, 2606701623493269466, 2115, 2115, 2115, 3390203581503190722, 4104012023519425786, 3711951263459462510, 2115, 3556718690156156322, 4608262040153936614, 2123, 2115] ++ tail) = some tail from by
      intro tail
      rfl) suffix1788
  | decide +kernel

theorem ok_root_2_9_2_b19_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_2.l.l.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_8.r.r T2_4.l.r T3_2.l.l T4_9.r.r T5_2.r.r suffix1788 = some suffix1821 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_2.l.l.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_8.r.r T2_4.l.r T3_2.l.l T4_9.r.r T5_2.r.r ([0, 2079, 2079, 2079, 2079, 2079, 2079, 2079, 2079, 4129807578717340494, 3368699962365789498, 2079, 3107491097710106330, 4327966520314970694, 3508311782583084194, 2079, 3251606500383282762, 2079, 2079, 2079, 2458973245105273002, 2079, 2855290304572638914, 2079, 2657131791775688714, 2079, 17, 2079, 17, 3670621253230867334, 3242599520498632154, 2079, 3026426652183750426] ++ tail) = some tail from by
      intro tail
      rfl) suffix1821
  | decide +kernel

theorem ok_root_2_9_2_b19_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_2.l.r.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_8.r.r T2_4.l.r T3_2.l.r T4_9.r.l T5_2.r.l suffix1821 = some suffix1822 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_2.l.r.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_8.r.r T2_4.l.r T3_2.l.r T4_9.r.l T5_2.r.l ([3555911317229409346] ++ tail) = some tail from by
      intro tail
      rfl) suffix1822
  | decide +kernel

theorem ok_root_2_9_2_b19_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_2.l.r.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_8.r.r T2_4.l.r T3_2.l.r T4_9.r.l T5_2.r.r suffix1822 = some suffix1823 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_2.l.r.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_8.r.r T2_4.l.r T3_2.l.r T4_9.r.l T5_2.r.r ([4156980784254017822] ++ tail) = some tail from by
      intro tail
      rfl) suffix1823
  | decide +kernel

theorem ok_root_2_9_2_b19_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_2.l.r.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_8.r.r T2_4.l.r T3_2.l.r T4_9.r.r T5_2.r.l suffix1823 = some suffix1856 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_2.l.r.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_8.r.r T2_4.l.r T3_2.l.r T4_9.r.r T5_2.r.l ([0, 3057422148625765810, 2111, 2103, 2103, 3210395483147080946, 4474611006273753198, 4610272339538675578, 2111, 21, 4609110793765576958, 4412916314055103538, 2111, 21, 21, 21, 2111, 2786714130784982778, 2119, 2119, 2115, 5, 3807463071614505862, 4006332992258578886, 2111, 3664682532575646922, 4608399040441954830, 2127, 2119, 21, 4608557799231385974, 21, 2111] ++ tail) = some tail from by
      intro tail
      rfl) suffix1856
  | decide +kernel

theorem ok_root_2_9_2_b19_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_2.l.r.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_8.r.r T2_4.l.r T3_2.l.r T4_9.r.r T5_2.r.r suffix1856 = some suffix1889 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_2.l.r.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_8.r.r T2_4.l.r T3_2.l.r T4_9.r.r T5_2.r.r ([0, 2119, 3323664768730744034, 2107, 3062455818150606506, 4265093562667925862, 3517319732953662522, 2111, 3242599957730006554, 4535132553868673350, 3652427163789829138, 2107, 3386714673753740746, 4607357565496795310, 3805549731391587190, 4156830313079563166, 3517319226038785346, 2119, 3053448842661512738, 2115, 2837275922765154170, 3616575216343196722, 3242600181504034178, 2111, 3017420036583139058, 3913636011332338646, 3386714863084234066, 2119, 3161534786916288162, 4156830708870062806, 3526326597460911298, 3697463314363401538, 3296642913067288098] ++ tail) = some tail from by
      intro tail
      rfl) suffix1889
  | decide +kernel


end MUB6Joint.Seed0Native.Slab08_04
