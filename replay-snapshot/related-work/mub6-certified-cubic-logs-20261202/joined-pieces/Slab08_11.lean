import MUB6Joint.HintOwners
import MUB6Joint.HintTangentData
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab08_11
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_8.v).add T2_11.v).add v.v) T1_8 T2_11 v L4 L5

private def feed_root_0 (tail : List ℕ) := [2255782880461695698, 1625339852446747678, 99077045096394038, 8916335721680662, 1070621654821772870, 7838159323327494, 7838943943077734, 3173571025090648802, 2670507548401999702, 1079813041519685630] ++ tail
private theorem ok_root_0 (tail : List ℕ) : run_root T3_0 (feed_root_0 tail) = some tail := by rfl

private def feed_root_1 (tail : List ℕ) := [0, 0, 5, 0, 5, 0, 3475416971439250606, 3173579160085863426, 2651570024543690462, 1, 1, 0, 3434883126803083046] ++ tail
private theorem ok_root_1 (tail : List ℕ) : run_root T3_1 (feed_root_1 tail) = some tail := by rfl

private noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_8.v).add T2_11.v).add T3_2.v).add v.v) T1_8 T2_11 T3_2 v L5

private def feed_root_2_0 (tail : List ℕ) := [] ++ tail
private theorem ok_root_2_0 (tail : List ℕ) : run_root_2 T4_0 (feed_root_2_0 tail) = some tail := by rfl

private def feed_root_2_1 (tail : List ℕ) := [] ++ tail
private theorem ok_root_2_1 (tail : List ℕ) : run_root_2 T4_1 (feed_root_2_1 tail) = some tail := by rfl

private def feed_root_2_2 (tail : List ℕ) := [] ++ tail
private theorem ok_root_2_2 (tail : List ℕ) : run_root_2 T4_2 (feed_root_2_2 tail) = some tail := by rfl

private def feed_root_2_3 (tail : List ℕ) := [] ++ tail
private theorem ok_root_2_3 (tail : List ℕ) : run_root_2 T4_3 (feed_root_2_3 tail) = some tail := by rfl

private def feed_root_2_4 (tail : List ℕ) := [] ++ tail
private theorem ok_root_2_4 (tail : List ℕ) : run_root_2 T4_4 (feed_root_2_4 tail) = some tail := by rfl

private def feed_root_2_5 (tail : List ℕ) := [] ++ tail
private theorem ok_root_2_5 (tail : List ℕ) : run_root_2 T4_5 (feed_root_2_5 tail) = some tail := by rfl

private def feed_root_2_6 (tail : List ℕ) := [] ++ tail
private theorem ok_root_2_6 (tail : List ℕ) : run_root_2 T4_6 (feed_root_2_6 tail) = some tail := by rfl

private def feed_root_2_7 (tail : List ℕ) := [] ++ tail
private theorem ok_root_2_7 (tail : List ℕ) : run_root_2 T4_7 (feed_root_2_7 tail) = some tail := by rfl

private def feed_root_2_8 (tail : List ℕ) := [] ++ tail
private theorem ok_root_2_8 (tail : List ℕ) : run_root_2 T4_8 (feed_root_2_8 tail) = some tail := by rfl

private def feed_root_2_9 (tail : List ℕ) := [0, 5, 0, 1688615974615390670, 0, 5, 1017811722032995582, 0, 5, 0, 2570542712776300826, 1733884804996831490, 3363362059562521786, 2670414328818459438, 0, 0, 873696644558874858, 1895653566365549650] ++ tail
private theorem ok_root_2_9 (tail : List ℕ) : run_root_2 T4_9 (feed_root_2_9 tail) = some tail := by rfl

private noncomputable def run_root_2_10 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_8.v).add T2_11.v).add T3_2.v).add T4_10.v).add v.v) T1_8 T2_11 T3_2 T4_10 v

private def feed_root_2_10_0 (tail : List ℕ) := [] ++ tail
private theorem ok_root_2_10_0 (tail : List ℕ) : run_root_2_10 T5_0 (feed_root_2_10_0 tail) = some tail := by rfl

private def feed_root_2_10_1 (tail : List ℕ) := [] ++ tail
private theorem ok_root_2_10_1 (tail : List ℕ) : run_root_2_10 T5_1 (feed_root_2_10_1 tail) = some tail := by rfl

private def feed_root_2_10_2 (tail : List ℕ) := [] ++ tail
private theorem ok_root_2_10_2 (tail : List ℕ) : run_root_2_10 T5_2 (feed_root_2_10_2 tail) = some tail := by rfl

private def feed_root_2_10_3 (tail : List ℕ) := [] ++ tail
private theorem ok_root_2_10_3 (tail : List ℕ) : run_root_2_10 T5_3 (feed_root_2_10_3 tail) = some tail := by rfl

private def feed_root_2_10_4 (tail : List ℕ) := [0, 5] ++ tail
private theorem ok_root_2_10_4 (tail : List ℕ) : run_root_2_10 T5_4 (feed_root_2_10_4 tail) = some tail := by rfl

private def feed_root_2_10_5 (tail : List ℕ) := [0, 3700746717549829478, 3435060640858926566, 9, 3308616623276838206, 9, 9, 9, 0, 5, 3556908073668845422, 5, 4106338877919207214, 5, 5, 1, 5, 5, 5, 3272350968729050758, 5, 0, 2877225436394298934, 3174383111933370366, 3399828131161316718, 2841645221686578518, 3529965785874112078, 3012104360472374654, 9, 2129170862945869390, 1, 1, 2498374154005257542, 1571595304095268862, 2372070306392932350, 2192264592629231614, 2696589737149341542, 2111359004931973118, 0, 9, 1, 1, 0, 3466426937346084374, 3110774302021250454, 9, 1, 3056098084826476542, 2552028778521939966, 1, 1, 1, 1, 1, 1, 0, 9, 9, 5, 3798929703952195046, 4437922692586560550, 9, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 0, 5, 2868738872131459554, 5, 3201925675682691690, 9, 9, 9, 9, 5, 9, 9, 5, 2084391404322167562, 5, 2309553578508819470, 5, 2687944539263473922, 5, 3075201210005854658, 5, 5, 5, 5, 5, 9, 0, 2571553678155078162, 2877798014411160226, 2526516839833733874, 9, 9, 9, 9, 9, 9, 9, 1652643836691749894, 1247495379713809534, 1841961768448957862, 1445653239089102230, 2418432197045295442, 2013107676615784858, 2787551036305652250, 2328359212076243570, 5, 1841592650688371870, 1418632242636504470, 9, 9, 9, 9, 0, 9, 3408642099452557986, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 2930386170447666366, 2696880317179895358, 3691133334294962174, 3227833562691280894, 3745406306446482098, 2235, 4240203559583005618, 2235, 5, 2372612734790409422, 2957583672473034142, 2760053882582212406, 9, 9, 9, 9, 0, 3102564038242380498, 2796459614522903362, 9, 3021278462156819314, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 2235, 1706861183850794814, 2687862702203179006, 2156745225398243326, 2235, 2243, 2243, 2243, 2012949037677813326, 1625797326944140950, 2345994854582558534, 1931891863297617814, 9, 9, 9, 9, 3835707323511576626, 0, 9, 9, 9, 9, 9, 9, 9, 9, 3210749295150560730, 2841585577475827258, 3462519401869203074, 3093408473637447378, 9, 9, 9, 9, 9, 9, 9, 9, 9, 0, 9, 9, 9, 9, 9, 4024717254977398602, 9, 4204332894670981122, 9, 9, 9, 9, 9, 9, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 2243, 2239, 2243, 2243, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 5, 2237900698341613014, 9, 2561481919398186462, 9, 9, 9, 0, 4158618989365141502, 9, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 3528624811185655518, 0, 9, 9, 1, 13, 9, 9, 9, 9, 9, 9, 1, 1, 9, 9, 9, 9, 1, 1, 1, 1, 3682072031188798386, 3299643805236399074, 3915765986358418510, 3564906981212306550, 1, 1, 1, 1, 9, 9, 9, 9, 3564257397472218886, 3154842977171017318, 3618354391760792514, 0, 9, 9, 9, 9, 9, 21, 9, 9, 9, 9, 9, 9, 9, 4051112736705890466, 3745210605945956546, 9, 3915968665865320834, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 3271708526194191354, 9, 2723131698007797134, 9, 9, 9, 9, 9, 9, 5, 2894506280100044294, 3565726989467787150, 3029534776572657566, 2930526675068911134, 9, 0, 9, 9, 9, 9, 9, 9] ++ tail
private theorem ok_root_2_10_5 (tail : List ℕ) : run_root_2_10 T5_5 (feed_root_2_10_5 tail) = some tail := by rfl

private def feed_root_2_10_6 (tail : List ℕ) := [0, 9, 9, 9, 0, 567450427040059206, 1399991203879292926, 1526183717463465734, 0, 9, 9, 9, 9, 9, 0, 9, 1089868404738108878, 756601637226548798, 1643812034784307754, 1896013115407575794, 1508703109459823530, 1751898494384126898, 900312513474083578, 0, 2481312828651400154, 2733188479896398850, 9, 9, 9, 9, 9, 9, 9, 9, 1292529558731255598, 945752018166091630, 1697500822338383846, 1436133714612317966, 2247, 1814832851769175142, 2597834501118454770, 2192721194211433654, 1292530533704797878, 1517709763043577846, 1202431066000986110, 2013018847716887614, 1661825633994132702, 2327856872685423686, 2003729262953344222, 1597842269228375026, 0, 9, 9, 9, 9, 9, 9, 9, 2445365124909336314, 2058125496203356154, 2724262391098304386, 2346065163198982250, 9, 9, 9, 9, 9, 9, 9, 9, 1877022427732891570, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 2239, 2615964009046395106, 3209915689245378714, 2876838059158067546, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 2236945025054619938, 2039099254938430750, 9, 9, 9, 0, 1921789584823990610, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 2277765885289299522, 2083865669001419966, 2785881810153774566, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 3425736133717481778, 3110712506033043930, 3619047389030627802, 3326585774307842666, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 2497880866860341834, 2974796182891535250, 2713842310813317962, 2344952259863186702, 1993768056973503646, 2551853710823738654, 2281778307461467334, 9, 9, 9, 9, 1418506344598551534, 2182559108314705310, 0, 0, 9, 9, 9, 9, 9, 9, 9, 9, 0, 9] ++ tail
private theorem ok_root_2_10_6 (tail : List ℕ) : run_root_2_10 T5_6 (feed_root_2_10_6 tail) = some tail := by rfl

private def feed_root_2_10_7 (tail : List ℕ) := [0] ++ tail
private theorem ok_root_2_10_7 (tail : List ℕ) : run_root_2_10 T5_7 (feed_root_2_10_7 tail) = some tail := by rfl

private def feed_root_2_10_8 (tail : List ℕ) := [] ++ tail
private theorem ok_root_2_10_8 (tail : List ℕ) : run_root_2_10 T5_8 (feed_root_2_10_8 tail) = some tail := by rfl

private def feed_root_2_10_9 (tail : List ℕ) := [] ++ tail
private theorem ok_root_2_10_9 (tail : List ℕ) : run_root_2_10 T5_9 (feed_root_2_10_9 tail) = some tail := by rfl

private def feed_root_2_10_10 (tail : List ℕ) := [] ++ tail
private theorem ok_root_2_10_10 (tail : List ℕ) : run_root_2_10 T5_10 (feed_root_2_10_10 tail) = some tail := by rfl

private def feed_root_2_10_11 (tail : List ℕ) := [] ++ tail
private theorem ok_root_2_10_11 (tail : List ℕ) : run_root_2_10 T5_11 (feed_root_2_10_11 tail) = some tail := by rfl

private def feed_root_2_10 (tail : List ℕ) := (feed_root_2_10_0 (feed_root_2_10_1 (feed_root_2_10_2 (feed_root_2_10_3 (feed_root_2_10_4 (feed_root_2_10_5 (feed_root_2_10_6 (feed_root_2_10_7 (feed_root_2_10_8 (feed_root_2_10_9 (feed_root_2_10_10 (feed_root_2_10_11 tail))))))))))))
private theorem ok_root_2_10 (tail : List ℕ) : run_root_2 T4_10 (feed_root_2_10 tail) = some tail := by
  have h12 : allH [] run_root_2_10 tail = some tail := rfl
  have h11 := prepend (f := run_root_2_10) (ok_root_2_10_11 _) h12
  have h10 := prepend (f := run_root_2_10) (ok_root_2_10_10 _) h11
  have h9 := prepend (f := run_root_2_10) (ok_root_2_10_9 _) h10
  have h8 := prepend (f := run_root_2_10) (ok_root_2_10_8 _) h9
  have h7 := prepend (f := run_root_2_10) (ok_root_2_10_7 _) h8
  have h6 := prepend (f := run_root_2_10) (ok_root_2_10_6 _) h7
  have h5 := prepend (f := run_root_2_10) (ok_root_2_10_5 _) h6
  have h4 := prepend (f := run_root_2_10) (ok_root_2_10_4 _) h5
  have h3 := prepend (f := run_root_2_10) (ok_root_2_10_3 _) h4
  have h2 := prepend (f := run_root_2_10) (ok_root_2_10_2 _) h3
  have h1 := prepend (f := run_root_2_10) (ok_root_2_10_1 _) h2
  have h0 := prepend (f := run_root_2_10) (ok_root_2_10_0 _) h1
  exact h0

private def feed_root_2_11 (tail : List ℕ) := [4216206564045606910, 0, 9, 3416236001475842046, 3055641391685692670, 2966176260836617766, 9, 0, 9, 0, 1, 9, 9, 2200505402934025190, 2407650836695493942, 0, 9, 1, 9, 9, 9, 9, 9, 9, 9, 9, 1409477154641477078, 2776761425625533298, 1417723492797594986] ++ tail
private theorem ok_root_2_11 (tail : List ℕ) : run_root_2 T4_11 (feed_root_2_11 tail) = some tail := by rfl

private def feed_root_2 (tail : List ℕ) := (feed_root_2_0 (feed_root_2_1 (feed_root_2_2 (feed_root_2_3 (feed_root_2_4 (feed_root_2_5 (feed_root_2_6 (feed_root_2_7 (feed_root_2_8 (feed_root_2_9 (feed_root_2_10 (feed_root_2_11 tail))))))))))))
private theorem ok_root_2 (tail : List ℕ) : run_root T3_2 (feed_root_2 tail) = some tail := by
  have h12 : allH [] run_root_2 tail = some tail := rfl
  have h11 := prepend (f := run_root_2) (ok_root_2_11 _) h12
  have h10 := prepend (f := run_root_2) (ok_root_2_10 _) h11
  have h9 := prepend (f := run_root_2) (ok_root_2_9 _) h10
  have h8 := prepend (f := run_root_2) (ok_root_2_8 _) h9
  have h7 := prepend (f := run_root_2) (ok_root_2_7 _) h8
  have h6 := prepend (f := run_root_2) (ok_root_2_6 _) h7
  have h5 := prepend (f := run_root_2) (ok_root_2_5 _) h6
  have h4 := prepend (f := run_root_2) (ok_root_2_4 _) h5
  have h3 := prepend (f := run_root_2) (ok_root_2_3 _) h4
  have h2 := prepend (f := run_root_2) (ok_root_2_2 _) h3
  have h1 := prepend (f := run_root_2) (ok_root_2_1 _) h2
  have h0 := prepend (f := run_root_2) (ok_root_2_0 _) h1
  exact h0

private noncomputable def run_root_3 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_8.v).add T2_11.v).add T3_3.v).add v.v) T1_8 T2_11 T3_3 v L5

private def feed_root_3_0 (tail : List ℕ) := [0, 0] ++ tail
private theorem ok_root_3_0 (tail : List ℕ) : run_root_3 T4_0 (feed_root_3_0 tail) = some tail := by rfl

private def feed_root_3_1 (tail : List ℕ) := [] ++ tail
private theorem ok_root_3_1 (tail : List ℕ) : run_root_3 T4_1 (feed_root_3_1 tail) = some tail := by rfl

private def feed_root_3_2 (tail : List ℕ) := [] ++ tail
private theorem ok_root_3_2 (tail : List ℕ) : run_root_3 T4_2 (feed_root_3_2 tail) = some tail := by rfl

private def feed_root_3_3 (tail : List ℕ) := [] ++ tail
private theorem ok_root_3_3 (tail : List ℕ) : run_root_3 T4_3 (feed_root_3_3 tail) = some tail := by rfl

private def feed_root_3_4 (tail : List ℕ) := [] ++ tail
private theorem ok_root_3_4 (tail : List ℕ) : run_root_3 T4_4 (feed_root_3_4 tail) = some tail := by rfl

private def feed_root_3_5 (tail : List ℕ) := [] ++ tail
private theorem ok_root_3_5 (tail : List ℕ) : run_root_3 T4_5 (feed_root_3_5 tail) = some tail := by rfl

private def feed_root_3_6 (tail : List ℕ) := [] ++ tail
private theorem ok_root_3_6 (tail : List ℕ) : run_root_3 T4_6 (feed_root_3_6 tail) = some tail := by rfl

private def feed_root_3_7 (tail : List ℕ) := [] ++ tail
private theorem ok_root_3_7 (tail : List ℕ) : run_root_3 T4_7 (feed_root_3_7 tail) = some tail := by rfl

private def feed_root_3_8 (tail : List ℕ) := [] ++ tail
private theorem ok_root_3_8 (tail : List ℕ) : run_root_3 T4_8 (feed_root_3_8 tail) = some tail := by rfl

private def feed_root_3_9 (tail : List ℕ) := [0, 2031123213166850494, 2128771300133115418, 0] ++ tail
private theorem ok_root_3_9 (tail : List ℕ) : run_root_3 T4_9 (feed_root_3_9 tail) = some tail := by rfl

private def feed_root_3_10 (tail : List ℕ) := [0, 0, 9, 9, 9, 0, 9, 9, 9, 9, 9, 0, 9, 9, 9, 9, 9, 9, 0, 9, 9, 9, 9, 2966168203479299690, 2624052652236216042, 9, 9, 9, 9, 9, 9, 0, 9, 9, 9, 2371938802105644962, 2173833023260907594, 9, 9, 9, 9, 9, 9, 9, 0, 9, 9, 9, 9, 9, 9, 9, 9, 3037926429706762314, 2767938918555121762, 3118762284062685618, 2884847593344711074, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 2542899494286481586, 2371859319440881938, 5, 9, 9, 2857931677545896042, 5, 9, 9, 9, 9, 9, 9, 9, 9, 2686769319470871762, 2569816183179679250, 0, 0, 9, 9, 9, 9, 9, 9, 5, 9, 9, 9, 9, 9, 9, 9, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 0, 9, 9, 9, 9, 9, 9, 0, 9, 9, 9, 2146539124570069034, 2290478511044270330, 2524867950267553578, 9, 2497732037653600322, 2479954867367892962, 0, 9, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 2497898931492919298, 0] ++ tail
private theorem ok_root_3_10 (tail : List ℕ) : run_root_3 T4_10 (feed_root_3_10 tail) = some tail := by rfl

private def feed_root_3_11 (tail : List ℕ) := [0, 2776330863744232098, 9, 0, 9, 2849118146955970834, 2894312472904210402, 3038656204779816738, 0, 9, 9, 9, 0, 9, 5, 9, 5, 0, 9, 9, 9, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 3285235260203203046, 9, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 0, 9, 9, 9, 9, 0, 2948452193527531698, 3029587295435036570, 3210086878052357962, 3273119861037963034, 2173545377909308010, 3438357811132626774, 2588041189705078946, 1364586384470412066, 2596890136594667906, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 5, 5, 9, 9, 9, 5, 9, 9, 9, 2723122652808010082, 9, 9, 9, 2840233895435237538, 0, 9, 9, 3074693351215224962, 9, 5, 9, 2768264090528938202, 0, 9, 9, 3191751774334601306, 5, 5, 2993250746829379746, 2939304119345707218, 2078908213515246054, 0] ++ tail
private theorem ok_root_3_11 (tail : List ℕ) : run_root_3 T4_11 (feed_root_3_11 tail) = some tail := by rfl

private def feed_root_3 (tail : List ℕ) := (feed_root_3_0 (feed_root_3_1 (feed_root_3_2 (feed_root_3_3 (feed_root_3_4 (feed_root_3_5 (feed_root_3_6 (feed_root_3_7 (feed_root_3_8 (feed_root_3_9 (feed_root_3_10 (feed_root_3_11 tail))))))))))))
private theorem ok_root_3 (tail : List ℕ) : run_root T3_3 (feed_root_3 tail) = some tail := by
  have h12 : allH [] run_root_3 tail = some tail := rfl
  have h11 := prepend (f := run_root_3) (ok_root_3_11 _) h12
  have h10 := prepend (f := run_root_3) (ok_root_3_10 _) h11
  have h9 := prepend (f := run_root_3) (ok_root_3_9 _) h10
  have h8 := prepend (f := run_root_3) (ok_root_3_8 _) h9
  have h7 := prepend (f := run_root_3) (ok_root_3_7 _) h8
  have h6 := prepend (f := run_root_3) (ok_root_3_6 _) h7
  have h5 := prepend (f := run_root_3) (ok_root_3_5 _) h6
  have h4 := prepend (f := run_root_3) (ok_root_3_4 _) h5
  have h3 := prepend (f := run_root_3) (ok_root_3_3 _) h4
  have h2 := prepend (f := run_root_3) (ok_root_3_2 _) h3
  have h1 := prepend (f := run_root_3) (ok_root_3_1 _) h2
  have h0 := prepend (f := run_root_3) (ok_root_3_0 _) h1
  exact h0

private noncomputable def run_root_4 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_8.v).add T2_11.v).add T3_4.v).add v.v) T1_8 T2_11 T3_4 v L5

private def feed_root_4_0 (tail : List ℕ) := [0, 0] ++ tail
private theorem ok_root_4_0 (tail : List ℕ) : run_root_4 T4_0 (feed_root_4_0 tail) = some tail := by rfl

private def feed_root_4_1 (tail : List ℕ) := [] ++ tail
private theorem ok_root_4_1 (tail : List ℕ) : run_root_4 T4_1 (feed_root_4_1 tail) = some tail := by rfl

private def feed_root_4_2 (tail : List ℕ) := [] ++ tail
private theorem ok_root_4_2 (tail : List ℕ) : run_root_4 T4_2 (feed_root_4_2 tail) = some tail := by rfl

private def feed_root_4_3 (tail : List ℕ) := [] ++ tail
private theorem ok_root_4_3 (tail : List ℕ) : run_root_4 T4_3 (feed_root_4_3 tail) = some tail := by rfl

private def feed_root_4_4 (tail : List ℕ) := [] ++ tail
private theorem ok_root_4_4 (tail : List ℕ) : run_root_4 T4_4 (feed_root_4_4 tail) = some tail := by rfl

private def feed_root_4_5 (tail : List ℕ) := [] ++ tail
private theorem ok_root_4_5 (tail : List ℕ) : run_root_4 T4_5 (feed_root_4_5 tail) = some tail := by rfl

private def feed_root_4_6 (tail : List ℕ) := [] ++ tail
private theorem ok_root_4_6 (tail : List ℕ) : run_root_4 T4_6 (feed_root_4_6 tail) = some tail := by rfl

private def feed_root_4_7 (tail : List ℕ) := [1543182105942295786] ++ tail
private theorem ok_root_4_7 (tail : List ℕ) : run_root_4 T4_7 (feed_root_4_7 tail) = some tail := by rfl

private def feed_root_4_8 (tail : List ℕ) := [2586134907338107506, 0] ++ tail
private theorem ok_root_4_8 (tail : List ℕ) : run_root_4 T4_8 (feed_root_4_8 tail) = some tail := by rfl

private def feed_root_4_9 (tail : List ℕ) := [0, 0, 400777546019462718, 2075075077831052486, 0] ++ tail
private theorem ok_root_4_9 (tail : List ℕ) : run_root_4 T4_9 (feed_root_4_9 tail) = some tail := by rfl

private def feed_root_4_10 (tail : List ℕ) := [0, 2750145049437049590, 0, 9, 9, 9, 3182885458597132082, 9, 3336043107609011994, 3128710639501088282, 3290989459019826978, 9, 3466731111225820954, 9, 9, 2705117540018263538, 2741225261356078882, 9, 9, 9, 2966396515350877898, 9, 2741075933933229698, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 0, 3363297084578994170, 9, 3502812195176671362, 3417384402306197554, 3254908220449221090, 0, 9, 9, 9, 9, 3620107833634883594, 17, 3701199534897399490, 3629379057413744730, 3539350637308963894, 9, 2714405570004441074, 9, 2975456224875563106, 1, 0, 9, 9, 9, 9, 0, 9, 9, 9, 9, 9, 9, 9, 9, 2966971955068782818, 9, 9, 9, 3129057741577390274, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 576373470551023614, 1233256674222079998, 2075460144294129262] ++ tail
private theorem ok_root_4_10 (tail : List ℕ) : run_root_4 T4_10 (feed_root_4_10 tail) = some tail := by rfl

private noncomputable def run_root_4_11 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_8.v).add T2_11.v).add T3_4.v).add T4_11.v).add v.v) T1_8 T2_11 T3_4 T4_11 v

private def feed_root_4_11_0 (tail : List ℕ) := [] ++ tail
private theorem ok_root_4_11_0 (tail : List ℕ) : run_root_4_11 T5_0 (feed_root_4_11_0 tail) = some tail := by rfl

private def feed_root_4_11_1 (tail : List ℕ) := [] ++ tail
private theorem ok_root_4_11_1 (tail : List ℕ) : run_root_4_11 T5_1 (feed_root_4_11_1 tail) = some tail := by rfl

private def feed_root_4_11_2 (tail : List ℕ) := [] ++ tail
private theorem ok_root_4_11_2 (tail : List ℕ) : run_root_4_11 T5_2 (feed_root_4_11_2 tail) = some tail := by rfl

private def feed_root_4_11_3 (tail : List ℕ) := [] ++ tail
private theorem ok_root_4_11_3 (tail : List ℕ) : run_root_4_11 T5_3 (feed_root_4_11_3 tail) = some tail := by rfl

private def feed_root_4_11_4 (tail : List ℕ) := [] ++ tail
private theorem ok_root_4_11_4 (tail : List ℕ) : run_root_4_11 T5_4 (feed_root_4_11_4 tail) = some tail := by rfl

private def feed_root_4_11_5 (tail : List ℕ) := [] ++ tail
private theorem ok_root_4_11_5 (tail : List ℕ) : run_root_4_11 T5_5 (feed_root_4_11_5 tail) = some tail := by rfl

private def feed_root_4_11_6 (tail : List ℕ) := [0, 2695987410209650010] ++ tail
private theorem ok_root_4_11_6 (tail : List ℕ) : run_root_4_11 T5_6 (feed_root_4_11_6 tail) = some tail := by rfl

private def feed_root_4_11_7 (tail : List ℕ) := [0, 3381302828729407314, 3610995257357756146, 3228066745024812250, 3485017578734204442, 3539307305385890422, 3962987356632757474, 0, 3665029751282550298, 3818143462779110786, 1, 3782290536080901514, 1, 4124818717717513338, 3989482661837669578, 4449086875959608142, 4611540990584525462, 0, 9, 9, 5, 9, 3420114632621160550, 0, 9, 9, 9, 9, 0, 9, 9, 9, 9, 9, 9, 1, 9, 9, 1, 9, 9, 9, 3011335514083203002, 9, 9, 9, 9, 9, 2993391553037342562, 9, 9, 0, 9, 9, 3200794140781647842, 9, 3209854176724064114, 3353969373389911730, 3363068588024051554, 9, 3065782943343482882, 3209880556413171578, 3183003741996587002, 9, 3218962591178016562, 3399106584862881290, 3381214988058343130, 9, 2795303271889336442, 2957362498320398402, 5, 9, 9, 3119492170805155610, 3047504687813392370, 9, 2714308916060289122, 2912405735603353586, 2795426245393012858, 9, 9, 3101583419901195922, 2984577524231837570, 0, 3362976564054693570, 1, 3182410864711120570, 3110458591861249874, 5, 3425710737576170626, 0, 3381118145135834946, 3655925752055264562, 3683149045778765378, 5, 5, 3038515054974916586, 2930604151986944146, 5, 3299715157528638962, 3182761840848983858, 5, 5, 3083666328171344406, 0, 9, 3353987042885277362, 3547650648725173586, 3547711877778937442, 9, 3772812831749182866, 9, 3399141863724074570, 3655873473713149010, 3619941081530054034, 9, 3583789585885103506, 3944104030253470398, 3917134856859927658, 9, 9, 3326613910638122426, 3236585623677884162, 9, 9, 3466119817121281594, 9, 9, 3362783556814558410, 0, 9, 9, 3952736699770402114, 3817663581788862042, 9, 9, 4168848089621664778, 4042755799795660082, 9, 3592730350586017354, 3961893595815113922, 3781810869838919170, 9, 3817848939691988266, 4223032203026920286, 4051939097004307618, 9, 9, 5, 5, 9, 9, 4060524315722454098, 3880397639345919402, 9, 9, 3799561827939398946, 3547412716127229586, 9, 9, 4087695661816247206, 3844527378159596834, 9, 9, 3673444184921305878, 0, 9, 9, 21, 4249833614997992482, 9, 21, 9, 9, 4457149221064421910, 4313051350296752990, 9, 9, 4547141997235032646, 9, 9, 9, 4114453084732281994, 9, 4330494131609138070, 9, 9, 4357806309680509502, 4141633252688868302, 9, 9, 9, 4411708733360878238, 0, 0, 4061302658285646454, 4088473141091177530, 4610741396238144038, 3574187980337338066, 3727469375947232006, 4468710295304402278, 3826054874982773818, 4150534821518283542] ++ tail
private theorem ok_root_4_11_7 (tail : List ℕ) : run_root_4_11 T5_7 (feed_root_4_11_7 tail) = some tail := by rfl

private def feed_root_4_11_8 (tail : List ℕ) := [0, 4052619561557313794, 3683605850119804770, 0, 3728229220085614338, 3899330984762205842, 13, 3809522789105993394, 4269276120197547514, 4043710167297508898, 4080116457581832250, 4611479580856435994, 3944612318979344378, 3417418484066273946, 3755012534460311538, 2867681352092145754, 3200600463526394162, 0, 3173943800543442970, 3129048601887512578, 3327417511903975402, 2831419875219732610, 2948548254766618834, 2705433520761919618, 2795593070512822418, 0, 2993886895911303362, 0, 3327048707357063058, 3246168120916818122, 3574860490611070866, 3484626444652316458, 3426197928600864922, 3808911486411216650, 13, 3318208719768905570, 3138328097773701378, 3593112452351465218, 3345651160155470114, 3520835681837057770, 3372427540804741338, 0, 4340446133474284682, 4277509546734646738, 4610591321532929050, 21, 4484569842765296874, 13, 4421757414939763686, 4313881571769705818, 4610793898052326270, 4475843560393135402, 4610829670692012790, 4574976301595493434, 21, 4610723306171061298, 4079039674922071346, 3953008816013342338, 4376188885671687362, 4277179409778906714, 4250097480608486498, 4160060273001313698, 4574233160584811478, 4529222942705014098, 4115275373400306858, 3926264475567601202, 4430465375233438730, 4286507829637387738, 4322362006170444734, 4187359171033670946, 4610455733710033686, 4610591424544879762, 3854566713931393306, 2984489589071329290, 2804459609588496698, 3146592409420675138, 2966606088280521218, 3155529746737092522, 2984454215720614186, 3380559842337150938, 3227480778341800482, 2894549649588271098, 2570461656634194322, 0, 3466514760839092130, 3236927515959810306, 3646587947693307818, 3673610146752616106, 3462002141780523018, 3889668184520439434, 3673573983128533058, 3363130027531245458, 3039019941265496386, 3547715601515927426, 3174065773378976138, 3610753433519412850, 3309139385222699042, 3844852262370752042, 3538743191496456250, 3254687386117314594, 2966527009342765458, 5, 5, 3466259979084191538, 3191584025797572786, 3655234876501432106, 5, 3092751463902124082, 2678538646008044034, 3245750306498795586, 2786532076793223810, 3344847696076994322, 2957634511484360946, 3556349387724134114, 3128612383534954810, 2669672021032892978, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 0, 9, 1, 3236875100178733226, 1, 9, 1, 3443917735303878642, 1, 9, 9, 2984977158053599514, 2255709964803996766, 9, 9, 3255061447703439410, 2570777521413987210, 9, 1, 9, 1, 9, 1, 9, 1, 9, 1, 2570430698510006786, 1, 9, 9, 9, 1, 0, 3862682350948537794, 3682573176563783458, 4123732443179660658, 3952630283366143778, 4042729759408690418, 3889615820278888010, 4348780710786077826, 4222653004659873314, 3853860067215504730, 3583740464344520450, 4141958162669794514, 3889852739265058514, 4078943506309084258, 3862831953249138170, 4412033656226673582, 4231924318633186706, 9, 3425639462593959882, 3916285548552812050, 3655058662591821818, 9, 3646157725114062586, 4168311433458357530, 3952058992586364674, 3610445948220814834, 3245715598867757018, 3880441697120351626, 3493175555581048802, 3853517406134752498, 1979, 4186493241202848842, 1979, 0, 3398924980761319698, 13, 13, 3655454486769014834, 1, 3808259682435233938, 3156086980089321850, 2318364252503800918, 3209782309472999850, 13, 3484660946124896354, 2660576251331484702, 3763601918068955306, 2659964923650710418, 3056378962125838818, 1, 3092055512066292306, 13, 3317376866208971034, 1, 3389003031134599578, 1, 2660379008884570794, 1, 2768121682542418762, 1, 1979, 1, 3236153219398761050, 2065076356424220094, 0, 2931610316794457246, 13, 1, 1, 2038881591063703206, 0, 3872352414358378122, 4556776412307281194, 3502481101789268162, 5, 3997050664797526130, 3416992276088207266, 2687259200135281226, 3308140222641534874, 0, 4384650512562124082, 3961250128563533658, 4609628475882411050, 4276264848469259866, 4592080063960118282, 4024573202154813138, 4429422532075975778, 3789858256700905242, 4609813503165477702, 4591789449519559994, 4609320656171791190, 4329982417352783290, 4005952637689132570, 5, 4284929773097973002, 3852478243722491738, 4141236651307300130, 3537701026809247738, 3978570366321685874, 3451604722971047962, 4555286655564510118, 3960687848700507826, 4329534787170595874, 3797986370790618874, 0, 13, 3110184148882913666, 3546804614214539442, 13, 13, 13, 3325451070724897242, 2749517946651744994, 13, 13, 3181432536618236490, 2199665376444808414, 3099848740211431970, 4023157032633644674, 2920012619134810730, 2136870069105069154] ++ tail
private theorem ok_root_4_11_8 (tail : List ℕ) : run_root_4_11 T5_8 (feed_root_4_11_8 tail) = some tail := by rfl

private def feed_root_4_11_9 (tail : List ℕ) := [0] ++ tail
private theorem ok_root_4_11_9 (tail : List ℕ) : run_root_4_11 T5_9 (feed_root_4_11_9 tail) = some tail := by rfl

private def feed_root_4_11_10 (tail : List ℕ) := [] ++ tail
private theorem ok_root_4_11_10 (tail : List ℕ) : run_root_4_11 T5_10 (feed_root_4_11_10 tail) = some tail := by rfl

private def feed_root_4_11_11 (tail : List ℕ) := [] ++ tail
private theorem ok_root_4_11_11 (tail : List ℕ) : run_root_4_11 T5_11 (feed_root_4_11_11 tail) = some tail := by rfl

private def feed_root_4_11 (tail : List ℕ) := (feed_root_4_11_0 (feed_root_4_11_1 (feed_root_4_11_2 (feed_root_4_11_3 (feed_root_4_11_4 (feed_root_4_11_5 (feed_root_4_11_6 (feed_root_4_11_7 (feed_root_4_11_8 (feed_root_4_11_9 (feed_root_4_11_10 (feed_root_4_11_11 tail))))))))))))
private theorem ok_root_4_11 (tail : List ℕ) : run_root_4 T4_11 (feed_root_4_11 tail) = some tail := by
  have h12 : allH [] run_root_4_11 tail = some tail := rfl
  have h11 := prepend (f := run_root_4_11) (ok_root_4_11_11 _) h12
  have h10 := prepend (f := run_root_4_11) (ok_root_4_11_10 _) h11
  have h9 := prepend (f := run_root_4_11) (ok_root_4_11_9 _) h10
  have h8 := prepend (f := run_root_4_11) (ok_root_4_11_8 _) h9
  have h7 := prepend (f := run_root_4_11) (ok_root_4_11_7 _) h8
  have h6 := prepend (f := run_root_4_11) (ok_root_4_11_6 _) h7
  have h5 := prepend (f := run_root_4_11) (ok_root_4_11_5 _) h6
  have h4 := prepend (f := run_root_4_11) (ok_root_4_11_4 _) h5
  have h3 := prepend (f := run_root_4_11) (ok_root_4_11_3 _) h4
  have h2 := prepend (f := run_root_4_11) (ok_root_4_11_2 _) h3
  have h1 := prepend (f := run_root_4_11) (ok_root_4_11_1 _) h2
  have h0 := prepend (f := run_root_4_11) (ok_root_4_11_0 _) h1
  exact h0

private def feed_root_4 (tail : List ℕ) := (feed_root_4_0 (feed_root_4_1 (feed_root_4_2 (feed_root_4_3 (feed_root_4_4 (feed_root_4_5 (feed_root_4_6 (feed_root_4_7 (feed_root_4_8 (feed_root_4_9 (feed_root_4_10 (feed_root_4_11 tail))))))))))))
private theorem ok_root_4 (tail : List ℕ) : run_root T3_4 (feed_root_4 tail) = some tail := by
  have h12 : allH [] run_root_4 tail = some tail := rfl
  have h11 := prepend (f := run_root_4) (ok_root_4_11 _) h12
  have h10 := prepend (f := run_root_4) (ok_root_4_10 _) h11
  have h9 := prepend (f := run_root_4) (ok_root_4_9 _) h10
  have h8 := prepend (f := run_root_4) (ok_root_4_8 _) h9
  have h7 := prepend (f := run_root_4) (ok_root_4_7 _) h8
  have h6 := prepend (f := run_root_4) (ok_root_4_6 _) h7
  have h5 := prepend (f := run_root_4) (ok_root_4_5 _) h6
  have h4 := prepend (f := run_root_4) (ok_root_4_4 _) h5
  have h3 := prepend (f := run_root_4) (ok_root_4_3 _) h4
  have h2 := prepend (f := run_root_4) (ok_root_4_2 _) h3
  have h1 := prepend (f := run_root_4) (ok_root_4_1 _) h2
  have h0 := prepend (f := run_root_4) (ok_root_4_0 _) h1
  exact h0

private noncomputable def run_root_5 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_8.v).add T2_11.v).add T3_5.v).add v.v) T1_8 T2_11 T3_5 v L5

private def feed_root_5_0 (tail : List ℕ) := [0] ++ tail
private theorem ok_root_5_0 (tail : List ℕ) : run_root_5 T4_0 (feed_root_5_0 tail) = some tail := by rfl

private def feed_root_5_1 (tail : List ℕ) := [] ++ tail
private theorem ok_root_5_1 (tail : List ℕ) : run_root_5 T4_1 (feed_root_5_1 tail) = some tail := by rfl

private def feed_root_5_2 (tail : List ℕ) := [3098482859576027898, 0] ++ tail
private theorem ok_root_5_2 (tail : List ℕ) : run_root_5 T4_2 (feed_root_5_2 tail) = some tail := by rfl

private def feed_root_5_3 (tail : List ℕ) := [0, 0, 3616398590091683370] ++ tail
private theorem ok_root_5_3 (tail : List ℕ) : run_root_5 T4_3 (feed_root_5_3 tail) = some tail := by rfl

private def feed_root_5_4 (tail : List ℕ) := [] ++ tail
private theorem ok_root_5_4 (tail : List ℕ) : run_root_5 T4_4 (feed_root_5_4 tail) = some tail := by rfl

private def feed_root_5_5 (tail : List ℕ) := [] ++ tail
private theorem ok_root_5_5 (tail : List ℕ) : run_root_5 T4_5 (feed_root_5_5 tail) = some tail := by rfl

private def feed_root_5_6 (tail : List ℕ) := [] ++ tail
private theorem ok_root_5_6 (tail : List ℕ) : run_root_5 T4_6 (feed_root_5_6 tail) = some tail := by rfl

private def feed_root_5_7 (tail : List ℕ) := [] ++ tail
private theorem ok_root_5_7 (tail : List ℕ) : run_root_5 T4_7 (feed_root_5_7 tail) = some tail := by rfl

private def feed_root_5_8 (tail : List ℕ) := [2490499377750768266, 0, 0, 1334529605957505022] ++ tail
private theorem ok_root_5_8 (tail : List ℕ) : run_root_5 T4_8 (feed_root_5_8 tail) = some tail := by rfl

private def feed_root_5_9 (tail : List ℕ) := [2252440929024831486, 9, 0, 9, 1877022797098159526, 683726092726308862, 0] ++ tail
private theorem ok_root_5_9 (tail : List ℕ) : run_root_5 T4_9 (feed_root_5_9 tail) = some tail := by rfl

private def feed_root_5_10 (tail : List ℕ) := [0, 9, 3426071214180313002, 9, 3574852832683214818, 9, 9, 0, 9, 9, 3583789216517327138, 3647085253364747186, 3218963097982847578, 3011938201072094334, 4611115633986800286, 3584264016560512430, 9, 2931023035849878686, 3746103967731436346, 3638333935374868102, 9, 3137427636405045466, 2984357682034944890, 9, 9, 0, 9, 9, 9, 9, 9, 9, 9, 9, 3282092365545990362, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 0, 1, 1, 1, 9, 2868015917158083530, 9, 3011911529325399230, 1, 1, 1, 1, 9, 1, 1, 9, 9, 0, 9, 9, 0, 1, 1, 1, 1, 0, 2183574567691190270, 2462691389093003262, 1, 1, 1, 1, 1044048453448585214, 1] ++ tail
private theorem ok_root_5_10 (tail : List ℕ) : run_root_5 T4_10 (feed_root_5_10 tail) = some tail := by rfl

private noncomputable def run_root_5_11 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_8.v).add T2_11.v).add T3_5.v).add T4_11.v).add v.v) T1_8 T2_11 T3_5 T4_11 v

private def feed_root_5_11_0 (tail : List ℕ) := [] ++ tail
private theorem ok_root_5_11_0 (tail : List ℕ) : run_root_5_11 T5_0 (feed_root_5_11_0 tail) = some tail := by rfl

private def feed_root_5_11_1 (tail : List ℕ) := [] ++ tail
private theorem ok_root_5_11_1 (tail : List ℕ) : run_root_5_11 T5_1 (feed_root_5_11_1 tail) = some tail := by rfl

private def feed_root_5_11_2 (tail : List ℕ) := [] ++ tail
private theorem ok_root_5_11_2 (tail : List ℕ) : run_root_5_11 T5_2 (feed_root_5_11_2 tail) = some tail := by rfl

private def feed_root_5_11_3 (tail : List ℕ) := [] ++ tail
private theorem ok_root_5_11_3 (tail : List ℕ) : run_root_5_11 T5_3 (feed_root_5_11_3 tail) = some tail := by rfl

private def feed_root_5_11_4 (tail : List ℕ) := [] ++ tail
private theorem ok_root_5_11_4 (tail : List ℕ) : run_root_5_11 T5_4 (feed_root_5_11_4 tail) = some tail := by rfl

private def feed_root_5_11_5 (tail : List ℕ) := [] ++ tail
private theorem ok_root_5_11_5 (tail : List ℕ) : run_root_5_11 T5_5 (feed_root_5_11_5 tail) = some tail := by rfl

private def feed_root_5_11_6 (tail : List ℕ) := [] ++ tail
private theorem ok_root_5_11_6 (tail : List ℕ) : run_root_5_11 T5_6 (feed_root_5_11_6 tail) = some tail := by rfl

private def feed_root_5_11_7 (tail : List ℕ) := [0, 0, 4196622028216091770, 0, 9, 3772874971335509306, 4250238724902544326, 9, 9, 3853324261455385738, 0, 4609084445410538030] ++ tail
private theorem ok_root_5_11_7 (tail : List ℕ) : run_root_5_11 T5_7 (feed_root_5_11_7 tail) = some tail := by rfl

private def feed_root_5_11_8 (tail : List ℕ) := [0, 4340515909512022554, 0, 4070371172492633730, 4187648823627622474, 4430597127649020130, 4286843184977421834, 4386255962594093162, 4611040300534801730, 4521081867257890850, 4556918674238924410, 4611146068155066682, 4610582672414378226, 4016476399036489094, 4385107464125360426, 4610385442834447338, 4277250355110092614, 3546806034816109186, 3546488039975628798, 0, 3646633031964092178, 3610665369509554370, 4087870952316069618, 4214032369640815018, 3808534083339413354, 3826530494525729114, 4609566550992276218, 3736903108402824906, 0, 9, 3800233805637150698, 4268432382462293506, 4007354849819719738, 9, 3998242896178095978, 4439437458835146114, 4376544620632344490, 3998568922850108914, 3683685805020399706, 4322889252060243370, 4071161708476237986, 4196613189173200234, 3962750965775337394, 4556927178274817282, 4449253366071125978, 9, 1, 3925908422778803882, 3673816133384034538, 9, 1, 4105911880838559282, 1, 9, 3201405185778223386, 3899216940495423114, 3462683701549861290, 9, 9, 4133246057732097522, 3800216548457974026, 0, 21, 21, 4610767969342661566, 21, 21, 21, 4340090132225062130, 4610059415670256818, 21, 4511429833794642686, 4430421862919300170, 21, 4610297236707972102, 4610403378016281534, 21, 0, 4610643806016296418, 4610375954851763594, 4177941880357525514, 4611013559867606386, 3800233248121399458, 4610626154279110034, 4610670993485538578, 4403715597979150354, 4610296833534231858, 4051770722730117170, 4250052731344426666, 3664478746111744330, 4393833187176511202, 4475021864178341410, 4123661189940394234, 4609716016081565274, 3834911845080422722, 4277448403579733594, 3565922921827076602, 4610428241800623682, 3398652019629484482, 4574462013621380514, 4250355715667585450, 4610015444171957706, 3889289292231264650, 3961876630693078826, 0, 9, 4178228783526586154, 21, 4610498988266555234, 1, 9, 4214776949464868698, 4610715613665527002, 4610996422947129218, 5, 5, 21, 4610535130834347938, 9, 1, 4258867339970110970, 1, 9, 1, 9, 1, 9, 9, 4340222799468881306, 4124177028127729866, 9, 9, 4556158370538677642, 4475049210233407754, 4610042807105726114, 0, 4610085194449233874, 21, 4610507819448272834, 4609979599133419514, 4610033363235563498, 4609857449060619762, 4609698183117134066, 4257827997529495898, 1, 4610130579066160514, 4610147213516278122, 4609628884439852474, 4573352650403908034, 21, 4609479385141881242, 4608696022496184842, 9, 3164352082009344354, 3654883784399230954, 3546647185451170546, 9, 3362097272579713554, 4067837914882678086, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 0, 9, 1, 9, 1, 9, 1, 9, 1, 9, 9, 3011414627379334454, 2894808331173333714, 9, 9, 2007, 2826283034508607486, 9, 1, 9, 1, 9, 9, 9, 1, 9, 9, 9, 1, 9, 9, 9, 1, 0, 9, 4087633668258231714, 4537782576302576582, 4465636536003319122, 21, 4258603525899310378, 4609488129135072490, 4276996542955479966, 4105868252560745754, 4610025188983296734, 4546947907663049858, 4448010372471718678, 4339879760431555714, 21, 4609690834536920098, 9, 3862154791525774930, 4393289328025629778, 4231000952204629554, 9, 9, 4509863751280670122, 9, 1979, 4474512785999868750, 1979, 9, 4069259403028632914, 4609365971708465894, 4609084127247373498, 0, 3898446797025597314, 1, 4249339869953783754, 1, 4132396723655341826, 1, 4609241061124962114, 3663273681779104426, 1979, 3137812675995900950, 4348771017044957066, 3037985817306028930, 2003, 2007, 2003, 3546373605630893018, 3564819999534807162, 1, 3699382201436076290, 1, 3816696368038811674, 1, 4014159426855368882, 1, 1979, 2263481304399658742, 3762564520141126010, 2361742185750789734, 2007, 2668049262129422174, 4347302808244934882, 2775013473824604158, 9, 0, 9, 1, 9, 1, 9, 1, 9, 1, 9, 9, 9, 3502139723556940378, 9, 9, 9, 3816829237145332466, 9, 9, 9, 1, 9, 1, 9, 9, 9, 1, 9, 9, 9, 1, 4248735142751307786, 0, 4366267481152911058, 1, 4608810533888112442, 1, 1, 4608134587964902514, 4131956721434979382, 4609004542014535354, 4328966399804488998, 4609190067068946098, 4608217445979860350, 4608450860910577442, 4363993353292451222, 4077465608063096842, 1, 17, 1, 1, 4032500581828372514, 3018253229213409278, 4607681004708657362, 2963373981000974126, 4445983474325399706, 1, 4282929903859362114, 2810252466084867422, 0, 1, 1, 3228584344417005030, 1, 3182769508651502886, 3493743075527704574, 1, 3546796067776401406, 1, 1, 1, 1, 1, 1, 1, 2245141812461432830, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 4610041867087373650, 4051427675253115226, 4608695688058628906, 0, 4582228388646745466, 4609585187200070366, 4609461410562978962, 4608854145720267970, 4609145210993488978, 4131358622116476578, 4609057593350656790, 4410608333187184010, 4608424043295470390, 4166820054639310346, 4608794045776900862, 4608318567194850562, 17, 0, 4023623224620144698, 4410457949554603994, 4149917528232818650, 2974398861519584018, 3852134595818108954, 4608748437812999978, 3361127887417908050, 4472932055025342362, 3234626876164340474, 3590741468261644642, 1, 3860407930687846706, 1, 3608703047275903378, 2451242433107295574, 3473018777719798178, 2513901402304609430, 4085280108955302194, 2774432881219190414, 3805546622104844642, 2756207488741784886, 3341675440856968262, 4544138528126797922, 3413734447078468934, 0, 3397244646279581342, 2307153685595336702, 2378205214094847998, 0, 4303648962508659726, 4608626714473094414, 3519011763844025734, 3526325562212888302, 0, 3326059654693715966, 1, 3334028486729326590, 1, 1, 1, 1, 3179547962759408610, 2792237819594297070] ++ tail
private theorem ok_root_5_11_8 (tail : List ℕ) : run_root_5_11 T5_8 (feed_root_5_11_8 tail) = some tail := by rfl

private def feed_root_5_11_9 (tail : List ℕ) := [0, 1, 1] ++ tail
private theorem ok_root_5_11_9 (tail : List ℕ) : run_root_5_11 T5_9 (feed_root_5_11_9 tail) = some tail := by rfl

private def feed_root_5_11_10 (tail : List ℕ) := [] ++ tail
private theorem ok_root_5_11_10 (tail : List ℕ) : run_root_5_11 T5_10 (feed_root_5_11_10 tail) = some tail := by rfl

private def feed_root_5_11_11 (tail : List ℕ) := [] ++ tail
private theorem ok_root_5_11_11 (tail : List ℕ) : run_root_5_11 T5_11 (feed_root_5_11_11 tail) = some tail := by rfl

private def feed_root_5_11 (tail : List ℕ) := (feed_root_5_11_0 (feed_root_5_11_1 (feed_root_5_11_2 (feed_root_5_11_3 (feed_root_5_11_4 (feed_root_5_11_5 (feed_root_5_11_6 (feed_root_5_11_7 (feed_root_5_11_8 (feed_root_5_11_9 (feed_root_5_11_10 (feed_root_5_11_11 tail))))))))))))
private theorem ok_root_5_11 (tail : List ℕ) : run_root_5 T4_11 (feed_root_5_11 tail) = some tail := by
  have h12 : allH [] run_root_5_11 tail = some tail := rfl
  have h11 := prepend (f := run_root_5_11) (ok_root_5_11_11 _) h12
  have h10 := prepend (f := run_root_5_11) (ok_root_5_11_10 _) h11
  have h9 := prepend (f := run_root_5_11) (ok_root_5_11_9 _) h10
  have h8 := prepend (f := run_root_5_11) (ok_root_5_11_8 _) h9
  have h7 := prepend (f := run_root_5_11) (ok_root_5_11_7 _) h8
  have h6 := prepend (f := run_root_5_11) (ok_root_5_11_6 _) h7
  have h5 := prepend (f := run_root_5_11) (ok_root_5_11_5 _) h6
  have h4 := prepend (f := run_root_5_11) (ok_root_5_11_4 _) h5
  have h3 := prepend (f := run_root_5_11) (ok_root_5_11_3 _) h4
  have h2 := prepend (f := run_root_5_11) (ok_root_5_11_2 _) h3
  have h1 := prepend (f := run_root_5_11) (ok_root_5_11_1 _) h2
  have h0 := prepend (f := run_root_5_11) (ok_root_5_11_0 _) h1
  exact h0

private def feed_root_5 (tail : List ℕ) := (feed_root_5_0 (feed_root_5_1 (feed_root_5_2 (feed_root_5_3 (feed_root_5_4 (feed_root_5_5 (feed_root_5_6 (feed_root_5_7 (feed_root_5_8 (feed_root_5_9 (feed_root_5_10 (feed_root_5_11 tail))))))))))))
private theorem ok_root_5 (tail : List ℕ) : run_root T3_5 (feed_root_5 tail) = some tail := by
  have h12 : allH [] run_root_5 tail = some tail := rfl
  have h11 := prepend (f := run_root_5) (ok_root_5_11 _) h12
  have h10 := prepend (f := run_root_5) (ok_root_5_10 _) h11
  have h9 := prepend (f := run_root_5) (ok_root_5_9 _) h10
  have h8 := prepend (f := run_root_5) (ok_root_5_8 _) h9
  have h7 := prepend (f := run_root_5) (ok_root_5_7 _) h8
  have h6 := prepend (f := run_root_5) (ok_root_5_6 _) h7
  have h5 := prepend (f := run_root_5) (ok_root_5_5 _) h6
  have h4 := prepend (f := run_root_5) (ok_root_5_4 _) h5
  have h3 := prepend (f := run_root_5) (ok_root_5_3 _) h4
  have h2 := prepend (f := run_root_5) (ok_root_5_2 _) h3
  have h1 := prepend (f := run_root_5) (ok_root_5_1 _) h2
  have h0 := prepend (f := run_root_5) (ok_root_5_0 _) h1
  exact h0

private def feed_root_6 (tail : List ℕ) := [0, 3571360116361148514, 0, 0, 0, 0, 1391609939844918430, 0, 0, 0, 0, 0] ++ tail
private theorem ok_root_6 (tail : List ℕ) : run_root T3_6 (feed_root_6 tail) = some tail := by rfl

private def feed_root_7 (tail : List ℕ) := [0, 4554908590879630514, 0, 0, 2364387503477940350, 0, 2652616235035316630, 0, 3453977824314966846, 2940162399839544930, 0, 2544531204446462766, 2049134799292011430, 1418631392093193834, 2859756746588529630, 2220271335759934522, 9, 1535724939178464946, 0, 1751896154900534554, 693551388763092826, 2855289649399323058, 9, 1553467199701223546, 0] ++ tail
private theorem ok_root_7 (tail : List ℕ) : run_root T3_7 (feed_root_7 tail) = some tail := by rfl

private def feed_root_8 (tail : List ℕ) := [4544128662024077690, 0, 871230611203823522, 2508503815789929294, 0, 0, 3318341090660730434, 2940846678534944130, 2264868110684096426, 9, 3183329412186597058, 9, 0, 2703082081310743194, 5, 3211065825683314522, 0, 2444335449450924098, 2801809369623173730, 5] ++ tail
private theorem ok_root_8 (tail : List ℕ) : run_root T3_8 (feed_root_8 tail) = some tail := by rfl

private def feed_root_9 (tail : List ℕ) := [0] ++ tail
private theorem ok_root_9 (tail : List ℕ) : run_root T3_9 (feed_root_9 tail) = some tail := by rfl

private def feed_root_10 (tail : List ℕ) := [2209904029089836654, 1471845854013345502] ++ tail
private theorem ok_root_10 (tail : List ℕ) : run_root T3_10 (feed_root_10 tail) = some tail := by rfl

private def feed_root_11 (tail : List ℕ) := [0, 2202231493048208574, 0, 1887006097194368318, 1400615984759476070, 1444771968453390334, 513168969270194174, 1651344764170383358] ++ tail
private theorem ok_root_11 (tail : List ℕ) : run_root T3_11 (feed_root_11 tail) = some tail := by rfl

private def feed_root (tail : List ℕ) := (feed_root_0 (feed_root_1 (feed_root_2 (feed_root_3 (feed_root_4 (feed_root_5 (feed_root_6 (feed_root_7 (feed_root_8 (feed_root_9 (feed_root_10 (feed_root_11 tail))))))))))))
private theorem ok_root (tail : List ℕ) : top3L cfg t2cfg MUB6Joint.HintOwners.hinted ((cfg.W0.add T1_8.v).add T2_11.v) T1_8 T2_11 L3 L4 L5 (feed_root tail) = some tail := by
  have h12 : allH [] run_root tail = some tail := rfl
  have h11 := prepend (f := run_root) (ok_root_11 _) h12
  have h10 := prepend (f := run_root) (ok_root_10 _) h11
  have h9 := prepend (f := run_root) (ok_root_9 _) h10
  have h8 := prepend (f := run_root) (ok_root_8 _) h9
  have h7 := prepend (f := run_root) (ok_root_7 _) h8
  have h6 := prepend (f := run_root) (ok_root_6 _) h7
  have h5 := prepend (f := run_root) (ok_root_5 _) h6
  have h4 := prepend (f := run_root) (ok_root_4 _) h5
  have h3 := prepend (f := run_root) (ok_root_3 _) h4
  have h2 := prepend (f := run_root) (ok_root_2 _) h3
  have h1 := prepend (f := run_root) (ok_root_1 _) h2
  have h0 := prepend (f := run_root) (ok_root_0 _) h1
  exact h0

def hints : List ℕ := feed_root []

/-- Every original top-level bin accepts its portion of the source hint stream. -/
theorem checked : subL cfg t2cfg MUB6Joint.HintOwners.hinted T1_8 T2_11 L3 L4 L5 hints = true :=
  congrArg Option.isSome (ok_root [])

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end MUB6Joint.Seed0Native.Slab08_11
