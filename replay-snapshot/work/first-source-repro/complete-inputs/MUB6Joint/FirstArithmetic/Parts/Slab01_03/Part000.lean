import MUB6Joint.FirstArithmetic.Parts.Slab01_03.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab01_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_1.v).add T2_3.v).add v.v) T1_1 T2_3 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix21 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([2434418820934090606, 0, 9, 2993049630688255662, 0, 0, 0, 3591712859945810570, 3537872094815779394, 5, 9, 9, 4069164677522851386, 4114394273742190026, 0, 0, 9, 3591527867115661186, 0, 3600684514052302786, 3334998086229961162] ++ tail) = some tail from by
      intro tail
      rfl) suffix21
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix21 = some suffix38 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([1450167609571531370, 1216261687461511166, 1612296288925993986, 0, 0, 1, 1, 0, 0, 2506317540683653118, 1, 1, 4535131741261995990, 0, 3005778913504095186, 2686620563276876050, 2695785898932210234] ++ tail) = some tail from by
      intro tail
      rfl) suffix38
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix38 = some suffix50 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([2585074740368874354, 2288479451442322266, 2395922705348545442, 1972584555124378418, 1108683974653702142, 2603087725155855974, 17, 0, 3022162767582363646, 3242598082380065666, 2857336975284248574, 3181485528471900158] ++ tail) = some tail from by
      intro tail
      rfl) suffix50
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix50 = some suffix63 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([2756589791922363694, 2467980625417989134, 2909331022541803478, 0, 3166035221467819818, 0, 1, 1786654516234140710, 0, 2092265080324897778, 2128795253535136838, 0, 2309072386541451842] ++ tail) = some tail from by
      intro tail
      rfl) suffix63
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix63 = some suffix217 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([1855487838044979086, 0, 1, 1016205076429012278, 96591899929869702, 0, 1956507541005401090, 1533159122726288782, 0, 1813157681380948994, 5, 5, 5, 1, 13, 1651344225863490854, 2101527708738518030, 1, 1515013323760860406, 1051838126646885878, 1731511878611368938, 2011342122551614790, 2416489402692795678, 1533301220146216638, 2136308139346099502, 0, 13, 2442763634644875570, 0, 420499246425308702, 1226177095302904818, 17, 852110525511761886, 17, 2117031722104126226, 2955334368114073598, 3134932430557804562, 0, 1705467655675452122, 727799912170470494, 0, 0, 9, 9, 5, 1957651170175834994, 2317929824581819018, 2480130368321444130, 1525015626936540166, 0, 5, 5, 9, 5, 5, 5, 5, 5, 9, 5, 5, 9, 5, 1777181970157566866, 2389547876096145738, 2002450118614522522, 2551853719414896754, 1299229093106998302, 5, 1659745890563898074, 2271988874655823898, 1939091809036082066, 2506377798231218618, 9, 2614658012571891938, 1569225297272536078, 5, 1848712451449158386, 2406850727289813170, 9, 2326718001979119818, 2560825347750198034, 1939021491831340102, 2416024416606231426, 2596582299108923810, 0, 2885233320549939242, 3092707341703730794, 2767383850874042146, 3119113681527370970, 3127126570385275002, 3474405625079772770, 0, 9, 3263774665037656854, 0, 5, 682174517635710278, 0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 1159195919325854538, 5, 5, 5, 825292251608382258, 5, 1149643388291644502, 5, 1424714860536404858, 5, 5, 17, 1050226049545141146, 5, 1380690045592632074, 1929689309674207378, 5676461738376542, 887717738275928754, 1298046998871537842, 1352700869006220758, 2045441358730099718, 2442545702219946458, 17, 1945562946729826922, 0, 2478116288031880858, 2919953257000334286, 3626807130213412870, 5, 2459333460070757310, 2963621254977812498, 3432532641063105906, 17, 0, 2353529258014922466, 1821128964823840330, 3699094426576433158, 2965384861573704790, 3188555864229760358, 3440757212604320154, 0, 0, 0, 0, 0, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix217
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix217 = some suffix227 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([531794189061955002, 0, 0, 490900040936250290, 2197763999639979946, 3242599095666881162, 2963377057687845234, 0, 2864711453787560530, 3143521016148638942] ++ tail) = some tail from by
      intro tail
      rfl) suffix227
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix227 = some suffix237 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([2738821486717443086, 2468807880078268746, 2134714477760641274, 1783512683220933066, 5127305155307690, 17, 1891519260339579434, 2855290219669723730, 2954369746294201250, 2567077986671007898] ++ tail) = some tail from by
      intro tail
      rfl) suffix237
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix237 = some suffix247 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([2242801340927720122, 13, 9, 320801423847008426, 13, 114450363735900734, 1288037378935252970, 653469374184540418, 1501013689742714546, 2359894330129095026] ++ tail) = some tail from by
      intro tail
      rfl) suffix247
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix247 = some suffix251 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([9, 1264098222518165510, 7488511702245430, 1579103794034663430] ++ tail) = some tail from by
      intro tail
      rfl) suffix251
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix251 = some suffix259 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([9, 1355193474740200270, 0, 0, 1143129481194463238, 2153844060731125766, 0, 1226397979342639110] ++ tail) = some tail from by
      intro tail
      rfl) suffix259
  | decide +kernel

noncomputable def run_root_10 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_1.v).add T2_3.v).add T3_10.v).add v.v) T1_1 T2_3 T3_10 v L5

theorem ok_root_10_0 : run_root_10 T4_0 suffix259 = some suffix259 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix259
  | decide +kernel

theorem ok_root_10_1 : run_root_10 T4_1 suffix259 = some suffix259 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix259
  | decide +kernel

theorem ok_root_10_2 : run_root_10 T4_2 suffix259 = some suffix259 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix259
  | decide +kernel

theorem ok_root_10_3 : run_root_10 T4_3 suffix259 = some suffix259 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix259
  | decide +kernel

theorem ok_root_10_4 : run_root_10 T4_4 suffix259 = some suffix259 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix259
  | decide +kernel

theorem ok_root_10_5 : run_root_10 T4_5 suffix259 = some suffix259 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix259
  | decide +kernel

theorem ok_root_10_6 : run_root_10 T4_6 suffix259 = some suffix263 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_6 ([0, 0, 9, 2886804822420467806] ++ tail) = some tail from by
      intro tail
      rfl) suffix263
  | decide +kernel

theorem ok_root_10_7 : run_root_10 T4_7 suffix263 = some suffix465 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_7 ([0, 2586439003686458206, 2747201308740883374, 3098481138842875778, 3387819633166505218, 0, 2425638782090092550, 2291094301131431942, 2532758126540496902, 2326525289894830086, 0, 9, 3137224892095447046, 3192583721828143110, 0, 3535964888812200518, 3154123054726668294, 3395720427848311614, 3117237050620133382, 3789103483778094242, 3760511361816700674, 4156943466763731886, 3626814935741263878, 3082733550553096198, 3671116857336229894, 3064235675834179590, 4240210276611006470, 4607336538793661134, 0, 4544375016085021014, 3824635644871843846, 4391015404507463958, 3608313560719515654, 21, 4607953098988020810, 21, 4607548740467761982, 1, 3689088272289775622, 21, 21, 4409926450161078278, 1, 4220626045427544070, 3424320983588237318, 21, 4608555192611783182, 21, 4608260789494730966, 1, 1, 21, 21, 3968869614143922182, 0, 2578630593840410630, 2496941556739293190, 1975342448772333574, 3011028530680042634, 5, 0, 2748369028908315914, 2163561256529695978, 2657967457750815810, 1983118754262889342, 5, 5, 3054204471568504866, 2388520948681676706, 2964770419246936502, 2235918235801473182, 2901346555582996502, 2091618441081294854, 3482516546243270186, 2632172463420610058, 3509085488823014650, 2577839568279573578, 9, 1, 3108318366697554134, 1, 3491299522444121402, 5, 3508962291981431882, 2973637194545328966, 2380771968178721726, 3815801537318719494, 1, 1, 1, 1, 3443971679260168198, 2868140706399285254, 0, 3010298540793282566, 1, 2857044340564533254, 2272183830295027718, 4104303084862910966, 3083025183838048430, 375, 375, 1, 1, 1, 1, 3851749919707517534, 3307466100312502550, 3941430752403890350, 3181163202168754182, 1, 1, 1, 1, 3987859889050451974, 3038340269932707846, 375, 375, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 2083886357024870918, 1480742939666682654, 1912662005127958534, 1381558349090918878, 1, 1, 5, 1, 1, 1, 1, 1, 1, 2182965006560059398, 1, 1, 1, 1, 1, 3528968575384555526, 3442872699928117254, 1, 3573926024520613894, 1, 1, 1, 1, 3444238366690885638, 3210289972864516102, 0, 1, 1, 1, 3844350810849411078, 4428331466681733350, 3780799618023018502, 1, 0, 1, 1, 1, 1, 3326921656414248966, 1, 0, 1, 1, 1, 1, 1, 1, 3465671132704935942, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 2796302645453656430, 2912948257183920134, 3057220791588446214, 3137815345404592134, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix465
  | decide +kernel

noncomputable def run_root_10_8 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_1.v).add T2_3.v).add T3_10.v).add T4_8.v).add v.v) T1_1 T2_3 T3_10 T4_8 v

theorem ok_root_10_8_0 : run_root_10_8 T5_0 suffix465 = some suffix466 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_8 T5_0 ([3197561630597830994] ++ tail) = some tail from by
      intro tail
      rfl) suffix466
  | decide +kernel

theorem ok_root_10_8_1 : run_root_10_8 T5_1 suffix466 = some suffix469 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_8 T5_1 ([0, 2891316736214546514, 3413962428533175834] ++ tail) = some tail from by
      intro tail
      rfl) suffix469
  | decide +kernel

theorem ok_root_10_8_2 : run_root_10_8 T5_2 suffix469 = some suffix721 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_8 T5_2 ([0, 2594080604324458670, 2172497342919319558, 0, 2936354442300072438, 17, 0, 17, 17, 17, 3431750178533745182, 17, 17, 3814555407882004114, 17, 17, 17, 17, 3553346362567242134, 3081568677514301446, 3071647002094727398, 3904626488996631826, 0, 4030727734496023062, 3481966677840625670, 17, 3414025852675371014, 4345979025310352906, 4463073204267279102, 17, 3994699160316019722, 3598787727143329798, 17, 4183850440064205510, 17, 4139315158834884614, 3325083633675808774, 3869011469026718006, 3261795881585455110, 21, 4607882789079732246, 4562151514717475858, 4220441652939977006, 1, 1, 21, 4400022998228643862, 17, 3580368637904204798, 4075975618535014406, 0, 2360985191400734726, 0, 2540434380615996366, 13, 17, 3044581902427248626, 2262033586439853874, 17, 2063378704675002146, 2720930071666532358, 1938302616678645766, 2549371339423391750, 13, 3517433397713368070, 2424295595582976726, 3170541962467509442, 387, 3071893994592690182, 2442256848101220358, 17, 13, 3517503538824520614, 2910213300816507454, 17, 2819613955005010302, 0, 13, 13, 1686708010619425742, 13, 13, 2217499448622535182, 13, 0, 13, 13, 17, 13, 13, 13, 3787535773177454638, 2623085943550967814, 1, 2532337025201647622, 0, 2730776562405842950, 2163965574900940806, 2613454445248217094, 2037715388982771718, 371, 375, 371, 387, 1, 1, 2901319715310419974, 1, 3860031939278675974, 3000852185418899462, 3742560322840829958, 2874514047093465094, 2749247944907608070, 1, 2668033746673168390, 2218175539060994054, 375, 375, 391, 387, 1, 1, 1, 1, 3572685088504832006, 1, 3482397746054303750, 2857123582069899270, 0, 1, 13, 1786306128428515334, 1318336430184030598, 1641979876701265998, 13, 1, 2362062790129434630, 1, 2235786164338171910, 1, 1, 2092717160595316742, 1, 1975491731699515398, 1507539969406107654, 1, 1, 1, 1, 1, 1, 0, 2487015224909377542, 13, 3323664279927230718, 2199203444540956678, 2936354711495406446, 13, 17, 13, 17, 2748074831062179846, 13, 2577759589780598790, 2109966135627968518, 2469435849964515438, 3207849803102810198, 2416114144340586502, 2928521158720483934, 2253738541601255430, 2829600512489574406, 1, 3450538460102160390, 2766849425185714182, 17, 2685503349946994694, 0, 13, 13, 13, 1831262365919825926, 13, 13, 2272043143558594566, 13, 1, 3433232473757310982, 3019658076771680262, 3517829297596153862, 2992021095842160646, 2999404543696017218, 0, 2990398473037050782, 13, 3779790339403841542, 2983232720734539782, 1, 0, 3545376887020712054, 1, 3162804916481667078, 3995568980768060134, 3843261069191229446, 3662550130747240934, 1, 3905172971584253958, 1, 3609258769000689958, 0, 1, 1, 1, 0, 1, 1, 1, 1, 3325919038411427846, 1, 3235706479881089030, 2641759678663995398, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2876228600777498630, 3316604920089153542, 2830876271044554758, 1, 1, 3370287433742675974, 1, 1, 1, 3326095492009095174, 1, 1, 3932124791745540870, 4023407178285518902, 1, 3734736561077444614] ++ tail) = some tail from by
      intro tail
      rfl) suffix721
  | decide +kernel

theorem ok_root_10_8_3 : run_root_10_8 T5_3 suffix721 = some suffix727 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_8 T5_3 ([0, 0, 2147108385979809798, 1485202617413095430, 3537854064831119366, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix727
  | decide +kernel

theorem ok_root_10_8_4 : run_root_10_8 T5_4 suffix727 = some suffix727 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_8 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix727
  | decide +kernel

theorem ok_root_10_8_5 : run_root_10_8 T5_5 suffix727 = some suffix727 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_8 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix727
  | decide +kernel

theorem ok_root_10_8_6 : run_root_10_8 T5_6 suffix727 = some suffix727 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_8 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix727
  | decide +kernel

theorem ok_root_10_8_7 : run_root_10_8 T5_7 suffix727 = some suffix727 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_8 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix727
  | decide +kernel

theorem ok_root_10_8_8 : run_root_10_8 T5_8 suffix727 = some suffix727 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_8 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix727
  | decide +kernel

theorem ok_root_10_8_9 : run_root_10_8 T5_9 suffix727 = some suffix727 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_8 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix727
  | decide +kernel

theorem ok_root_10_8_10 : run_root_10_8 T5_10 suffix727 = some suffix727 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_8 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix727
  | decide +kernel

theorem ok_root_10_8_11 : run_root_10_8 T5_11 suffix727 = some suffix727 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_8 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix727
  | decide +kernel

theorem ok_root_10_8 : run_root_10 T4_8 suffix465 = some suffix727 := by
  have h12 : allH [] run_root_10_8 suffix727 = some suffix727 := rfl
  have h11 := prepend (f := run_root_10_8) ok_root_10_8_11 h12
  have h10 := prepend (f := run_root_10_8) ok_root_10_8_10 h11
  have h9 := prepend (f := run_root_10_8) ok_root_10_8_9 h10
  have h8 := prepend (f := run_root_10_8) ok_root_10_8_8 h9
  have h7 := prepend (f := run_root_10_8) ok_root_10_8_7 h8
  have h6 := prepend (f := run_root_10_8) ok_root_10_8_6 h7
  have h5 := prepend (f := run_root_10_8) ok_root_10_8_5 h6
  have h4 := prepend (f := run_root_10_8) ok_root_10_8_4 h5
  have h3 := prepend (f := run_root_10_8) ok_root_10_8_3 h4
  have h2 := prepend (f := run_root_10_8) ok_root_10_8_2 h3
  have h1 := prepend (f := run_root_10_8) ok_root_10_8_1 h2
  have h0 := prepend (f := run_root_10_8) ok_root_10_8_0 h1
  exact h0

theorem ok_root_10_9 : run_root_10 T4_9 suffix727 = some suffix729 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_9 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix729
  | decide +kernel

theorem ok_root_10_10 : run_root_10 T4_10 suffix729 = some suffix729 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix729
  | decide +kernel

theorem ok_root_10_11 : run_root_10 T4_11 suffix729 = some suffix729 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix729
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix259 = some suffix729 := by
  have h12 : allH [] run_root_10 suffix729 = some suffix729 := rfl
  have h11 := prepend (f := run_root_10) ok_root_10_11 h12
  have h10 := prepend (f := run_root_10) ok_root_10_10 h11
  have h9 := prepend (f := run_root_10) ok_root_10_9 h10
  have h8 := prepend (f := run_root_10) ok_root_10_8 h9
  have h7 := prepend (f := run_root_10) ok_root_10_7 h8
  have h6 := prepend (f := run_root_10) ok_root_10_6 h7
  have h5 := prepend (f := run_root_10) ok_root_10_5 h6
  have h4 := prepend (f := run_root_10) ok_root_10_4 h5
  have h3 := prepend (f := run_root_10) ok_root_10_3 h4
  have h2 := prepend (f := run_root_10) ok_root_10_2 h3
  have h1 := prepend (f := run_root_10) ok_root_10_1 h2
  have h0 := prepend (f := run_root_10) ok_root_10_0 h1
  exact h0

noncomputable def run_root_11 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_1.v).add T2_3.v).add T3_11.v).add v.v) T1_1 T2_3 T3_11 v L5

theorem ok_root_11_0 : run_root_11 T4_0 suffix729 = some suffix729 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix729
  | decide +kernel

theorem ok_root_11_1 : run_root_11 T4_1 suffix729 = some suffix729 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix729
  | decide +kernel

theorem ok_root_11_2 : run_root_11 T4_2 suffix729 = some suffix729 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix729
  | decide +kernel

theorem ok_root_11_3 : run_root_11 T4_3 suffix729 = some suffix729 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix729
  | decide +kernel

theorem ok_root_11_4 : run_root_11 T4_4 suffix729 = some suffix729 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix729
  | decide +kernel

theorem ok_root_11_5 : run_root_11 T4_5 suffix729 = some suffix729 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix729
  | decide +kernel

theorem ok_root_11_6 : run_root_11 T4_6 suffix729 = some suffix730 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_6 ([3300098245593667202] ++ tail) = some tail from by
      intro tail
      rfl) suffix730
  | decide +kernel

theorem ok_root_11_7 : run_root_11 T4_7 suffix730 = some suffix863 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_7 ([0, 3318165412146845186, 0, 4607636727014841042, 4456514149212522154, 0, 21, 21, 21, 21, 0, 5, 0, 5, 5, 5, 5, 5, 3770451728806189562, 2875128953272539362, 5, 5, 3941140137735452674, 5, 5, 3010918866541876902, 5, 3916989638580901226, 3056957054565488074, 0, 4527631609653893282, 3263000929963612074, 375, 375, 21, 5, 21, 4609836233995282242, 21, 5, 21, 3869949482779022294, 21, 4609285173468849602, 4610592291109786230, 375, 375, 21, 4294886574698535570, 21, 4610015531708717346, 21, 4582282582120608038, 21, 4239763114361503750, 21, 0, 5, 5, 3453217269595771802, 1768775042528712130, 5, 5, 5, 5, 2893539807638590454, 5, 5, 2877253329371534134, 1958730820046820358, 2787252259133337606, 1724878569161052374, 5, 17, 3345398355755800498, 2300863245612750602, 3335578189635260854, 3200285765943496710, 1, 3718128546737034554, 5, 4276802464105110074, 3308881521678489786, 4609287102331859134, 3826541166313083126, 5, 3493326856323602650, 4098272391061655950, 0, 4609548686071882494, 0, 4611321365605302494, 3792028363288703214, 0, 4609777307298120558, 4358759584041721862, 4609592898155213254, 3790809751373103110, 21, 4610573541503641026, 1, 21, 1, 21, 4366767833430880430, 1, 1, 3737431597236281350, 4610609009619576490, 4557640161038791866, 4114444720856219654, 3646572441051234310, 4610856868666184150, 4079184803431178246, 3593069628687327238, 1, 4611252322394617162, 4007062729726754822, 0, 0, 5, 2651845185985582242, 5, 5, 5, 0, 3192875038794485766, 3629899728860263594, 1, 3908559999726522902, 4449044747687826422, 3944210590482657286, 3209974086348313826] ++ tail) = some tail from by
      intro tail
      rfl) suffix863
  | decide +kernel

noncomputable def run_root_11_8 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_1.v).add T2_3.v).add T3_11.v).add T4_8.v).add v.v) T1_1 T2_3 T3_11 T4_8 v

theorem ok_root_11_8_0 : run_root_11_8 T5_0 suffix863 = some suffix863 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_8 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix863
  | decide +kernel

theorem ok_root_11_8_1 : run_root_11_8 T5_1 suffix863 = some suffix864 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_8 T5_1 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix864
  | decide +kernel

theorem ok_root_11_8_2_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_11.l.v).add T4_8.l.v).add T5_2.l.v) T1_1.l T2_3.l T3_11.l T4_8.l T5_2.l suffix865 = some suffix878 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_11.l.v).add T4_8.l.v).add T5_2.l.v) T1_1.l T2_3.l T3_11.l T4_8.l T5_2.l ([0, 3868598542378986122, 17, 0, 4607442718432422010, 21, 4391015141326923930, 21, 21, 21, 4607741595636635170, 4057749622459914226, 4607205595645889686] ++ tail) = some tail from by
      intro tail
      rfl) suffix878
  | decide +kernel

theorem ok_root_11_8_2_b1_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.l.l.v).add T3_11.l.l.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_1.l.l T2_3.l.l T3_11.l.l T4_8.l.l T5_2.r.l suffix879 = some suffix903 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.l.l.v).add T3_11.l.l.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_1.l.l T2_3.l.l T3_11.l.l T4_8.l.l T5_2.r.l ([0, 3279111335572413274, 2586450285656283690, 3233591760265698234, 2513966420459526802, 5, 5, 3499479458576866918, 2775363665975581830, 4111845957681814058, 387, 3670440640368212450, 2856082040405629082, 4040350548413652414, 3091063862552697786, 4138814176758120046, 3144649936038009966, 3976685355763423130, 3297469417692075666, 3652426293767620530, 3395783843532330514, 5, 21, 3517811083622488634] ++ tail) = some tail from by
      intro tail
      rfl) suffix903
  | decide +kernel

theorem ok_root_11_8_2_b1_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.l.l.v).add T3_11.l.l.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_1.l.l T2_3.l.l T3_11.l.l T4_8.l.l T5_2.r.r suffix903 = some suffix925 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.l.l.v).add T3_11.l.l.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_1.l.l T2_3.l.l T3_11.l.l T4_8.l.l T5_2.r.r ([0, 5, 13, 13, 5, 5, 13, 2136961698446186442, 1633051404673226626, 1893530451063084922, 13, 5, 5, 2370893409725455058, 1849012770981288418, 5, 5, 2478259445683983722, 13, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix925
  | decide +kernel

theorem ok_root_11_8_2_b1_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.l.l.v).add T3_11.l.l.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_1.l.l T2_3.l.l T3_11.l.l T4_8.l.r T5_2.r.l suffix925 = some suffix937 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.l.l.v).add T3_11.l.l.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_1.l.l T2_3.l.l T3_11.l.l T4_8.l.r T5_2.r.l ([0, 2378199197150092162, 2738855748149714318, 3314656406754814466, 2648195744557103410, 2341880454528141786, 3715476094800895398, 3197950291026648582, 17, 2963376309516508790, 3080470244847613610, 3472282729327188626] ++ tail) = some tail from by
      intro tail
      rfl) suffix937
  | decide +kernel

theorem ok_root_11_8_2_b1_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.l.l.v).add T3_11.l.l.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_1.l.l T2_3.l.l T3_11.l.l T4_8.l.r T5_2.r.r suffix937 = some suffix947 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.l.l.v).add T3_11.l.l.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_1.l.l T2_3.l.l T3_11.l.l T4_8.l.r T5_2.r.r ([0, 2145221006254414850, 13, 2199431627812117386, 13, 13, 13, 2721123464797755738, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix947
  | decide +kernel

theorem ok_root_11_8_2_b1_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.l.l.v).add T3_11.l.r.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_1.l.l T2_3.l.l T3_11.l.r T4_8.l.l T5_2.r.l suffix947 = some suffix948 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.l.l.v).add T3_11.l.r.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_1.l.l T2_3.l.l T3_11.l.r T4_8.l.l T5_2.r.l ([3464871547204803798] ++ tail) = some tail from by
      intro tail
      rfl) suffix948
  | decide +kernel

theorem ok_root_11_8_2_b1_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.l.l.v).add T3_11.l.r.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_1.l.l T2_3.l.l T3_11.l.r T4_8.l.l T5_2.r.r suffix948 = some suffix949 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.l.l.v).add T3_11.l.r.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_1.l.l T2_3.l.l T3_11.l.r T4_8.l.l T5_2.r.r ([2812632943023889146] ++ tail) = some tail from by
      intro tail
      rfl) suffix949
  | decide +kernel

theorem ok_root_11_8_2_b1_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.l.l.v).add T3_11.l.r.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_1.l.l T2_3.l.l T3_11.l.r T4_8.l.r T5_2.r.l suffix949 = some suffix950 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.l.l.v).add T3_11.l.r.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_1.l.l T2_3.l.l T3_11.l.r T4_8.l.r T5_2.r.l ([3904778121538191358] ++ tail) = some tail from by
      intro tail
      rfl) suffix950
  | decide +kernel

theorem ok_root_11_8_2_b1_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.l.l.v).add T3_11.l.r.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_1.l.l T2_3.l.l T3_11.l.r T4_8.l.r T5_2.r.r suffix950 = some suffix951 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.l.l.v).add T3_11.l.r.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_1.l.l T2_3.l.l T3_11.l.r T4_8.l.r T5_2.r.r ([2839109779534650470] ++ tail) = some tail from by
      intro tail
      rfl) suffix951
  | decide +kernel

theorem ok_root_11_8_2_b1_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.l.r.v).add T3_11.l.l.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_1.l.l T2_3.l.r T3_11.l.l T4_8.l.l T5_2.r.l suffix951 = some suffix952 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.l.r.v).add T3_11.l.l.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_1.l.l T2_3.l.r T3_11.l.l T4_8.l.l T5_2.r.l ([4309979331381171634] ++ tail) = some tail from by
      intro tail
      rfl) suffix952
  | decide +kernel

theorem ok_root_11_8_2_b1_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.l.r.v).add T3_11.l.l.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_1.l.l T2_3.l.r T3_11.l.l T4_8.l.l T5_2.r.r suffix952 = some suffix953 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.l.r.v).add T3_11.l.l.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_1.l.l T2_3.l.r T3_11.l.l T4_8.l.l T5_2.r.r ([3226322729313506738] ++ tail) = some tail from by
      intro tail
      rfl) suffix953
  | decide +kernel

theorem ok_root_11_8_2_b1_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.l.r.v).add T3_11.l.l.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_1.l.l T2_3.l.r T3_11.l.l T4_8.l.r T5_2.r.l suffix953 = some suffix954 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.l.r.v).add T3_11.l.l.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_1.l.l T2_3.l.r T3_11.l.l T4_8.l.r T5_2.r.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix954
  | decide +kernel

theorem ok_root_11_8_2_b1_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.l.r.v).add T3_11.l.l.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_1.l.l T2_3.l.r T3_11.l.l T4_8.l.r T5_2.r.r suffix954 = some suffix955 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.l.r.v).add T3_11.l.l.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_1.l.l T2_3.l.r T3_11.l.l T4_8.l.r T5_2.r.r ([3252293820817536546] ++ tail) = some tail from by
      intro tail
      rfl) suffix955
  | decide +kernel

theorem ok_root_11_8_2_b1_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.l.r.v).add T3_11.l.r.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_1.l.l T2_3.l.r T3_11.l.r T4_8.l.l T5_2.r.l suffix955 = some suffix955 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.l.r.v).add T3_11.l.r.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_1.l.l T2_3.l.r T3_11.l.r T4_8.l.l T5_2.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix955
  | decide +kernel

theorem ok_root_11_8_2_b1_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.l.r.v).add T3_11.l.r.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_1.l.l T2_3.l.r T3_11.l.r T4_8.l.l T5_2.r.r suffix955 = some suffix956 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.l.r.v).add T3_11.l.r.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_1.l.l T2_3.l.r T3_11.l.r T4_8.l.l T5_2.r.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix956
  | decide +kernel

theorem ok_root_11_8_2_b1_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.l.r.v).add T3_11.l.r.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_1.l.l T2_3.l.r T3_11.l.r T4_8.l.r T5_2.r.l suffix956 = some suffix956 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.l.r.v).add T3_11.l.r.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_1.l.l T2_3.l.r T3_11.l.r T4_8.l.r T5_2.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix956
  | decide +kernel

theorem ok_root_11_8_2_b1_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.l.r.v).add T3_11.l.r.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_1.l.l T2_3.l.r T3_11.l.r T4_8.l.r T5_2.r.r suffix956 = some suffix957 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.l.r.v).add T3_11.l.r.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_1.l.l T2_3.l.r T3_11.l.r T4_8.l.r T5_2.r.r ([3351825341009107410] ++ tail) = some tail from by
      intro tail
      rfl) suffix957
  | decide +kernel

theorem ok_root_11_8_2_b1_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.l.l.v).add T3_11.l.l.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_1.l.r T2_3.l.l T3_11.l.l T4_8.l.l T5_2.r.l suffix957 = some suffix987 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.l.l.v).add T3_11.l.l.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_1.l.r T2_3.l.l T3_11.l.l T4_8.l.l T5_2.r.l ([0, 387, 387, 387, 387, 4608093637560810558, 387, 395, 387, 4607232837275509858, 4067540982307353038, 4165836324678173914, 4174845066446057534, 4184835825575401538, 21, 4607312517054781402, 395, 375, 391, 387, 21, 395, 4608440867238832426, 395, 21, 3879273108361601030, 4607566830002643294, 3680877453173555206, 21, 4608882493072192910] ++ tail) = some tail from by
      intro tail
      rfl) suffix987
  | decide +kernel

theorem ok_root_11_8_2_b1_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.l.l.v).add T3_11.l.l.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_1.l.r T2_3.l.l T3_11.l.l T4_8.l.l T5_2.r.r suffix987 = some suffix1020 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.l.l.v).add T3_11.l.l.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_1.l.r T2_3.l.l T3_11.l.l T4_8.l.l T5_2.r.r ([0, 387, 1516631153153700946, 387, 1417327660636238882, 387, 2029772353470208138, 387, 1750655390753757194, 2956309492167348518, 2101408612252521022, 2748853835371638990, 1966089516834656806, 3145459477570918210, 5, 3271156183712405098, 2362317962267858386, 375, 1616466808126414870, 387, 1508054961276076102, 399, 2103180593390130418, 387, 1850873889996964806, 2974877175885930502, 2290919946090496006, 4239989332516147206, 2164634481202110470, 4330504356659990934, 2840653804104323606, 4213015444037029894, 2678379536756478078] ++ tail) = some tail from by
      intro tail
      rfl) suffix1020
  | decide +kernel

theorem ok_root_11_8_2_b1_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.l.l.v).add T3_11.l.l.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_1.l.r T2_3.l.l T3_11.l.l T4_8.l.r T5_2.r.l suffix1020 = some suffix1051 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.l.l.v).add T3_11.l.l.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_1.l.r T2_3.l.l T3_11.l.l T4_8.l.r T5_2.r.l ([0, 391, 387, 3458771439114504242, 2702458840484349290, 4436051390172695710, 391, 3922641418847693934, 3670441324904893726, 3778526910869628330, 3598384244585202214, 3188556592004293638, 21, 4102786419013011458, 3625404969661483154, 391, 391, 3617171043371709794, 2856965464976781998, 4608014462353643898, 391, 4607469327279340122, 3527860186749761546, 4463073650034487758, 3572452644078227462, 3985692303853949846, 3517890792150151174, 21, 4607769577280504858, 4336972361630807986, 4517117359826375850] ++ tail) = some tail from by
      intro tail
      rfl) suffix1051
  | decide +kernel

theorem ok_root_11_8_2_b1_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.l.l.v).add T3_11.l.l.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_1.l.r T2_3.l.l T3_11.l.l T4_8.l.r T5_2.r.r suffix1051 = some suffix1082 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.l.l.v).add T3_11.l.l.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_1.l.r T2_3.l.l T3_11.l.l T4_8.l.r T5_2.r.r ([0, 387, 13, 13, 387, 1534298105032816610, 2127550598190778882, 13, 2514411567569101214, 13, 13, 3378491367666841018, 2181945639238522226, 2999907523362850466, 13, 387, 1399704687114453214, 1822264597042335878, 13, 387, 1670263711628887058, 3365802648239503178, 9, 2668219293403504646, 2029368282664132614, 2523831700944867334, 13, 4608686053372757018, 2425826113425563918, 3653558388420165734, 2209336671552569870] ++ tail) = some tail from by
      intro tail
      rfl) suffix1082
  | decide +kernel

theorem ok_root_11_8_2_b1_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.l.l.v).add T3_11.l.r.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_1.l.r T2_3.l.l T3_11.l.r T4_8.l.l T5_2.r.l suffix1082 = some suffix1090 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.l.l.v).add T3_11.l.r.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_1.l.r T2_3.l.l T3_11.l.r T4_8.l.l T5_2.r.l ([0, 3843471763413409398, 21, 4176289586231705598, 21, 21, 21, 4609329280446819718] ++ tail) = some tail from by
      intro tail
      rfl) suffix1090
  | decide +kernel

theorem ok_root_11_8_2_b1_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.l.l.v).add T3_11.l.r.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_1.l.r T2_3.l.l T3_11.l.r T4_8.l.l T5_2.r.r suffix1090 = some suffix1117 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.l.l.v).add T3_11.l.r.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_1.l.r T2_3.l.l T3_11.l.r T4_8.l.l T5_2.r.r ([0, 5, 5, 3001792416408673550, 2254740897449122650, 5, 5, 5, 5, 5, 3388363165036190370, 5, 21, 5, 3772975783870471342, 2615947663610223242, 3944139300522138846, 2526430523891391106, 21, 5, 3808533585666162686, 2922016086205406798, 21, 5, 4609414699384927890, 3191586527331227402, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1117
  | decide +kernel

theorem ok_root_11_8_2_b1_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.l.l.v).add T3_11.l.r.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_1.l.r T2_3.l.l T3_11.l.r T4_8.l.r T5_2.r.l suffix1117 = some suffix1131 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.l.l.v).add T3_11.l.r.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_1.l.r T2_3.l.l T3_11.l.r T4_8.l.r T5_2.r.l ([0, 21, 3995780880626556926, 3734246964193480702, 21, 4553145479554612518, 4039735396451708062, 21, 4608951322570534382, 9, 9, 21, 21, 4607549021398354562] ++ tail) = some tail from by
      intro tail
      rfl) suffix1131
  | decide +kernel

theorem ok_root_11_8_2_b1_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.l.l.v).add T3_11.l.r.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_1.l.r T2_3.l.l T3_11.l.r T4_8.l.r T5_2.r.r suffix1131 = some suffix1164 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.l.l.v).add T3_11.l.r.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_1.l.r T2_3.l.l T3_11.l.r T4_8.l.r T5_2.r.r ([0, 3028550560258203302, 2056583024451001346, 2866008024701943806, 1723238182222421318, 3190670509071327230, 2470702263631355430, 3037319646304428030, 2326499534915510214, 3554477759516384066, 2605195235625539978, 3814706413079371006, 2478725688396356146, 3626745677859528190, 5, 3860286602982989806, 2839056578068356366, 4510375591120423082, 2264562064197536146, 9, 9, 9, 9, 9, 9, 4608750701656356954, 3353734761729308106, 4608095898597927130, 2902873421196281426, 21, 3529004100840594438, 4608371704384827070, 3672864798124801366] ++ tail) = some tail from by
      intro tail
      rfl) suffix1164
  | decide +kernel

theorem ok_root_11_8_2_b1_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.l.r.v).add T3_11.l.l.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_1.l.r T2_3.l.r T3_11.l.l T4_8.l.l T5_2.r.l suffix1164 = some suffix1165 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.l.r.v).add T3_11.l.l.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_1.l.r T2_3.l.r T3_11.l.l T4_8.l.l T5_2.r.l ([4608236518423060662] ++ tail) = some tail from by
      intro tail
      rfl) suffix1165
  | decide +kernel

theorem ok_root_11_8_2_b1_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.l.r.v).add T3_11.l.l.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_1.l.r T2_3.l.r T3_11.l.l T4_8.l.l T5_2.r.r suffix1165 = some suffix1166 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.l.r.v).add T3_11.l.l.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_1.l.r T2_3.l.r T3_11.l.l T4_8.l.l T5_2.r.r ([3906902800001110022] ++ tail) = some tail from by
      intro tail
      rfl) suffix1166
  | decide +kernel

theorem ok_root_11_8_2_b1_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.l.r.v).add T3_11.l.l.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_1.l.r T2_3.l.r T3_11.l.l T4_8.l.r T5_2.r.l suffix1166 = some suffix1167 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.l.r.v).add T3_11.l.l.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_1.l.r T2_3.l.r T3_11.l.l T4_8.l.r T5_2.r.l ([4354988603049599598] ++ tail) = some tail from by
      intro tail
      rfl) suffix1167
  | decide +kernel

theorem ok_root_11_8_2_b1_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.l.r.v).add T3_11.l.l.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_1.l.r T2_3.l.r T3_11.l.l T4_8.l.r T5_2.r.r suffix1167 = some suffix1168 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.l.r.v).add T3_11.l.l.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_1.l.r T2_3.l.r T3_11.l.l T4_8.l.r T5_2.r.r ([3968915916679815174] ++ tail) = some tail from by
      intro tail
      rfl) suffix1168
  | decide +kernel

theorem ok_root_11_8_2_b1_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.l.r.v).add T3_11.l.r.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_1.l.r T2_3.l.r T3_11.l.r T4_8.l.l T5_2.r.l suffix1168 = some suffix1168 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.l.r.v).add T3_11.l.r.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_1.l.r T2_3.l.r T3_11.l.r T4_8.l.l T5_2.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1168
  | decide +kernel

theorem ok_root_11_8_2_b1_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.l.r.v).add T3_11.l.r.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_1.l.r T2_3.l.r T3_11.l.r T4_8.l.l T5_2.r.r suffix1168 = some suffix1169 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.l.r.v).add T3_11.l.r.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_1.l.r T2_3.l.r T3_11.l.r T4_8.l.l T5_2.r.r ([4033108571058083234] ++ tail) = some tail from by
      intro tail
      rfl) suffix1169
  | decide +kernel

theorem ok_root_11_8_2_b1_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.l.r.v).add T3_11.l.r.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_1.l.r T2_3.l.r T3_11.l.r T4_8.l.r T5_2.r.l suffix1169 = some suffix1170 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.l.r.v).add T3_11.l.r.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_1.l.r T2_3.l.r T3_11.l.r T4_8.l.r T5_2.r.l ([4607471051156768674] ++ tail) = some tail from by
      intro tail
      rfl) suffix1170
  | decide +kernel

theorem ok_root_11_8_2_b1_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.l.r.v).add T3_11.l.r.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_1.l.r T2_3.l.r T3_11.l.r T4_8.l.r T5_2.r.r suffix1170 = some suffix1171 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.l.r.v).add T3_11.l.r.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_1.l.r T2_3.l.r T3_11.l.r T4_8.l.r T5_2.r.r ([4608497174232470914] ++ tail) = some tail from by
      intro tail
      rfl) suffix1171
  | decide +kernel

theorem ok_root_11_8_2_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_11.l.v).add T4_8.l.v).add T5_2.r.v) T1_1.l T2_3.l T3_11.l T4_8.l T5_2.r suffix878 = some suffix1171 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_1.l T2_3.l T3_11.l T4_8.l T5_2.r suffix879 = some suffix1171
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix957)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix951)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix947)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix925)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix903)
            · exact ok_root_11_8_2_b1_b0
            · exact ok_root_11_8_2_b1_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix937)
            · exact ok_root_11_8_2_b1_b2
            · exact ok_root_11_8_2_b1_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix949)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix948)
            · exact ok_root_11_8_2_b1_b4
            · exact ok_root_11_8_2_b1_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix950)
            · exact ok_root_11_8_2_b1_b6
            · exact ok_root_11_8_2_b1_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix955)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix953)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix952)
            · exact ok_root_11_8_2_b1_b8
            · exact ok_root_11_8_2_b1_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix954)
            · exact ok_root_11_8_2_b1_b10
            · exact ok_root_11_8_2_b1_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix956)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix955)
            · exact ok_root_11_8_2_b1_b12
            · exact ok_root_11_8_2_b1_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix956)
            · exact ok_root_11_8_2_b1_b14
            · exact ok_root_11_8_2_b1_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1164)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1082)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1020)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix987)
            · exact ok_root_11_8_2_b1_b16
            · exact ok_root_11_8_2_b1_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1051)
            · exact ok_root_11_8_2_b1_b18
            · exact ok_root_11_8_2_b1_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1117)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1090)
            · exact ok_root_11_8_2_b1_b20
            · exact ok_root_11_8_2_b1_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1131)
            · exact ok_root_11_8_2_b1_b22
            · exact ok_root_11_8_2_b1_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1168)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1166)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1165)
            · exact ok_root_11_8_2_b1_b24
            · exact ok_root_11_8_2_b1_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1167)
            · exact ok_root_11_8_2_b1_b26
            · exact ok_root_11_8_2_b1_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1169)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1168)
            · exact ok_root_11_8_2_b1_b28
            · exact ok_root_11_8_2_b1_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1170)
            · exact ok_root_11_8_2_b1_b30
            · exact ok_root_11_8_2_b1_b31

theorem ok_root_11_8_2_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_11.l.v).add T4_8.r.v).add T5_2.l.v) T1_1.l T2_3.l T3_11.l T4_8.r T5_2.l suffix1171 = some suffix1172 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_11.l.v).add T4_8.r.v).add T5_2.l.v) T1_1.l T2_3.l T3_11.l T4_8.r T5_2.l ([3422742942474570018] ++ tail) = some tail from by
      intro tail
      rfl) suffix1172
  | decide +kernel

theorem ok_root_11_8_2_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_11.l.v).add T4_8.r.v).add T5_2.r.v) T1_1.l T2_3.l T3_11.l T4_8.r T5_2.r suffix1172 = some suffix1184 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_11.l.v).add T4_8.r.v).add T5_2.r.v) T1_1.l T2_3.l T3_11.l T4_8.r T5_2.r ([0, 17, 2297724212495010442, 2811187346048081502, 3607391346365814754, 2820709116042176194, 3932098531508505622, 3163281136207653530, 9, 17, 3535730325041038094, 4184143117606651730] ++ tail) = some tail from by
      intro tail
      rfl) suffix1184
  | decide +kernel

theorem ok_root_11_8_2_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_11.r.v).add T4_8.l.v).add T5_2.l.v) T1_1.l T2_3.l T3_11.r T4_8.l T5_2.l suffix1184 = some suffix1184 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_11.r.v).add T4_8.l.v).add T5_2.l.v) T1_1.l T2_3.l T3_11.r T4_8.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1184
  | decide +kernel

theorem ok_root_11_8_2_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_11.r.v).add T4_8.l.v).add T5_2.r.v) T1_1.l T2_3.l T3_11.r T4_8.l T5_2.r suffix1184 = some suffix1189 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_11.r.v).add T4_8.l.v).add T5_2.r.v) T1_1.l T2_3.l T3_11.r T4_8.l T5_2.r ([0, 2965429891564051838, 3493230029859462166, 3853166816557800998, 4221626435820853890] ++ tail) = some tail from by
      intro tail
      rfl) suffix1189
  | decide +kernel


end MUB6Joint.Seed0Native.Slab01_03
