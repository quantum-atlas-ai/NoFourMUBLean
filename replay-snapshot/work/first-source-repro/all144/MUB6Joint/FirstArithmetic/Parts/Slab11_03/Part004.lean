import MUB6Joint.FirstArithmetic.Parts.Slab11_03.Part003

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab11_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

noncomputable def run_root_10 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_11.v).add T2_3.v).add T3_10.v).add v.v) T1_11 T2_3 T3_10 v L5

theorem ok_root_10_0 : run_root_10 T4_0 suffix2698 = some suffix2698 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2698
  | decide +kernel

theorem ok_root_10_1 : run_root_10 T4_1 suffix2698 = some suffix2698 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2698
  | decide +kernel

theorem ok_root_10_2 : run_root_10 T4_2 suffix2698 = some suffix2701 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_2 ([0, 1711375966226300102, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2701
  | decide +kernel

theorem ok_root_10_3 : run_root_10 T4_3 suffix2701 = some suffix2905 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_3 ([0, 3053958467397098726, 3350685826198707750, 3626020679125572838, 1873505741861092550, 2215858615892319430, 0, 2350886734961368574, 1459174163696987374, 17, 446340086813376510, 0, 2567059534703074886, 2775007604819106902, 2576065999204613926, 2972452835091816398, 58809870488985534, 1513217436924427486, 1666339945066986694, 1585274390736014766, 1702367852701392374, 2307499357521321486, 762031650954550958, 1343606798774443102, 671818259213582334, 798217979018887166, 1712655865951034806, 0, 3553550171109334318, 3581213553069136794, 3832570792458673598, 4229116000815029558, 4607559183532252206, 2549045445067103154, 2945362418643204922, 3796543056967489634, 0, 3026426687086849078, 17, 17, 13, 17, 1810684542517656974, 1873505740197023470, 0, 3305649907293641706, 3859592772542589458, 3670634948617837346, 4363996051485907202, 3341678089780620494, 3895621032322132762, 3805548671455091894, 4363995290849643122, 2467980514352745106, 3125506119558613178, 2738196621250288066, 3449765456298305386, 2531030363390372730, 17, 0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 1738695854228914174, 3490297637793430082, 1838746962787048654, 3715645183669311690, 17, 17, 1757175294559305726, 3463275022390660102, 1058353278113394134, 17, 1158162614539910122, 2828268725567858506, 17, 17, 1049433026361478982, 17, 0, 17, 17, 17, 21, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 13, 4607533933688628378, 21, 17, 17, 4535132316822775682, 21, 17, 13, 4012715692810544022, 13, 17, 17, 17, 17, 2982446599755537566, 3842867242010155394, 3306089899756781566, 4607287606941187622, 3342861413247884622, 4607920462763236358, 2009115605499944054, 13, 2315949332173429402, 3333516943214041082, 2008613789667081974, 3305650575774305234, 0, 1605509879416495550, 3028111645135084346, 5, 2839452724670503274, 1560086073232244734, 3297478090603069438, 1434389921577050078, 3100080440959049078, 546627796978376398, 2378806598887086746, 952479335766301734, 2343503205133981850, 825462884578471934, 2404929899670605486, 573630802047705086, 2359964732607176390, 5, 2695768290378128998, 5, 2569913551615433782, 881063924370251046, 2029201087923231426, 5, 2065458274567723338, 610513128207556606, 1884540395489075158, 655883376368033502, 1957081320173608070, 0, 13, 4311682068703745474, 13, 4607920522021702130, 4608281067338540738, 4608364742460602514, 21, 13, 13, 3725774313065608330, 13, 4102787451890714810, 17, 4553147878873532146, 4607929516329796674, 5, 3879828337132829290, 4078365150564850082, 4519374848980375186, 13, 13, 13, 3762110816922343922, 13, 3825601171519953034, 13, 0, 21, 13, 4012714940663105298, 4607551679231411994, 2450591512783110062, 0, 1505807516490203134, 1920569055857614150, 3244372936932563850, 3995972696772434810, 4419425411311916294] ++ tail) = some tail from by
      intro tail
      rfl) suffix2905
  | decide +kernel

theorem ok_root_10_4 : run_root_10 T4_4 suffix2905 = some suffix3052 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_4 ([0, 0, 3135593671668276470, 2117517562093771482, 2026890694425345422, 2487093227455257450, 1505973111248395558, 0, 4265953463143242570, 21, 3459651844274395458, 0, 5, 4517707554079381346, 4247314568285526954, 4607655632156940554, 4104083181458692490, 21, 3215692651747612754, 4039737257081984314, 0, 2306333911087184370, 3580369369526568450, 2297933891358718026, 3904629183367877462, 17, 17, 2198457896118672162, 3553347050400950090, 17, 17, 3152527813594301222, 17, 17, 9, 17, 1938433102095325850, 3306886033794144002, 5, 1658540460626419534, 3805548904091638578, 1803350857618562086, 3378863728870037634, 1307419222066117130, 2945512485903570146, 1424996760702425210, 2820392271596229550, 1198826076408634622, 2783231788906326274, 1307471268480162610, 2846546488032089858, 0, 17, 21, 21, 21, 17, 21, 21, 21, 17, 17, 17, 17, 17, 17, 21, 4607982715257033438, 21, 4509409445209551190, 21, 4607550697122383346, 21, 4608008304823407674, 21, 4175091939803332950, 4607692443911749638, 3986574074411028558, 21, 3967678945093952762, 17, 4336974600372355670, 21, 3859882233896638634, 4607383340688504162, 5, 4347419225195813330, 5, 3509706732718790218, 0, 5, 1605869849643326806, 2866473682685926114, 5, 1227515512229993066, 2344021874159130410, 5, 709231501144759846, 2739, 1060873032001657802, 2316920557796333690, 5, 5, 953288060479479006, 2029411400232737418, 5, 0, 3942826429602862306, 13, 4608839843710129914, 21, 4140975501818729914, 21, 3636142125605098310, 13, 3537458758315782710, 13, 4508754135516484794, 4608255058077401830, 4266294229984097006, 21, 3664262366272428098, 21, 5, 13, 13, 3528811879847696130, 4609315433253442446, 3263363093110986234, 4519577727111893574, 3001264892645742906, 4095305822597289586, 0, 21, 21, 21, 21, 21, 4608149453563528498, 21, 4536578124615260202, 4608741589362587050, 0, 5, 3307836053238323530, 3996235885292034402, 4609684173854114262] ++ tail) = some tail from by
      intro tail
      rfl) suffix3052
  | decide +kernel

theorem ok_root_10_5 : run_root_10 T4_5 suffix3052 = some suffix3053 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_5 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3053
  | decide +kernel

theorem ok_root_10_6 : run_root_10 T4_6 suffix3053 = some suffix3053 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3053
  | decide +kernel

theorem ok_root_10_7 : run_root_10 T4_7 suffix3053 = some suffix3053 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3053
  | decide +kernel

theorem ok_root_10_8 : run_root_10 T4_8 suffix3053 = some suffix3053 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3053
  | decide +kernel

theorem ok_root_10_9 : run_root_10 T4_9 suffix3053 = some suffix3053 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3053
  | decide +kernel

theorem ok_root_10_10 : run_root_10 T4_10 suffix3053 = some suffix3053 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3053
  | decide +kernel

theorem ok_root_10_11 : run_root_10 T4_11 suffix3053 = some suffix3053 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3053
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix2698 = some suffix3053 := by
  have h12 : allH [] run_root_10 suffix3053 = some suffix3053 := rfl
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
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_11.v).add T2_3.v).add T3_11.v).add v.v) T1_11 T2_3 T3_11 v L5

theorem ok_root_11_0 : run_root_11 T4_0 suffix3053 = some suffix3053 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3053
  | decide +kernel

theorem ok_root_11_1 : run_root_11 T4_1 suffix3053 = some suffix3053 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3053
  | decide +kernel

theorem ok_root_11_2 : run_root_11 T4_2 suffix3053 = some suffix3053 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3053
  | decide +kernel

theorem ok_root_11_3 : run_root_11 T4_3 suffix3053 = some suffix3183 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_3 ([0, 0, 3098913087178182654, 17, 1927546820206653238, 1149633985107759102, 0, 0, 4607584618563853630, 4607919126937496590, 3026426270140181574, 0, 3535332186211044798, 4066757242242837518, 4075763609338490406, 4580167239320988626, 4607292479251771326, 4607592555111312510, 17, 17, 0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 1937415267363311614, 3350683931893698062, 17, 17, 17, 17, 17, 17, 17, 17, 17, 0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 21, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 3824512531457130494, 4608051359987674390, 2269830414449004542, 3508311746758782238, 0, 3099353654438367230, 1659287628787273726, 3126713773387247614, 3063662558148825086, 1190112986436341758, 2485993412829196254, 1050791592141991934, 2739, 17, 1, 2576495404886020094, 2740847288082735102, 2109296811479265278, 835639560083660798, 2356827978887753726, 2253525361283002366, 0, 4544605243519994942, 17, 4608016201285282650, 4608320018581661602, 4607830435134115214, 4608200626905073994, 17, 17, 2739, 4607647306704537234, 17, 17, 4021720558519381086, 17, 4105016371565157330, 4320987023928789066, 3996674000458272022, 3671685859668519930, 4086184245643667522, 4086193166289636346, 4446560335676983130, 3653481494756216126, 3995829652838051294, 4311293265562724642, 3045037153515016190, 4526123776276442750, 0, 21, 17, 4607585896825563450, 4562804085105552018, 4607205385636613502, 0, 2001474904692113406, 3482922042713509182, 3537123159895304906, 4072602730125175106] ++ tail) = some tail from by
      intro tail
      rfl) suffix3183
  | decide +kernel

noncomputable def run_root_11_4 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_11.v).add T2_3.v).add T3_11.v).add T4_4.v).add v.v) T1_11 T2_3 T3_11 T4_4 v

theorem ok_root_11_4_0 : run_root_11_4 T5_0 suffix3183 = some suffix3183 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_4 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3183
  | decide +kernel

theorem ok_root_11_4_1 : run_root_11_4 T5_1 suffix3183 = some suffix3183 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_4 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3183
  | decide +kernel

theorem ok_root_11_4_2 : run_root_11_4 T5_2 suffix3183 = some suffix3183 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_4 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3183
  | decide +kernel

theorem ok_root_11_4_3 : run_root_11_4 T5_3 suffix3183 = some suffix3183 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_4 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3183
  | decide +kernel

theorem ok_root_11_4_4 : run_root_11_4 T5_4 suffix3183 = some suffix3205 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_4 T5_4 ([0, 4608678646356949850, 4609188733945182570, 4330316601771837746, 0, 3590227011026894846, 3735076707330170278, 13, 2242868553710534654, 2658061586254028214, 13, 13, 1424766541177929726, 1983758012346539494, 1983396293905838078, 2398193197685440342, 2123501336594070326, 0, 2037448358860075006, 2370813394543451622, 3753883633845279410, 2168972496907915262] ++ tail) = some tail from by
      intro tail
      rfl) suffix3205
  | decide +kernel

theorem ok_root_11_4_5_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_11.l.v).add T4_4.l.v).add T5_5.l.v) T1_11.l T2_3.l T3_11.l T4_4.l T5_5.l suffix3206 = some suffix3207 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_11.l.v).add T4_4.l.v).add T5_5.l.v) T1_11.l T2_3.l T3_11.l T4_4.l T5_5.l ([4608397561970744146] ++ tail) = some tail from by
      intro tail
      rfl) suffix3207
  | decide +kernel

theorem ok_root_11_4_5_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_11.l.v).add T4_4.l.v).add T5_5.r.v) T1_11.l T2_3.l T3_11.l T4_4.l T5_5.r suffix3207 = some suffix3208 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_11.l.v).add T4_4.l.v).add T5_5.r.v) T1_11.l T2_3.l T3_11.l T4_4.l T5_5.r ([4608371542547454674] ++ tail) = some tail from by
      intro tail
      rfl) suffix3208
  | decide +kernel

theorem ok_root_11_4_5_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_11.l.v).add T4_4.r.v).add T5_5.l.v) T1_11.l T2_3.l T3_11.l T4_4.r T5_5.l suffix3208 = some suffix3209 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_11.l.v).add T4_4.r.v).add T5_5.l.v) T1_11.l T2_3.l T3_11.l T4_4.r T5_5.l ([4609021711282117034] ++ tail) = some tail from by
      intro tail
      rfl) suffix3209
  | decide +kernel

theorem ok_root_11_4_5_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_11.l.v).add T4_4.r.v).add T5_5.r.v) T1_11.l T2_3.l T3_11.l T4_4.r T5_5.r suffix3209 = some suffix3210 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_11.l.v).add T4_4.r.v).add T5_5.r.v) T1_11.l T2_3.l T3_11.l T4_4.r T5_5.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix3210
  | decide +kernel

theorem ok_root_11_4_5_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_11.r.v).add T4_4.l.v).add T5_5.l.v) T1_11.l T2_3.l T3_11.r T4_4.l T5_5.l suffix3210 = some suffix3211 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_11.r.v).add T4_4.l.v).add T5_5.l.v) T1_11.l T2_3.l T3_11.r T4_4.l T5_5.l ([4438007168299068034] ++ tail) = some tail from by
      intro tail
      rfl) suffix3211
  | decide +kernel

theorem ok_root_11_4_5_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_11.r.v).add T4_4.l.v).add T5_5.r.v) T1_11.l T2_3.l T3_11.r T4_4.l T5_5.r suffix3211 = some suffix3212 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_11.r.v).add T4_4.l.v).add T5_5.r.v) T1_11.l T2_3.l T3_11.r T4_4.l T5_5.r ([4608880560421161698] ++ tail) = some tail from by
      intro tail
      rfl) suffix3212
  | decide +kernel

theorem ok_root_11_4_5_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_11.r.v).add T4_4.r.v).add T5_5.l.v) T1_11.l T2_3.l T3_11.r T4_4.r T5_5.l suffix3212 = some suffix3213 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_11.r.v).add T4_4.r.v).add T5_5.l.v) T1_11.l T2_3.l T3_11.r T4_4.r T5_5.l ([4249225420233681242] ++ tail) = some tail from by
      intro tail
      rfl) suffix3213
  | decide +kernel

theorem ok_root_11_4_5_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_11.r.v).add T4_4.r.v).add T5_5.r.v) T1_11.l T2_3.l T3_11.r T4_4.r T5_5.r suffix3213 = some suffix3214 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_11.r.v).add T4_4.r.v).add T5_5.r.v) T1_11.l T2_3.l T3_11.r T4_4.r T5_5.r ([4474308644427934106] ++ tail) = some tail from by
      intro tail
      rfl) suffix3214
  | decide +kernel

theorem ok_root_11_4_5_b8_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_11.l.l.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_11.l.l T2_3.r.l T3_11.l.l T4_4.l.l T5_5.l.l suffix3215 = some suffix3216 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_11.l.l.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_11.l.l T2_3.r.l T3_11.l.l T4_4.l.l T5_5.l.l ([4607566035238518150] ++ tail) = some tail from by
      intro tail
      rfl) suffix3216
  | decide +kernel

theorem ok_root_11_4_5_b8_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_11.l.l.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_11.l.l T2_3.r.l T3_11.l.l T4_4.l.l T5_5.l.r suffix3216 = some suffix3217 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_11.l.l.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_11.l.l T2_3.r.l T3_11.l.l T4_4.l.l T5_5.l.r ([4607813025160112730] ++ tail) = some tail from by
      intro tail
      rfl) suffix3217
  | decide +kernel

theorem ok_root_11_4_5_b8_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_11.l.l.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_11.l.l T2_3.r.l T3_11.l.l T4_4.l.r T5_5.l.l suffix3217 = some suffix3218 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_11.l.l.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_11.l.l T2_3.r.l T3_11.l.l T4_4.l.r T5_5.l.l ([4608361970281102186] ++ tail) = some tail from by
      intro tail
      rfl) suffix3218
  | decide +kernel

theorem ok_root_11_4_5_b8_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_11.l.l.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_11.l.l T2_3.r.l T3_11.l.l T4_4.l.r T5_5.l.r suffix3218 = some suffix3219 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_11.l.l.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_11.l.l T2_3.r.l T3_11.l.l T4_4.l.r T5_5.l.r ([4608388997823121642] ++ tail) = some tail from by
      intro tail
      rfl) suffix3219
  | decide +kernel

theorem ok_root_11_4_5_b8_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_11.l.r.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_11.l.l T2_3.r.l T3_11.l.r T4_4.l.l T5_5.l.l suffix3219 = some suffix3220 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_11.l.r.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_11.l.l T2_3.r.l T3_11.l.r T4_4.l.l T5_5.l.l ([4374063970158071118] ++ tail) = some tail from by
      intro tail
      rfl) suffix3220
  | decide +kernel

theorem ok_root_11_4_5_b8_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_11.l.r.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_11.l.l T2_3.r.l T3_11.l.r T4_4.l.l T5_5.l.r suffix3220 = some suffix3221 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_11.l.r.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_11.l.l T2_3.r.l T3_11.l.r T4_4.l.l T5_5.l.r ([4608155131905551186] ++ tail) = some tail from by
      intro tail
      rfl) suffix3221
  | decide +kernel

theorem ok_root_11_4_5_b8_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_11.l.r.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_11.l.l T2_3.r.l T3_11.l.r T4_4.l.r T5_5.l.l suffix3221 = some suffix3222 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_11.l.r.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_11.l.l T2_3.r.l T3_11.l.r T4_4.l.r T5_5.l.l ([4320579326846553026] ++ tail) = some tail from by
      intro tail
      rfl) suffix3222
  | decide +kernel

theorem ok_root_11_4_5_b8_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_11.l.r.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_11.l.l T2_3.r.l T3_11.l.r T4_4.l.r T5_5.l.r suffix3222 = some suffix3223 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_11.l.r.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_11.l.l T2_3.r.l T3_11.l.r T4_4.l.r T5_5.l.r ([4608634330390620698] ++ tail) = some tail from by
      intro tail
      rfl) suffix3223
  | decide +kernel

theorem ok_root_11_4_5_b8_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.r.v).add T3_11.l.l.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_11.l.l T2_3.r.r T3_11.l.l T4_4.l.l T5_5.l.l suffix3223 = some suffix3256 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.r.v).add T3_11.l.l.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_11.l.l T2_3.r.r T3_11.l.l T4_4.l.l T5_5.l.l ([0, 17, 17, 2171048114915954214, 3413734413628869138, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 1838621897476239358, 3571360168167345718, 1703848195110977534, 3967676910515117582, 2036832464485167102, 3490408628473974782, 1947041887132594174, 3598758739615485878, 1180335576446636030, 2976885743627369654, 1262025223089442294, 2810252399038048946, 17, 17, 1405919516468137982, 2846280083216698670] ++ tail) = some tail from by
      intro tail
      rfl) suffix3256
  | decide +kernel

theorem ok_root_11_4_5_b8_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.r.v).add T3_11.l.l.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_11.l.l T2_3.r.r T3_11.l.l T4_4.l.l T5_5.l.r suffix3256 = some suffix3289 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.r.v).add T3_11.l.l.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_11.l.l T2_3.r.r T3_11.l.l T4_4.l.l T5_5.l.r ([0, 17, 21, 17, 21, 17, 17, 17, 21, 17, 17, 17, 17, 17, 17, 17, 17, 4607268148136192234, 21, 4607699303125288802, 21, 4562151955990547306, 21, 4607539830705130050, 21, 17, 17, 4030728566925846082, 21, 17, 17, 3913634014273677554, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix3289
  | decide +kernel

theorem ok_root_11_4_5_b8_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.r.v).add T3_11.l.l.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_11.l.l T2_3.r.r T3_11.l.l T4_4.l.r T5_5.l.l suffix3289 = some suffix3290 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.r.v).add T3_11.l.l.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_11.l.l T2_3.r.r T3_11.l.l T4_4.l.r T5_5.l.l ([4264914477474585410] ++ tail) = some tail from by
      intro tail
      rfl) suffix3290
  | decide +kernel

theorem ok_root_11_4_5_b8_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.r.v).add T3_11.l.l.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_11.l.l T2_3.r.r T3_11.l.l T4_4.l.r T5_5.l.r suffix3290 = some suffix3323 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.r.v).add T3_11.l.l.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_11.l.l T2_3.r.r T3_11.l.l T4_4.l.r T5_5.l.r ([0, 21, 21, 21, 21, 21, 21, 21, 21, 17, 21, 3985692940795159182, 21, 17, 21, 3850584058357081474, 21, 21, 21, 21, 21, 4607944648912840898, 21, 21, 21, 4400024123420033998, 21, 4607515707663380702, 21, 4192857286045452162, 21, 4598181570860107034, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix3323
  | decide +kernel

theorem ok_root_11_4_5_b8_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.r.v).add T3_11.l.r.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_11.l.l T2_3.r.r T3_11.l.r T4_4.l.l T5_5.l.l suffix3323 = some suffix3324 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.r.v).add T3_11.l.r.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_11.l.l T2_3.r.r T3_11.l.r T4_4.l.l T5_5.l.l ([3976683116766031326] ++ tail) = some tail from by
      intro tail
      rfl) suffix3324
  | decide +kernel

theorem ok_root_11_4_5_b8_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.r.v).add T3_11.l.r.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_11.l.l T2_3.r.r T3_11.l.r T4_4.l.l T5_5.l.r suffix3324 = some suffix3325 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.r.v).add T3_11.l.r.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_11.l.l T2_3.r.r T3_11.l.r T4_4.l.l T5_5.l.r ([4472079891065850642] ++ tail) = some tail from by
      intro tail
      rfl) suffix3325
  | decide +kernel

theorem ok_root_11_4_5_b8_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.r.v).add T3_11.l.r.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_11.l.l T2_3.r.r T3_11.l.r T4_4.l.r T5_5.l.l suffix3325 = some suffix3326 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.r.v).add T3_11.l.r.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_11.l.l T2_3.r.r T3_11.l.r T4_4.l.r T5_5.l.l ([4184552146846018614] ++ tail) = some tail from by
      intro tail
      rfl) suffix3326
  | decide +kernel

theorem ok_root_11_4_5_b8_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.r.v).add T3_11.l.r.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_11.l.l T2_3.r.r T3_11.l.r T4_4.l.r T5_5.l.r suffix3326 = some suffix3359 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.r.v).add T3_11.l.r.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_11.l.l T2_3.r.r T3_11.l.r T4_4.l.r T5_5.l.r ([0, 17, 21, 21, 21, 17, 21, 13, 21, 17, 17, 17, 21, 17, 17, 17, 17, 4607908308910050162, 21, 21, 21, 13, 21, 13, 21, 4174841817796110922, 21, 4499101025737214178, 21, 17, 17, 13, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix3359
  | decide +kernel

theorem ok_root_11_4_5_b8_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.l.v).add T3_11.l.l.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_11.l.r T2_3.r.l T3_11.l.l T4_4.l.l T5_5.l.l suffix3359 = some suffix3360 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.l.v).add T3_11.l.l.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_11.l.r T2_3.r.l T3_11.l.l T4_4.l.l T5_5.l.l ([4104320176747454014] ++ tail) = some tail from by
      intro tail
      rfl) suffix3360
  | decide +kernel

theorem ok_root_11_4_5_b8_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.l.v).add T3_11.l.l.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_11.l.r T2_3.r.l T3_11.l.l T4_4.l.l T5_5.l.r suffix3360 = some suffix3361 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.l.v).add T3_11.l.l.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_11.l.r T2_3.r.l T3_11.l.l T4_4.l.l T5_5.l.r ([4608591899602426706] ++ tail) = some tail from by
      intro tail
      rfl) suffix3361
  | decide +kernel

theorem ok_root_11_4_5_b8_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.l.v).add T3_11.l.l.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_11.l.r T2_3.r.l T3_11.l.l T4_4.l.r T5_5.l.l suffix3361 = some suffix3362 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.l.v).add T3_11.l.l.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_11.l.r T2_3.r.l T3_11.l.l T4_4.l.r T5_5.l.l ([3996787811104594850] ++ tail) = some tail from by
      intro tail
      rfl) suffix3362
  | decide +kernel

theorem ok_root_11_4_5_b8_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.l.v).add T3_11.l.l.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_11.l.r T2_3.r.l T3_11.l.l T4_4.l.r T5_5.l.r suffix3362 = some suffix3363 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.l.v).add T3_11.l.l.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_11.l.r T2_3.r.l T3_11.l.l T4_4.l.r T5_5.l.r ([4609066614351354290] ++ tail) = some tail from by
      intro tail
      rfl) suffix3363
  | decide +kernel

theorem ok_root_11_4_5_b8_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.l.v).add T3_11.l.r.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_11.l.r T2_3.r.l T3_11.l.r T4_4.l.l T5_5.l.l suffix3363 = some suffix3364 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.l.v).add T3_11.l.r.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_11.l.r T2_3.r.l T3_11.l.r T4_4.l.l T5_5.l.l ([4572860069876588438] ++ tail) = some tail from by
      intro tail
      rfl) suffix3364
  | decide +kernel

theorem ok_root_11_4_5_b8_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.l.v).add T3_11.l.r.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_11.l.r T2_3.r.l T3_11.l.r T4_4.l.l T5_5.l.r suffix3364 = some suffix3365 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.l.v).add T3_11.l.r.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_11.l.r T2_3.r.l T3_11.l.r T4_4.l.l T5_5.l.r ([4608810766539754510] ++ tail) = some tail from by
      intro tail
      rfl) suffix3365
  | decide +kernel

theorem ok_root_11_4_5_b8_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.l.v).add T3_11.l.r.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_11.l.r T2_3.r.l T3_11.l.r T4_4.l.r T5_5.l.l suffix3365 = some suffix3366 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.l.v).add T3_11.l.r.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_11.l.r T2_3.r.l T3_11.l.r T4_4.l.r T5_5.l.l ([4501321445913820462] ++ tail) = some tail from by
      intro tail
      rfl) suffix3366
  | decide +kernel

theorem ok_root_11_4_5_b8_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.l.v).add T3_11.l.r.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_11.l.r T2_3.r.l T3_11.l.r T4_4.l.r T5_5.l.r suffix3366 = some suffix3367 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.l.v).add T3_11.l.r.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_11.l.r T2_3.r.l T3_11.l.r T4_4.l.r T5_5.l.r ([4609206350819576498] ++ tail) = some tail from by
      intro tail
      rfl) suffix3367
  | decide +kernel

theorem ok_root_11_4_5_b8_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.r.v).add T3_11.l.l.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_11.l.r T2_3.r.r T3_11.l.l T4_4.l.l T5_5.l.l suffix3367 = some suffix3398 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.r.v).add T3_11.l.l.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_11.l.r T2_3.r.r T3_11.l.l T4_4.l.l T5_5.l.l ([0, 1551561852151398398, 3226223922743787518, 1515911442040102678, 2974647132931235006, 1, 3091018210256367614, 1704789118288805886, 3163471491468451838, 870973054338899966, 2739, 610168991289343998, 2739, 1280641633185648638, 2739, 1141329077904617470, 2739, 1408300322715082638, 2642075942964436454, 5, 2794915867199807486, 1534418008775409662, 2813405177791430654, 664881015227138046, 2739, 827257038600937046, 2739, 1078833261432672254, 2739, 944059515883126782, 2739] ++ tail) = some tail from by
      intro tail
      rfl) suffix3398
  | decide +kernel

theorem ok_root_11_4_5_b8_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.r.v).add T3_11.l.l.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_11.l.r T2_3.r.r T3_11.l.l T4_4.l.l T5_5.l.r suffix3398 = some suffix3431 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.r.v).add T3_11.l.l.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_11.l.r T2_3.r.r T3_11.l.l T4_4.l.l T5_5.l.r ([0, 4608460404510779922, 21, 4608935522881484930, 21, 4608243740331420830, 21, 4608670377069423466, 21, 2739, 4607946391441048938, 2739, 4608263137062085658, 2739, 4607760874431260586, 2739, 4608051171618571914, 4438740261278849874, 21, 3898545663985588578, 21, 4411356838097907078, 4537203150852688162, 4609990168144075990, 21, 2739, 4608945103750792738, 2739, 4609270636954543306, 2739, 4608680366077741146, 2739, 4608979433659524930] ++ tail) = some tail from by
      intro tail
      rfl) suffix3431
  | decide +kernel

theorem ok_root_11_4_5_b8_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.r.v).add T3_11.l.l.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_11.l.r T2_3.r.r T3_11.l.l T4_4.l.r T5_5.l.l suffix3431 = some suffix3451 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.r.v).add T3_11.l.l.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_11.l.r T2_3.r.r T3_11.l.l T4_4.l.r T5_5.l.l ([0, 2794846470535125618, 1579075408710877182, 3191003366184460078, 5, 2912106379302935514, 907793981193067862, 3082157608618957194, 5, 2344328668467173402, 925508200093614078, 2550383800920383486, 844830791652425438, 2452061927749196802, 2687427877544140118, 2092681113611803194, 764320228749385726, 2137663285372132870, 5, 2164834811980553082] ++ tail) = some tail from by
      intro tail
      rfl) suffix3451
  | decide +kernel

theorem ok_root_11_4_5_b8_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.r.v).add T3_11.l.l.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_11.l.r T2_3.r.r T3_11.l.l T4_4.l.r T5_5.l.r suffix3451 = some suffix3482 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.r.v).add T3_11.l.l.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_11.l.r T2_3.r.r T3_11.l.l T4_4.l.r T5_5.l.r ([0, 4429275520949032658, 21, 5, 21, 4609119141466298866, 21, 21, 21, 4054702550832649994, 21, 4023688295455134510, 21, 2743, 21, 2743, 21, 5, 21, 4268033436918225634, 21, 5, 21, 3461547302454302442, 21, 5, 21, 2743, 21, 3717802931802609950, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix3482
  | decide +kernel

theorem ok_root_11_4_5_b8_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.r.v).add T3_11.l.r.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_11.l.r T2_3.r.r T3_11.l.r T4_4.l.l T5_5.l.l suffix3482 = some suffix3491 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.r.v).add T3_11.l.r.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_11.l.r T2_3.r.r T3_11.l.r T4_4.l.l T5_5.l.l ([0, 3118346924094992326, 2712007189486800894, 1524011350775205886, 2694265289832697822, 13, 2912078988947132414, 1, 2425136118800895998] ++ tail) = some tail from by
      intro tail
      rfl) suffix3491
  | decide +kernel

theorem ok_root_11_4_5_b8_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.r.v).add T3_11.l.r.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_11.l.r T2_3.r.r T3_11.l.r T4_4.l.l T5_5.l.r suffix3491 = some suffix3519 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.r.v).add T3_11.l.r.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_11.l.r T2_3.r.r T3_11.l.r T4_4.l.l T5_5.l.r ([0, 4608163565976317566, 4608380191090862618, 4608546110550797734, 21, 4095337771234381198, 21, 4354985672607800878, 4607680970692352402, 4607380474097987014, 4607953598371678386, 17, 17, 3941516094903221614, 4607961659874679410, 4312048024460103326, 4410987367832431210, 4609672310307557070, 21, 1, 21, 4410176989158715390, 4599522851440683562, 4608766106862006158, 4608802652646844754, 1, 4050372143398629062, 4608713931398851314] ++ tail) = some tail from by
      intro tail
      rfl) suffix3519
  | decide +kernel

theorem ok_root_11_4_5_b8_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.r.v).add T3_11.l.r.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_11.l.r T2_3.r.r T3_11.l.r T4_4.l.r T5_5.l.l suffix3519 = some suffix3545 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.r.v).add T3_11.l.r.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_11.l.r T2_3.r.r T3_11.l.r T4_4.l.r T5_5.l.l ([0, 1876048482453876734, 3109691568879398726, 1750290809540460542, 3164139385055256318, 13, 13, 13, 1389176015365361662, 2667591138119831374, 1200332763367997438, 2658926986991365862, 13, 13, 13, 13, 2939513900305571838, 2912866325808291614, 2984461592144514774, 1218787283630538750, 2389511839350235134, 1061513226606804990, 2363009185765007358, 2623425954233290542, 13, 2596703423891443430] ++ tail) = some tail from by
      intro tail
      rfl) suffix3545
  | decide +kernel

theorem ok_root_11_4_5_b8_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.r.v).add T3_11.l.r.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_11.l.r T2_3.r.r T3_11.l.r T4_4.l.r T5_5.l.r suffix3545 = some suffix3578 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.r.v).add T3_11.l.r.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_11.l.r T2_3.r.r T3_11.l.r T4_4.l.r T5_5.l.r ([0, 4608950791348907142, 21, 21, 21, 4077596051885075678, 21, 4149917528939793478, 21, 2743, 21, 4608287276521745138, 21, 3923796365794864294, 4608216729673189786, 4014105853121948642, 21, 4610094549019991478, 21, 4610516959493307478, 21, 4240490897954606606, 21, 4303866748455972198, 21, 2743, 4609084145163765842, 4609865963230665742, 21, 4005687991227067862, 4608977762976754218, 4078079837109742870, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix3578
  | decide +kernel

theorem ok_root_11_4_5_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_11.l.v).add T4_4.l.v).add T5_5.l.v) T1_11.l T2_3.r T3_11.l T4_4.l T5_5.l suffix3214 = some suffix3578 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_11.l T2_3.r T3_11.l T4_4.l T5_5.l suffix3215 = some suffix3578
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix3359)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix3223)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3219)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3217)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3216)
            · exact ok_root_11_4_5_b8_b0
            · exact ok_root_11_4_5_b8_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3218)
            · exact ok_root_11_4_5_b8_b2
            · exact ok_root_11_4_5_b8_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3221)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3220)
            · exact ok_root_11_4_5_b8_b4
            · exact ok_root_11_4_5_b8_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3222)
            · exact ok_root_11_4_5_b8_b6
            · exact ok_root_11_4_5_b8_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3323)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3289)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3256)
            · exact ok_root_11_4_5_b8_b8
            · exact ok_root_11_4_5_b8_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3290)
            · exact ok_root_11_4_5_b8_b10
            · exact ok_root_11_4_5_b8_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3325)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3324)
            · exact ok_root_11_4_5_b8_b12
            · exact ok_root_11_4_5_b8_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3326)
            · exact ok_root_11_4_5_b8_b14
            · exact ok_root_11_4_5_b8_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix3367)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3363)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3361)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3360)
            · exact ok_root_11_4_5_b8_b16
            · exact ok_root_11_4_5_b8_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3362)
            · exact ok_root_11_4_5_b8_b18
            · exact ok_root_11_4_5_b8_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3365)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3364)
            · exact ok_root_11_4_5_b8_b20
            · exact ok_root_11_4_5_b8_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3366)
            · exact ok_root_11_4_5_b8_b22
            · exact ok_root_11_4_5_b8_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3482)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3431)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3398)
            · exact ok_root_11_4_5_b8_b24
            · exact ok_root_11_4_5_b8_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3451)
            · exact ok_root_11_4_5_b8_b26
            · exact ok_root_11_4_5_b8_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3519)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3491)
            · exact ok_root_11_4_5_b8_b28
            · exact ok_root_11_4_5_b8_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3545)
            · exact ok_root_11_4_5_b8_b30
            · exact ok_root_11_4_5_b8_b31

theorem ok_root_11_4_5_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_11.l.v).add T4_4.l.v).add T5_5.r.v) T1_11.l T2_3.r T3_11.l T4_4.l T5_5.r suffix3578 = some suffix3598 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_11.l.v).add T4_4.l.v).add T5_5.r.v) T1_11.l T2_3.r T3_11.l T4_4.l T5_5.r ([0, 21, 21, 21, 21, 21, 21, 4607426013761685722, 21, 21, 21, 21, 21, 21, 4608104514906228618, 21, 21, 4608253103326947650, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix3598
  | decide +kernel

theorem ok_root_11_4_5_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_11.l.v).add T4_4.r.v).add T5_5.l.v) T1_11.l T2_3.r T3_11.l T4_4.r T5_5.l suffix3598 = some suffix3654 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_11.l.v).add T4_4.r.v).add T5_5.l.v) T1_11.l T2_3.r T3_11.l T4_4.r T5_5.l ([0, 4608933836766632346, 21, 4483051961361267378, 21, 4609443288549013866, 21, 4607997229825898706, 4608182608135775738, 4608767617170945106, 4392223505346914962, 4608335512965097466, 4608801157140822194, 4608766745062442570, 5, 4609733387295603618, 4609505401246693738, 21, 3609566419487824242, 4609084361936230058, 4609541733238232346, 4276115077167741874, 0, 21, 21, 21, 21, 21, 21, 21, 21, 4608819555778656258, 21, 4609295253877495114, 21, 4248504140270889714, 21, 4609064961561626962, 21, 21, 21, 5, 21, 21, 21, 21, 4222935284926388594, 21, 3709622328976480106, 21, 4312671638304975942, 21, 4610428406906190554, 21, 4330501767176395146, 4609470449381537538] ++ tail) = some tail from by
      intro tail
      rfl) suffix3654
  | decide +kernel

theorem ok_root_11_4_5_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_11.l.v).add T4_4.r.v).add T5_5.r.v) T1_11.l T2_3.r T3_11.l T4_4.r T5_5.r suffix3654 = some suffix3669 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_11.l.v).add T4_4.r.v).add T5_5.r.v) T1_11.l T2_3.r T3_11.l T4_4.r T5_5.r ([0, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix3669
  | decide +kernel

theorem ok_root_11_4_5_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_11.r.v).add T4_4.l.v).add T5_5.l.v) T1_11.l T2_3.r T3_11.r T4_4.l T5_5.l suffix3669 = some suffix3681 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_11.r.v).add T4_4.l.v).add T5_5.l.v) T1_11.l T2_3.r T3_11.r T4_4.l T5_5.l ([0, 13, 13, 4589726578391124994, 13, 4383225100915583618, 13, 4492331838066256674, 4608466739660410054, 13, 4437866430240819986, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix3681
  | decide +kernel

theorem ok_root_11_4_5_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_11.r.v).add T4_4.l.v).add T5_5.r.v) T1_11.l T2_3.r T3_11.r T4_4.l T5_5.r suffix3681 = some suffix3687 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_11.r.v).add T4_4.l.v).add T5_5.r.v) T1_11.l T2_3.r T3_11.r T4_4.l T5_5.r ([0, 21, 4608286927272601866, 21, 4608529308244970082, 4608907205828544842] ++ tail) = some tail from by
      intro tail
      rfl) suffix3687
  | decide +kernel

theorem ok_root_11_4_5_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_11.r.v).add T4_4.r.v).add T5_5.l.v) T1_11.l T2_3.r T3_11.r T4_4.r T5_5.l suffix3687 = some suffix3719 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_11.r.v).add T4_4.r.v).add T5_5.l.v) T1_11.l T2_3.r T3_11.r T4_4.r T5_5.l ([0, 13, 4285043110634678714, 3997085413894556162, 4519406213369645274, 13, 13, 13, 13, 13, 4401582547312675178, 3924605607660267970, 4608932917121132570, 13, 13, 13, 13, 13, 4492551740794120754, 4177554854246242938, 21, 13, 13, 4042367700085492146, 3681780663169190618, 4438191886093314514, 3916143765937629746, 4609539864383604890, 13, 13, 13, 4006145389129296218] ++ tail) = some tail from by
      intro tail
      rfl) suffix3719
  | decide +kernel

theorem ok_root_11_4_5_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_11.r.v).add T4_4.r.v).add T5_5.r.v) T1_11.l T2_3.r T3_11.r T4_4.r T5_5.r suffix3719 = some suffix3743 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_11.r.v).add T4_4.r.v).add T5_5.r.v) T1_11.l T2_3.r T3_11.r T4_4.r T5_5.r ([0, 21, 21, 21, 21, 21, 21, 21, 21, 21, 13, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 4366257436838185290, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix3743
  | decide +kernel

theorem ok_root_11_4_5_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_11.l.v).add T4_4.l.v).add T5_5.l.v) T1_11.r T2_3.l T3_11.l T4_4.l T5_5.l suffix3743 = some suffix3743 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_11.l.v).add T4_4.l.v).add T5_5.l.v) T1_11.r T2_3.l T3_11.l T4_4.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3743
  | decide +kernel

theorem ok_root_11_4_5_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_11.l.v).add T4_4.l.v).add T5_5.r.v) T1_11.r T2_3.l T3_11.l T4_4.l T5_5.r suffix3743 = some suffix3743 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_11.l.v).add T4_4.l.v).add T5_5.r.v) T1_11.r T2_3.l T3_11.l T4_4.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3743
  | decide +kernel

theorem ok_root_11_4_5_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_11.l.v).add T4_4.r.v).add T5_5.l.v) T1_11.r T2_3.l T3_11.l T4_4.r T5_5.l suffix3743 = some suffix3743 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_11.l.v).add T4_4.r.v).add T5_5.l.v) T1_11.r T2_3.l T3_11.l T4_4.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3743
  | decide +kernel

theorem ok_root_11_4_5_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_11.l.v).add T4_4.r.v).add T5_5.r.v) T1_11.r T2_3.l T3_11.l T4_4.r T5_5.r suffix3743 = some suffix3743 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_11.l.v).add T4_4.r.v).add T5_5.r.v) T1_11.r T2_3.l T3_11.l T4_4.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3743
  | decide +kernel

theorem ok_root_11_4_5_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_11.r.v).add T4_4.l.v).add T5_5.l.v) T1_11.r T2_3.l T3_11.r T4_4.l T5_5.l suffix3743 = some suffix3743 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_11.r.v).add T4_4.l.v).add T5_5.l.v) T1_11.r T2_3.l T3_11.r T4_4.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3743
  | decide +kernel

theorem ok_root_11_4_5_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_11.r.v).add T4_4.l.v).add T5_5.r.v) T1_11.r T2_3.l T3_11.r T4_4.l T5_5.r suffix3743 = some suffix3743 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_11.r.v).add T4_4.l.v).add T5_5.r.v) T1_11.r T2_3.l T3_11.r T4_4.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3743
  | decide +kernel


end MUB6Joint.Seed0Native.Slab11_03
