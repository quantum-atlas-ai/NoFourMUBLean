import MUB6Joint.FirstArithmetic.Parts.Slab06_00.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab06_00
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_6.v).add T2_0.v).add v.v) T1_6 T2_0 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix10 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([1905018714589285298, 53970147594629118, 1116273992447766526, 891708943906426814, 711565719213632846, 53328222390571006, 971745577485758462, 197486270633168894, 243192627881831242, 324257000166354838] ++ tail) = some tail from by
      intro tail
      rfl) suffix10
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix10 = some suffix14 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([1255622720139333630, 1606433071402315214, 395114649488920574, 737133125211262710] ++ tail) = some tail from by
      intro tail
      rfl) suffix14
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix14 = some suffix43 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([3725360905008664438, 3253147049854430018, 0, 0, 1, 3173271801368366822, 1, 1, 1, 0, 9, 3164316579808415598, 9, 3466285178818578738, 2443469628203081558, 0, 2893864671239413758, 2948030659665563222, 1, 2479577013532438526, 1939180740802736126, 9, 2254441261527560174, 0, 9, 2695907755744325254, 9, 2435260866455157330, 634453390307289182] ++ tail) = some tail from by
      intro tail
      rfl) suffix43
  | decide +kernel

noncomputable def run_root_3 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_6.v).add T2_0.v).add T3_3.v).add v.v) T1_6 T2_0 T3_3 v L5

theorem ok_root_3_0 : run_root_3 T4_0 suffix43 = some suffix44 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_0 ([4277241077875863918] ++ tail) = some tail from by
      intro tail
      rfl) suffix44
  | decide +kernel

theorem ok_root_3_1 : run_root_3 T4_1 suffix44 = some suffix46 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_1 ([3035949523440991090, 2874572002749795242] ++ tail) = some tail from by
      intro tail
      rfl) suffix46
  | decide +kernel

theorem ok_root_3_2 : run_root_3 T4_2 suffix46 = some suffix70 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_2 ([0, 3555761058915106814, 3118568599012339710, 3126907578581774334, 0, 3664172175161134694, 3952762078730972502, 4276177625935040510, 4033448460247411934, 3717299293793800190, 3510706401244229630, 3709154102629232150, 3744163369370349566, 3654539161855511838, 9, 3673082437005101882, 3537033455208771550, 3807617893801336174, 3850583360492195598, 4031324204350258334, 0, 13, 5, 3464877804522920298] ++ tail) = some tail from by
      intro tail
      rfl) suffix70
  | decide +kernel

noncomputable def run_root_3_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_6.v).add T2_0.v).add T3_3.v).add T4_3.v).add v.v) T1_6 T2_0 T3_3 T4_3 v

theorem ok_root_3_3_0 : run_root_3_3 T5_0 suffix70 = some suffix70 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_3 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix70
  | decide +kernel

theorem ok_root_3_3_1 : run_root_3_3 T5_1 suffix70 = some suffix70 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_3 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix70
  | decide +kernel

theorem ok_root_3_3_2 : run_root_3_3 T5_2 suffix70 = some suffix71 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_3 T5_2 ([2938267625240665358] ++ tail) = some tail from by
      intro tail
      rfl) suffix71
  | decide +kernel

theorem ok_root_3_3_3 : run_root_3_3 T5_3 suffix71 = some suffix104 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_3 T5_3 ([0, 3235812916770905998, 3434278776421850958, 3236173624642084518, 3780713166875401958, 3519715812824849630, 2713236713001787390, 0, 1, 1, 1, 2984059028101210110, 1, 1, 1, 1, 1, 1, 2893723384481955838, 1, 1, 1, 2470438431604834302, 3262447057356701694, 2920552173131538014, 3244872866152345046, 3019833922919791974, 4094928116156538550, 3816391360957652286, 2045086521833979902, 2281138022634995710, 3279490054431080446, 2928944354120703886] ++ tail) = some tail from by
      intro tail
      rfl) suffix104
  | decide +kernel

theorem ok_root_3_3_4_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_3.l.v).add T4_3.l.v).add T5_4.l.v) T1_6.l T2_0.l T3_3.l T4_3.l T5_4.l suffix105 = some suffix123 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_3.l.v).add T4_3.l.v).add T5_4.l.v) T1_6.l T2_0.l T3_3.l T4_3.l T5_4.l ([0, 21, 9, 9, 9, 9, 9, 9, 9, 3619083471157334014, 3655270215490113278, 3425675484481847134, 3380735918814547406, 9, 9, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix123
  | decide +kernel

theorem ok_root_3_3_4_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_3.l.v).add T4_3.l.v).add T5_4.r.v) T1_6.l T2_0.l T3_3.l T4_3.l T5_4.r suffix123 = some suffix128 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_3.l.v).add T4_3.l.v).add T5_4.r.v) T1_6.l T2_0.l T3_3.l T4_3.l T5_4.r ([0, 3691456886917443086, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix128
  | decide +kernel

theorem ok_root_3_3_4_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_3.l.v).add T4_3.r.v).add T5_4.l.v) T1_6.l T2_0.l T3_3.l T4_3.r T5_4.l suffix128 = some suffix133 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_3.l.v).add T4_3.r.v).add T5_4.l.v) T1_6.l T2_0.l T3_3.l T4_3.r T5_4.l ([0, 3110687994651721334, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix133
  | decide +kernel

theorem ok_root_3_3_4_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_3.l.v).add T4_3.r.v).add T5_4.r.v) T1_6.l T2_0.l T3_3.l T4_3.r T5_4.r suffix133 = some suffix136 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_3.l.v).add T4_3.r.v).add T5_4.r.v) T1_6.l T2_0.l T3_3.l T4_3.r T5_4.r ([0, 17, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix136
  | decide +kernel

theorem ok_root_3_3_4_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_3.r.v).add T4_3.l.v).add T5_4.l.v) T1_6.l T2_0.l T3_3.r T4_3.l T5_4.l suffix136 = some suffix152 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_3.r.v).add T4_3.l.v).add T5_4.l.v) T1_6.l T2_0.l T3_3.r T4_3.l T5_4.l ([0, 21, 3862550770328464510, 21, 4132484341111779326, 3898386302684602366, 3952701652834680518, 21, 4609998423205297854, 21, 21, 21, 3861882980222639870, 3718057633720659118, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix152
  | decide +kernel

theorem ok_root_3_3_4_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_3.r.v).add T4_3.l.v).add T5_4.r.v) T1_6.l T2_0.l T3_3.r T4_3.l T5_4.r suffix152 = some suffix165 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_3.r.v).add T4_3.l.v).add T5_4.r.v) T1_6.l T2_0.l T3_3.r T4_3.l T5_4.r ([0, 3853771788456536906, 4231817949513428750, 3916892229861043502, 4007284515300273122, 4610402283200564422, 4259318935119186466, 4069266786076716318, 4150594826589391778, 3691290693158005490, 3772653999563286834, 4609734634645727538, 4610226464379242002] ++ tail) = some tail from by
      intro tail
      rfl) suffix165
  | decide +kernel

theorem ok_root_3_3_4_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_3.r.v).add T4_3.r.v).add T5_4.l.v) T1_6.l T2_0.l T3_3.r T4_3.r T5_4.l suffix165 = some suffix181 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_3.r.v).add T4_3.r.v).add T5_4.l.v) T1_6.l T2_0.l T3_3.r T4_3.r T5_4.l ([0, 3781601442935512166, 9, 4610672569392314722, 5, 3601821902995815718, 3120509459575651186, 5, 3880812156148521818, 5, 3475014084502887710, 3344629073649724090, 9, 3744702542488017538, 4610035870555379770, 3336076604911858778] ++ tail) = some tail from by
      intro tail
      rfl) suffix181
  | decide +kernel

theorem ok_root_3_3_4_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_3.r.v).add T4_3.r.v).add T5_4.r.v) T1_6.l T2_0.l T3_3.r T4_3.r T5_4.r suffix181 = some suffix195 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_3.r.v).add T4_3.r.v).add T5_4.r.v) T1_6.l T2_0.l T3_3.r T4_3.r T5_4.r ([0, 4521039685678769898, 3529948511516142418, 3539298135629228426, 4611410436326423018, 4242387194542032498, 3436245021928527346, 17, 3299821354888530130, 3309140377359566530, 4430484844318344258, 4241878270698266630, 3327728820317020166, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix195
  | decide +kernel

theorem ok_root_3_3_4_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_3.l.v).add T4_3.l.v).add T5_4.l.v) T1_6.l T2_0.r T3_3.l T4_3.l T5_4.l suffix195 = some suffix228 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_3.l.v).add T4_3.l.v).add T5_4.l.v) T1_6.l T2_0.r T3_3.l T4_3.l T5_4.l ([0, 1, 9, 9, 9, 3362299042113605630, 3556155650546864126, 3146399394023849982, 3308766028008517566, 1, 1, 1, 2678306120813621246, 1, 3308334474610610174, 1, 2939356423958794238, 9, 9, 9, 9, 3326006585424449534, 3483825686653529982, 3074095801103871998, 3092268237130001966, 1, 9, 1, 9, 1, 3254027619386830846, 2686680534575321086, 2840048842581839870] ++ tail) = some tail from by
      intro tail
      rfl) suffix228
  | decide +kernel

theorem ok_root_3_3_4_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_3.l.v).add T4_3.l.v).add T5_4.r.v) T1_6.l T2_0.r T3_3.l T4_3.l T5_4.r suffix228 = some suffix246 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_3.l.v).add T4_3.l.v).add T5_4.r.v) T1_6.l T2_0.r T3_3.l T4_3.l T5_4.r ([0, 3736510114599808942, 13, 3308888782469443158, 3354130885634346318, 13, 3101775667048214526, 3119969801391697590, 9, 3520012443980246558, 3619266982117788942, 9, 3137611353631255394, 9, 3492937674520883182, 13, 2894267599085080166, 2921473446651981022] ++ tail) = some tail from by
      intro tail
      rfl) suffix246
  | decide +kernel

theorem ok_root_3_3_4_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_3.l.v).add T4_3.r.v).add T5_4.l.v) T1_6.l T2_0.r T3_3.l T4_3.r T5_4.l suffix246 = some suffix258 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_3.l.v).add T4_3.r.v).add T5_4.l.v) T1_6.l T2_0.r T3_3.l T4_3.r T5_4.l ([0, 2741454269369827326, 2822699012842299110, 2227911816473075710, 2300272531594903550, 9, 2579069982273691518, 9, 1768527379301675006, 2056555462962962430, 2101907868832075670, 864056766085701414] ++ tail) = some tail from by
      intro tail
      rfl) suffix258
  | decide +kernel

theorem ok_root_3_3_4_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_3.l.v).add T4_3.r.v).add T5_4.r.v) T1_6.l T2_0.r T3_3.l T4_3.r T5_4.r suffix258 = some suffix264 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_3.l.v).add T4_3.r.v).add T5_4.r.v) T1_6.l T2_0.r T3_3.l T4_3.r T5_4.r ([0, 2813770591878442294, 2345668643227406246, 9, 2174044292700556598, 2156201031458646890] ++ tail) = some tail from by
      intro tail
      rfl) suffix264
  | decide +kernel

theorem ok_root_3_3_4_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_3.r.v).add T4_3.l.v).add T5_4.l.v) T1_6.l T2_0.r T3_3.r T4_3.l T5_4.l suffix264 = some suffix401 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_3.r.v).add T4_3.l.v).add T5_4.l.v) T1_6.l T2_0.r T3_3.r T4_3.l T5_4.l ([0, 3582693906339119102, 3799077231726407678, 3443399466798030846, 3673390343653138430, 4095936481184325630, 5, 4150463990025166846, 3343897478814367742, 3519722062297174014, 3064982629087838206, 3227358007722278910, 3780543735814643710, 5, 3573792093413515262, 3609284727289262078, 3906741633329778686, 3460992004711350270, 0, 3627843929272324094, 9, 9, 9, 21, 21, 3753918730309574654, 4006436577211469822, 3416157146387271678, 3519906788304064510, 3056309423020351486, 3128657025531531262, 3690480814087127038, 3825720434713980926, 3416131115013382142, 3546981480772083710, 9, 9, 9, 9, 21, 21, 4302830479181164526, 3816828695979551878, 3564503366482087934, 3690797403279044542, 3164202565664886782, 9, 3933244288193015806, 4176570230993858558, 3681430333880639486, 1447, 21, 3942200072560713614, 0, 21, 21, 21, 21, 3798400453633441790, 4005750388963090430, 21, 21, 21, 21, 21, 21, 4329038242612748286, 1447, 21, 21, 3316471475402346494, 3546321670733672446, 3001527905874042878, 0, 3254018738211655678, 3326216820298846206, 2867087810178678782, 2903353873610838014, 3501347213551722494, 3600549275493396478, 3181935087067832318, 3263193132020105214, 1, 3173059240245243902, 1, 2732120288150097918, 1, 3433907293388951550, 3019779052292005886, 3055974747126702078, 3343835746851573758, 3461087391490404350, 2902923298877943806, 2939233355463176118, 3663107449928445950, 3825351076095799294, 3325689841203290110, 1447, 1, 3253895403524624382, 2713719243875168254, 2722972509826330622, 3473991415809306622, 3582183084786175998, 3082504163247775742, 1447, 3914948251825336318, 3406236266730299390, 0, 3762160116691476478, 3888348566314180606, 3510231615991283710, 3636481633894703102, 21, 5, 4005196244757520310, 3600074493500440574, 3699223778984599550, 3316603168904863742, 3397799641356894206, 3978007108792197118, 5, 3753056195452100606, 4013829609430548478, 4239048812122066942, 3806853679567601662, 1447, 21, 4067424879488540342, 4607654064904412958, 3779743566848155646, 3932918412658003966, 3482717566001283070, 1447, 4337569409981579262, 3797358298089398078, 4211513073711833086] ++ tail) = some tail from by
      intro tail
      rfl) suffix401
  | decide +kernel

theorem ok_root_3_3_4_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_3.r.v).add T4_3.l.v).add T5_4.r.v) T1_6.l T2_0.r T3_3.r T4_3.l T5_4.r suffix401 = some suffix631 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_3.r.v).add T4_3.l.v).add T5_4.r.v) T1_6.l T2_0.r T3_3.r T4_3.l T5_4.r ([0, 3952427647310253950, 13, 3962042077127462870, 3673842187115818222, 4105189395501952702, 13, 4583309827409280934, 3862751479741533074, 3673037345073639326, 13, 3434857081588723710, 3290838307182751142, 3816783097867276022, 13, 3871398133888614398, 3461684822762212478, 4186227936776712038, 3844138946140081262, 0, 9, 9, 9, 9, 4375326207355375558, 4150304555695336910, 3781432457448836526, 3592413162955623362, 3646209518198640638, 3574257382712684198, 3020658560936709678, 2921632111333444758, 4006013549298798590, 3907074991814028950, 3727441677902139390, 3619548646072331822, 9, 9, 9, 9, 21, 4149979589620407194, 9, 9, 9, 9, 9, 9, 4500987217814392822, 4249023141783768494, 1447, 1451, 3709594379190332170, 4599899258884288142, 4014835928054532922, 0, 21, 4609469880378732086, 4609768612190964838, 21, 4347759253001736142, 4140787184114224654, 1451, 1451, 4608713357812858550, 4608959321740660006, 21, 4537184145624061954, 21, 4599626580110208246, 1447, 1451, 21, 4608344393917958378, 0, 21, 4375809992539679250, 4042684357829629930, 21, 3951776737270230142, 13, 3970398065674046434, 3709321228808268242, 21, 4339015936957704954, 4032982268546418938, 21, 4303295886135309778, 1, 21, 4347688883793771274, 4113695217334794570, 4447384067456645186, 3853120255266125338, 21, 4608616763346728626, 4608889081361765386, 3852767956327141374, 3564731051692190974, 0, 3407448429760999422, 3461658432936161190, 2939672631917146110, 2840668155282771542, 3717765667216740350, 3699883020977688350, 1447, 3475433174813495294, 3227242898095099902, 3290451278662127598, 2732357515946356734, 2732651815209422846, 3510582535372902398, 3528711050996076406, 1447, 3155510604888469502, 3528825828540862358, 3398344593239813598, 2804213353342717278, 2714220508453096386, 4032648170384232446, 3969782338760109710, 1447, 1447, 3344134212166094846, 3380329833953013630, 2696188221404213062, 2597188220209597758, 3717405061683269630, 3717554371700387606, 1447, 1447, 0, 13, 2750666462760545494, 13, 13, 13, 3308914277656038886, 3119815870016121818, 13, 2633669285874675326, 13, 13, 3065596752886501038, 13, 3317385275754404990, 13, 2642242019123223154, 2570281070439782714, 3789796683382086838, 13, 3200476738403752658, 3083541323148261642, 3272357731976306166, 13, 2507195358140087226, 2426227218791873130, 3564581517951610214, 13, 3110448262464912614, 2966500062718163682, 4131331384132259606, 3717396042869181434, 0, 4050565735638093822, 3933621601489866406, 1447, 1451, 4383295469725335518, 4167342589803433526, 4329525245313826814, 4293716058328456854, 3807389008276942846, 3753468820486459142, 1447, 1455, 4131164311002161150, 3987224993121799854, 3906266139835310078, 3987480079995019102, 4509325889617252326, 4275420183845465566, 1447, 1447, 21, 4608031248170880302, 1447, 1451, 4131120364134174718, 4014237794005274238, 1447, 1447, 4562748961669255110, 4328887236295470574, 4607767683944488950, 1451, 0, 13, 13, 1451, 3443520890194168626, 13, 13, 4014739171894242406, 3753715111427254914, 13, 13, 1455, 13, 13, 13, 3744496806190853470, 13, 4068474503295675414, 13, 1451, 3808066168715860018, 4356115541977975658, 4131181851214473674, 1451, 4293592912600921794, 3834287322907061462, 13, 1451, 3443177842336479746, 4112965142741027910, 13, 1451, 1455] ++ tail) = some tail from by
      intro tail
      rfl) suffix631
  | decide +kernel

theorem ok_root_3_3_4_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_3.r.v).add T4_3.r.v).add T5_4.l.v) T1_6.l T2_0.r T3_3.r T4_3.r T5_4.l suffix631 = some suffix788 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_3.r.v).add T4_3.r.v).add T5_4.l.v) T1_6.l T2_0.r T3_3.r T4_3.r T5_4.l ([0, 5, 3291178910368145294, 5, 2381602221843291230, 5, 3272588557989977174, 5, 2524876756561698542, 2624430524575326206, 5, 1714911010571164966, 5, 2804073322285899070, 5, 3002100716488630046, 0, 9, 9, 9, 9, 3200706979316113230, 3155991833676283278, 5, 2102933618690849498, 2435486279665147902, 2390643676735057542, 1445495836833226486, 9, 2840242847465086822, 2939853944329166846, 5, 1778744548512505214, 9, 9, 9, 9, 3200303217427504206, 9, 13, 9, 9, 9, 9, 9, 3002223698414411750, 1447, 1606896374647888770, 1526253664142002498, 2209828462368136238, 2147618479912688530, 3154695390897380366, 0, 5, 3943475196421217702, 5, 2624673933298768314, 21, 21, 5, 5, 5, 1459, 5, 2327097172136303450, 5, 5, 5, 4041350719716989722, 4411156018312128634, 13, 2444060413450814546, 21, 21, 2929455216175428222, 3316481620935974062, 1447, 2236357583092849010, 2074923574170457970, 5, 4121821189804923290, 5, 2659247734539687338, 5, 2516161439098476466, 2407510925058818046, 0, 2255161803435065342, 2192502662322094078, 1373077242900389678, 1161927003361312470, 2623964340838997910, 1447, 1912756987062394206, 1652203551335652886, 2119912948633100286, 2030153062253699070, 1273804296948817798, 936641237417811966, 2470780243686727646, 2426034320486785022, 1804573650255355342, 1534872217840524950, 2075009502596063230, 2048115327595376038, 621496143058198350, 1017469351472147394, 2596749743971418110, 1447, 1516520213267356846, 864690772170169574, 1912694958143037438, 1760025448497393662, 558093394233081854, 423337188240985678, 2362474336608206846, 1447, 1408266306020449662, 729168723625123462, 1597250686431534422, 1125125151613001102, 2704264793530834262, 0, 5, 1447, 5, 2155784172738714686, 5, 5, 5, 5, 2722506903061012062, 2785776950843547430, 5, 2029577632730848478, 5, 3001457281167531406, 5, 5, 2965288459096300942, 1447, 2074174709167037154, 1447, 5, 1447, 5, 1459, 2740134634305101366, 1447, 1948029630107622362, 1447, 2982845306963500182, 3562865233850538802, 5, 2591077888719591890, 5, 1813406023034083786] ++ tail) = some tail from by
      intro tail
      rfl) suffix788
  | decide +kernel

theorem ok_root_3_3_4_b15_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_0.r.l.v).add T3_3.r.l.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_6.l.l T2_0.r.l T3_3.r.l T4_3.r.l T5_4.r.l suffix789 = some suffix808 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_0.r.l.v).add T3_3.r.l.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_6.l.l T2_0.r.l T3_3.r.l T4_3.r.l T5_4.r.l ([0, 17, 3030320889503055870, 17, 17, 2804912261729419262, 17, 17, 9, 3156571473872527142, 2976409832168008918, 2193250888431983710, 2427076449787891574, 17, 17, 2868129919127822334, 2877708382738911230, 1941049095028473414, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix808
  | decide +kernel

theorem ok_root_3_3_4_b15_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_0.r.l.v).add T3_3.r.l.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_6.l.l T2_0.r.l T3_3.r.l T4_3.r.l T5_4.r.r suffix808 = some suffix809 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_0.r.l.v).add T3_3.r.l.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_6.l.l T2_0.r.l T3_3.r.l T4_3.r.l T5_4.r.r ([3319008318124239858] ++ tail) = some tail from by
      intro tail
      rfl) suffix809
  | decide +kernel

theorem ok_root_3_3_4_b15_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_0.r.l.v).add T3_3.r.l.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_6.l.l T2_0.r.l T3_3.r.l T4_3.r.r T5_4.r.l suffix809 = some suffix810 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_0.r.l.v).add T3_3.r.l.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_6.l.l T2_0.r.l T3_3.r.l T4_3.r.r T5_4.r.l ([2346373568012893082] ++ tail) = some tail from by
      intro tail
      rfl) suffix810
  | decide +kernel

theorem ok_root_3_3_4_b15_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_0.r.l.v).add T3_3.r.l.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_6.l.l T2_0.r.l T3_3.r.l T4_3.r.r T5_4.r.r suffix810 = some suffix810 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_0.r.l.v).add T3_3.r.l.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_6.l.l T2_0.r.l T3_3.r.l T4_3.r.r T5_4.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix810
  | decide +kernel

theorem ok_root_3_3_4_b15_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_0.r.l.v).add T3_3.r.r.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_6.l.l T2_0.r.l T3_3.r.r T4_3.r.l T5_4.r.l suffix810 = some suffix842 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_0.r.l.v).add T3_3.r.r.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_6.l.l T2_0.r.l T3_3.r.r T4_3.r.l T5_4.r.l ([0, 5, 3494208582222880766, 5, 17, 5, 5, 5, 5, 5, 3156148537163702270, 5, 17, 5, 5, 5, 3818178128287637422, 4125204972713901926, 2652283722417576998, 2544531359155427946, 5, 4556473128829590958, 5, 3102537823467608482, 3290936018261254062, 3453632316675809278, 2381618964292705518, 2274315141501877462, 5, 3754524850274704982, 5, 2687696373213567818] ++ tail) = some tail from by
      intro tail
      rfl) suffix842
  | decide +kernel

theorem ok_root_3_3_4_b15_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_0.r.l.v).add T3_3.r.r.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_6.l.l T2_0.r.l T3_3.r.r T4_3.r.l T5_4.r.r suffix842 = some suffix861 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_0.r.l.v).add T3_3.r.r.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_6.l.l T2_0.r.l T3_3.r.r T4_3.r.l T5_4.r.r ([0, 17, 3664914154110115238, 17, 3453148214918897366, 17, 3746928923642670094, 17, 17, 4223430876229372634, 3809170079323498562, 2967869338357192514, 3327812684032945686, 17, 17, 3790909390660934934, 3462225782667446930, 2670631462872619642, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix861
  | decide +kernel

theorem ok_root_3_3_4_b15_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_0.r.l.v).add T3_3.r.r.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_6.l.l T2_0.r.l T3_3.r.r T4_3.r.r T5_4.r.l suffix861 = some suffix862 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_0.r.l.v).add T3_3.r.r.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_6.l.l T2_0.r.l T3_3.r.r T4_3.r.r T5_4.r.l ([2570981925032302730] ++ tail) = some tail from by
      intro tail
      rfl) suffix862
  | decide +kernel

theorem ok_root_3_3_4_b15_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_0.r.l.v).add T3_3.r.r.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_6.l.l T2_0.r.l T3_3.r.r T4_3.r.r T5_4.r.r suffix862 = some suffix863 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_0.r.l.v).add T3_3.r.r.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_6.l.l T2_0.r.l T3_3.r.r T4_3.r.r T5_4.r.r ([2391409239408702890] ++ tail) = some tail from by
      intro tail
      rfl) suffix863
  | decide +kernel

theorem ok_root_3_3_4_b15_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_0.r.r.v).add T3_3.r.l.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_6.l.l T2_0.r.r T3_3.r.l T4_3.r.l T5_4.r.l suffix863 = some suffix864 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_0.r.r.v).add T3_3.r.l.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_6.l.l T2_0.r.r T3_3.r.l T4_3.r.l T5_4.r.l ([2697072345361244158] ++ tail) = some tail from by
      intro tail
      rfl) suffix864
  | decide +kernel

theorem ok_root_3_3_4_b15_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_0.r.r.v).add T3_3.r.l.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_6.l.l T2_0.r.r T3_3.r.l T4_3.r.l T5_4.r.r suffix864 = some suffix865 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_0.r.r.v).add T3_3.r.l.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_6.l.l T2_0.r.r T3_3.r.l T4_3.r.l T5_4.r.r ([2643608734036151918] ++ tail) = some tail from by
      intro tail
      rfl) suffix865
  | decide +kernel

theorem ok_root_3_3_4_b15_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_0.r.r.v).add T3_3.r.l.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_6.l.l T2_0.r.r T3_3.r.l T4_3.r.r T5_4.r.l suffix865 = some suffix866 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_0.r.r.v).add T3_3.r.l.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_6.l.l T2_0.r.r T3_3.r.l T4_3.r.r T5_4.r.l ([1310545594455997822] ++ tail) = some tail from by
      intro tail
      rfl) suffix866
  | decide +kernel

theorem ok_root_3_3_4_b15_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_0.r.r.v).add T3_3.r.l.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_6.l.l T2_0.r.r T3_3.r.l T4_3.r.r T5_4.r.r suffix866 = some suffix866 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_0.r.r.v).add T3_3.r.l.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_6.l.l T2_0.r.r T3_3.r.l T4_3.r.r T5_4.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix866
  | decide +kernel

theorem ok_root_3_3_4_b15_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_0.r.r.v).add T3_3.r.r.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_6.l.l T2_0.r.r T3_3.r.r T4_3.r.l T5_4.r.l suffix866 = some suffix898 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_0.r.r.v).add T3_3.r.r.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_6.l.l T2_0.r.r T3_3.r.r T4_3.r.l T5_4.r.l ([0, 5, 2939782344392998910, 5, 17, 5, 5, 5, 2786304093604290486, 2777525257618251774, 5, 2120321503982526110, 5, 3011299108263567158, 5, 5, 3002529737814843334, 3047956687454789630, 2219242958622825830, 2057807970967756278, 5, 3353546274317016766, 5, 2462265617579777070, 2813272966240944126, 2786532491031560190, 2083998536113855958, 1895379231689416310, 3010930149173501550, 3110246358703939366, 5, 2308993619551329486] ++ tail) = some tail from by
      intro tail
      rfl) suffix898
  | decide +kernel

theorem ok_root_3_3_4_b15_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_0.r.r.v).add T3_3.r.r.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_6.l.l T2_0.r.r T3_3.r.r T4_3.r.l T5_4.r.r suffix898 = some suffix924 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_0.r.r.v).add T3_3.r.r.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_6.l.l T2_0.r.r T3_3.r.r T4_3.r.l T5_4.r.r ([0, 2922075353722077182, 3263904671844065190, 13, 2462603627185839470, 13, 17, 13, 13, 2327319733860310478, 17, 3012332012222373742, 2787152030879829230, 17, 3461992686603787918, 3191864669808757814, 2354834123052293134, 2148213498428570250, 2741869813097512958, 13, 1625796203101052534, 17, 3191644767842901894, 2966543951194946902, 2165366245262630134, 1859982830663163118] ++ tail) = some tail from by
      intro tail
      rfl) suffix924
  | decide +kernel

theorem ok_root_3_3_4_b15_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_0.r.r.v).add T3_3.r.r.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_6.l.l T2_0.r.r T3_3.r.r T4_3.r.r T5_4.r.l suffix924 = some suffix925 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_0.r.r.v).add T3_3.r.r.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_6.l.l T2_0.r.r T3_3.r.r T4_3.r.r T5_4.r.l ([1877128387059784202] ++ tail) = some tail from by
      intro tail
      rfl) suffix925
  | decide +kernel

theorem ok_root_3_3_4_b15_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_0.r.r.v).add T3_3.r.r.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_6.l.l T2_0.r.r T3_3.r.r T4_3.r.r T5_4.r.r suffix925 = some suffix926 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_0.r.r.v).add T3_3.r.r.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_6.l.l T2_0.r.r T3_3.r.r T4_3.r.r T5_4.r.r ([1436646076294879178] ++ tail) = some tail from by
      intro tail
      rfl) suffix926
  | decide +kernel

theorem ok_root_3_3_4_b15_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_0.r.l.v).add T3_3.r.l.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_6.l.r T2_0.r.l T3_3.r.l T4_3.r.l T5_4.r.l suffix926 = some suffix957 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_0.r.l.v).add T3_3.r.l.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_6.l.r T2_0.r.l T3_3.r.l T4_3.r.l T5_4.r.l ([0, 9, 9, 9, 2948834909472271122, 2822786784795519322, 2084742920364886202, 9, 9, 9, 9, 17, 1451, 1451, 1724877068209048394, 1724771274516834602, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 1447, 1451, 1661202756354131762, 1706194475810637266] ++ tail) = some tail from by
      intro tail
      rfl) suffix957
  | decide +kernel

theorem ok_root_3_3_4_b15_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_0.r.l.v).add T3_3.r.l.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_6.l.r T2_0.r.l T3_3.r.l T4_3.r.l T5_4.r.r suffix957 = some suffix970 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_0.r.l.v).add T3_3.r.l.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_6.l.r T2_0.r.l T3_3.r.l T4_3.r.l T5_4.r.r ([0, 2723795425075079138, 17, 2570875064415898026, 17, 17, 9, 9, 9, 2471352339931690658, 2390406173636195634, 9, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix970
  | decide +kernel

theorem ok_root_3_3_4_b15_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_0.r.l.v).add T3_3.r.l.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_6.l.r T2_0.r.l T3_3.r.l T4_3.r.r T5_4.r.l suffix970 = some suffix971 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_0.r.l.v).add T3_3.r.l.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_6.l.r T2_0.r.l T3_3.r.l T4_3.r.r T5_4.r.l ([2129744157467953226] ++ tail) = some tail from by
      intro tail
      rfl) suffix971
  | decide +kernel

theorem ok_root_3_3_4_b15_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_0.r.l.v).add T3_3.r.l.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_6.l.r T2_0.r.l T3_3.r.l T4_3.r.r T5_4.r.r suffix971 = some suffix972 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_0.r.l.v).add T3_3.r.l.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_6.l.r T2_0.r.l T3_3.r.l T4_3.r.r T5_4.r.r ([2022017929484657954] ++ tail) = some tail from by
      intro tail
      rfl) suffix972
  | decide +kernel

theorem ok_root_3_3_4_b15_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_0.r.l.v).add T3_3.r.r.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_6.l.r T2_0.r.l T3_3.r.r T4_3.r.l T5_4.r.l suffix972 = some suffix1005 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_0.r.l.v).add T3_3.r.r.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_6.l.r T2_0.r.l T3_3.r.r T4_3.r.l T5_4.r.l ([0, 4151207756991224826, 3691972381777193186, 2607583226533468018, 2427350812299601202, 4609757704306349250, 4609884143484323626, 3227940891435996530, 3409224107098525742, 1451, 1451, 1459, 1459, 1459, 1451, 1459, 1459, 3718084889584059866, 3398601694277514258, 2381533351021781374, 2291513525147963574, 21, 4374950669097955334, 2857837271566843910, 2650917351987953670, 1447, 1451, 1459, 1451, 1451, 1451, 1459, 1451] ++ tail) = some tail from by
      intro tail
      rfl) suffix1005
  | decide +kernel

theorem ok_root_3_3_4_b15_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_0.r.l.v).add T3_3.r.r.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_6.l.r T2_0.r.l T3_3.r.r T4_3.r.l T5_4.r.r suffix1005 = some suffix1037 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_0.r.l.v).add T3_3.r.r.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_6.l.r T2_0.r.l T3_3.r.r T4_3.r.l T5_4.r.r ([0, 3453448555496146570, 3291556227199972402, 2292260123607630686, 17, 4610385086631199686, 1, 2850398778369073158, 1, 1451, 3174822666816607906, 1459, 17, 1451, 4088366867799737418, 1459, 2256301250086199462, 3209670206095684206, 1, 1, 1, 1, 1, 1, 1451, 2831578505853006510, 1796565849054130318, 1787417521762979846, 1451, 3353336373892124678, 1451, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1037
  | decide +kernel

theorem ok_root_3_3_4_b15_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_0.r.l.v).add T3_3.r.r.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_6.l.r T2_0.r.l T3_3.r.r T4_3.r.r T5_4.r.l suffix1037 = some suffix1038 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_0.r.l.v).add T3_3.r.r.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_6.l.r T2_0.r.l T3_3.r.r T4_3.r.r T5_4.r.l ([2436315454009233990] ++ tail) = some tail from by
      intro tail
      rfl) suffix1038
  | decide +kernel

theorem ok_root_3_3_4_b15_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_0.r.l.v).add T3_3.r.r.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_6.l.r T2_0.r.l T3_3.r.r T4_3.r.r T5_4.r.r suffix1038 = some suffix1050 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_0.r.l.v).add T3_3.r.r.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_6.l.r T2_0.r.l T3_3.r.r T4_3.r.r T5_4.r.r ([0, 1, 17, 1238489233603576294, 17, 17, 1, 945579772798341126, 17, 1489661832987123718, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1050
  | decide +kernel

theorem ok_root_3_3_4_b15_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_0.r.r.v).add T3_3.r.l.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_6.l.r T2_0.r.r T3_3.r.l T4_3.r.l T5_4.r.l suffix1050 = some suffix1083 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_0.r.r.v).add T3_3.r.l.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_6.l.r T2_0.r.r T3_3.r.l T4_3.r.l T5_4.r.l ([0, 2129592901604863606, 2084512881917013118, 1193452045841411286, 17, 1447, 1455, 1418632036352597366, 1400617457212238642, 1913472664355598334, 1841520537300414046, 918732279945285182, 936746566568275070, 1447, 1455, 1098876205555433334, 1098876059225623806, 2048088844827724658, 9, 9, 9, 1447, 1447, 1125687851428301186, 1274156740478838634, 1787029393862995270, 1796027745485671250, 747358574759422850, 936351240456653226, 1447, 1447, 567452436689783854, 675538552576321914] ++ tail) = some tail from by
      intro tail
      rfl) suffix1083
  | decide +kernel

theorem ok_root_3_3_4_b15_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_0.r.r.v).add T3_3.r.l.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_6.l.r T2_0.r.r T3_3.r.l T4_3.r.l T5_4.r.r suffix1083 = some suffix1106 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_0.r.r.v).add T3_3.r.l.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_6.l.r T2_0.r.r T3_3.r.l T4_3.r.l T5_4.r.r ([0, 17, 2363964203182009314, 2228970408952035818, 17, 1787468494139911318, 2085039595231317662, 1922997849317927990, 1071854341052148474, 9, 17, 17, 2255315682511263786, 2156350711069914754, 1310150129788016098, 17, 1769023671188462050, 1706043559250507938, 1008355929087891538, 1976250543230827002, 1859271190459947010, 792543941406791522, 783554171129943466] ++ tail) = some tail from by
      intro tail
      rfl) suffix1106
  | decide +kernel

theorem ok_root_3_3_4_b15_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_0.r.r.v).add T3_3.r.l.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_6.l.r T2_0.r.r T3_3.r.l T4_3.r.r T5_4.r.l suffix1106 = some suffix1107 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_0.r.r.v).add T3_3.r.l.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_6.l.r T2_0.r.r T3_3.r.l T4_3.r.r T5_4.r.l ([738589501803158298] ++ tail) = some tail from by
      intro tail
      rfl) suffix1107
  | decide +kernel

theorem ok_root_3_3_4_b15_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_0.r.r.v).add T3_3.r.l.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_6.l.r T2_0.r.r T3_3.r.l T4_3.r.r T5_4.r.r suffix1107 = some suffix1108 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_0.r.r.v).add T3_3.r.l.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_6.l.r T2_0.r.r T3_3.r.l T4_3.r.r T5_4.r.r ([819653595260806954] ++ tail) = some tail from by
      intro tail
      rfl) suffix1108
  | decide +kernel

theorem ok_root_3_3_4_b15_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_0.r.r.v).add T3_3.r.r.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_6.l.r T2_0.r.r T3_3.r.r T4_3.r.l T5_4.r.l suffix1108 = some suffix1141 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_0.r.r.v).add T3_3.r.r.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_6.l.r T2_0.r.r T3_3.r.r T4_3.r.l T5_4.r.l ([0, 1447, 1451, 1459, 1459, 1459, 1451, 1459, 1459, 1447, 1455, 1459, 1455, 1455, 1455, 1459, 1455, 1447, 1447, 1447, 1451, 1447, 1451, 1459, 1451, 1447, 1447, 1447, 1455, 1447, 1451, 1459, 1455] ++ tail) = some tail from by
      intro tail
      rfl) suffix1141
  | decide +kernel

theorem ok_root_3_3_4_b15_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_0.r.r.v).add T3_3.r.r.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_6.l.r T2_0.r.r T3_3.r.r T4_3.r.l T5_4.r.r suffix1141 = some suffix1174 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_0.r.r.v).add T3_3.r.r.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_6.l.r T2_0.r.r T3_3.r.r T4_3.r.l T5_4.r.r ([0, 1451, 2868612647441271226, 1459, 17, 1451, 1463, 1459, 1463, 1455, 1455, 1455, 1184444048960743570, 1455, 1455, 1455, 1463, 1451, 1451, 1451, 1202459726319628406, 1451, 1451, 1451, 1463, 1451, 1455, 1455, 1463, 1451, 1455, 1455, 1463] ++ tail) = some tail from by
      intro tail
      rfl) suffix1174
  | decide +kernel

theorem ok_root_3_3_4_b15_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_0.r.r.v).add T3_3.r.r.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_6.l.r T2_0.r.r T3_3.r.r T4_3.r.r T5_4.r.l suffix1174 = some suffix1207 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_0.r.r.v).add T3_3.r.r.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_6.l.r T2_0.r.r T3_3.r.r T4_3.r.r T5_4.r.l ([0, 999446352133888450, 801639751685486618, 243141360721336322, 17, 5, 1165974045997405930, 5, 297175941065479490, 981106116299594490, 477380385668659722, 332852258523847018, 17, 1552372613051849170, 1152093369095166186, 5, 422845163979675506, 656997777415304570, 459235217461035862, 404717033747506402, 269855335154156406, 1174159669733078042, 989877122444321246, 773537214914909166, 647682715626594926, 80721743534454682, 8910267766646146, 8488193478055514, 8611200956245274, 881399074178209362, 467582711507874750, 404321210701493594, 242437914385880014] ++ tail) = some tail from by
      intro tail
      rfl) suffix1207
  | decide +kernel

theorem ok_root_3_3_4_b15_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_0.r.r.v).add T3_3.r.r.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_6.l.r T2_0.r.r T3_3.r.r T4_3.r.r T5_4.r.r suffix1207 = some suffix1230 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_0.r.r.v).add T3_3.r.r.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_6.l.r T2_0.r.r T3_3.r.r T4_3.r.r T5_4.r.r ([0, 17, 891711830878852250, 17, 17, 504401785571698754, 513409243639142162, 504401786385401130, 8971523746887114, 450359710196572590, 17, 17, 891052836591337478, 1062074766257192966, 494806618624393430, 17, 45035563767800774, 126100082023883366, 17, 170776144266199310, 323889279910977542, 71556214950478382, 8646428572360934] ++ tail) = some tail from by
      intro tail
      rfl) suffix1230
  | decide +kernel

theorem ok_root_3_3_4_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_3.r.v).add T4_3.r.v).add T5_4.r.v) T1_6.l T2_0.r T3_3.r T4_3.r T5_4.r suffix788 = some suffix1230 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_6.l T2_0.r T3_3.r T4_3.r T5_4.r suffix789 = some suffix1230
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix926)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix863)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix810)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix809)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix808)
            · exact ok_root_3_3_4_b15_b0
            · exact ok_root_3_3_4_b15_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix810)
            · exact ok_root_3_3_4_b15_b2
            · exact ok_root_3_3_4_b15_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix861)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix842)
            · exact ok_root_3_3_4_b15_b4
            · exact ok_root_3_3_4_b15_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix862)
            · exact ok_root_3_3_4_b15_b6
            · exact ok_root_3_3_4_b15_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix866)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix865)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix864)
            · exact ok_root_3_3_4_b15_b8
            · exact ok_root_3_3_4_b15_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix866)
            · exact ok_root_3_3_4_b15_b10
            · exact ok_root_3_3_4_b15_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix924)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix898)
            · exact ok_root_3_3_4_b15_b12
            · exact ok_root_3_3_4_b15_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix925)
            · exact ok_root_3_3_4_b15_b14
            · exact ok_root_3_3_4_b15_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1050)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix972)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix970)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix957)
            · exact ok_root_3_3_4_b15_b16
            · exact ok_root_3_3_4_b15_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix971)
            · exact ok_root_3_3_4_b15_b18
            · exact ok_root_3_3_4_b15_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1037)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1005)
            · exact ok_root_3_3_4_b15_b20
            · exact ok_root_3_3_4_b15_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1038)
            · exact ok_root_3_3_4_b15_b22
            · exact ok_root_3_3_4_b15_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1108)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1106)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1083)
            · exact ok_root_3_3_4_b15_b24
            · exact ok_root_3_3_4_b15_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1107)
            · exact ok_root_3_3_4_b15_b26
            · exact ok_root_3_3_4_b15_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1174)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1141)
            · exact ok_root_3_3_4_b15_b28
            · exact ok_root_3_3_4_b15_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1207)
            · exact ok_root_3_3_4_b15_b30
            · exact ok_root_3_3_4_b15_b31

theorem ok_root_3_3_4_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_3.l.v).add T4_3.l.v).add T5_4.l.v) T1_6.r T2_0.l T3_3.l T4_3.l T5_4.l suffix1230 = some suffix1231 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_3.l.v).add T4_3.l.v).add T5_4.l.v) T1_6.r T2_0.l T3_3.l T4_3.l T5_4.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1231
  | decide +kernel

theorem ok_root_3_3_4_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_3.l.v).add T4_3.l.v).add T5_4.r.v) T1_6.r T2_0.l T3_3.l T4_3.l T5_4.r suffix1231 = some suffix1232 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_3.l.v).add T4_3.l.v).add T5_4.r.v) T1_6.r T2_0.l T3_3.l T4_3.l T5_4.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1232
  | decide +kernel

theorem ok_root_3_3_4_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_3.l.v).add T4_3.r.v).add T5_4.l.v) T1_6.r T2_0.l T3_3.l T4_3.r T5_4.l suffix1232 = some suffix1233 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_3.l.v).add T4_3.r.v).add T5_4.l.v) T1_6.r T2_0.l T3_3.l T4_3.r T5_4.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1233
  | decide +kernel

theorem ok_root_3_3_4_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_3.l.v).add T4_3.r.v).add T5_4.r.v) T1_6.r T2_0.l T3_3.l T4_3.r T5_4.r suffix1233 = some suffix1234 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_3.l.v).add T4_3.r.v).add T5_4.r.v) T1_6.r T2_0.l T3_3.l T4_3.r T5_4.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1234
  | decide +kernel

theorem ok_root_3_3_4_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_3.r.v).add T4_3.l.v).add T5_4.l.v) T1_6.r T2_0.l T3_3.r T4_3.l T5_4.l suffix1234 = some suffix1239 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_3.r.v).add T4_3.l.v).add T5_4.l.v) T1_6.r T2_0.l T3_3.r T4_3.l T5_4.l ([0, 21, 3645103817446952134, 9, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1239
  | decide +kernel

theorem ok_root_3_3_4_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_3.r.v).add T4_3.l.v).add T5_4.r.v) T1_6.r T2_0.l T3_3.r T4_3.l T5_4.r suffix1239 = some suffix1244 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_3.r.v).add T4_3.l.v).add T5_4.r.v) T1_6.r T2_0.l T3_3.r T4_3.l T5_4.r ([0, 9, 9, 21, 4609427209394786598] ++ tail) = some tail from by
      intro tail
      rfl) suffix1244
  | decide +kernel


end MUB6Joint.Seed0Native.Slab06_00
