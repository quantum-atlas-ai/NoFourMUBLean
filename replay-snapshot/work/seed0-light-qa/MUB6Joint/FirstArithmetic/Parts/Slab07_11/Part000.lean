import MUB6Joint.FirstArithmetic.Parts.Slab07_11.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab07_11
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_7.v).add T2_11.v).add v.v) T1_7 T2_11 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix10 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([630501225256856982, 468371974064688150, 1967983512867151310, 2174506757598072086, 332550218281357310, 8502653954961022, 8274925515271814, 0, 7399028940163890, 2832013922104515854] ++ tail) = some tail from by
      intro tail
      rfl) suffix10
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix10 = some suffix17 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([8247807952276354, 21, 2236902178459323162, 7830251583761386, 3056486127683771394, 3701102684078612086, 4268200020483809278] ++ tail) = some tail from by
      intro tail
      rfl) suffix17
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix17 = some suffix25 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([6985733146225162, 21, 9, 764635566307624586, 0, 0, 0, 3372062550189369450] ++ tail) = some tail from by
      intro tail
      rfl) suffix25
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix25 = some suffix39 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([1774423295155269278, 2594079143916514470, 3501481919249680882, 3442121154779333810, 13, 1669823701508218886, 2398056847162918538, 0, 0, 0, 4170330391176381182, 0, 0, 3548119630087128770] ++ tail) = some tail from by
      intro tail
      rfl) suffix39
  | decide +kernel

noncomputable def run_root_4 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_7.v).add T2_11.v).add T3_4.v).add v.v) T1_7 T2_11 T3_4 v L5

theorem ok_root_4_0 : run_root_4 T4_0 suffix39 = some suffix39 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix39
  | decide +kernel

theorem ok_root_4_1 : run_root_4 T4_1 suffix39 = some suffix39 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix39
  | decide +kernel

theorem ok_root_4_2 : run_root_4 T4_2 suffix39 = some suffix39 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix39
  | decide +kernel

theorem ok_root_4_3 : run_root_4 T4_3 suffix39 = some suffix40 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_3 ([3778528786218010186] ++ tail) = some tail from by
      intro tail
      rfl) suffix40
  | decide +kernel

theorem ok_root_4_4 : run_root_4 T4_4 suffix40 = some suffix40 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix40
  | decide +kernel

theorem ok_root_4_5 : run_root_4 T4_5 suffix40 = some suffix40 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix40
  | decide +kernel

theorem ok_root_4_6 : run_root_4 T4_6 suffix40 = some suffix41 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_6 ([338913462476300594] ++ tail) = some tail from by
      intro tail
      rfl) suffix41
  | decide +kernel

theorem ok_root_4_7 : run_root_4 T4_7 suffix41 = some suffix78 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_7 ([0, 0, 2957626158696362358, 2084222749684789438, 0, 2876290155481919494, 3182833961939710206, 3092577560676356422, 2911966619695026182, 0, 5, 3253870514065633862, 2885437061098107270, 3164361789081120814, 5, 2768105710452470270, 3028945619747074246, 2857615757552906742, 3236076687887978502, 2732610622648954886, 2777519328985108486, 0, 2507394237666947134, 2750180226313588742, 2417062477331165422, 2686892045330313222, 1, 2362545409047392334, 1723298342952890374, 0, 1, 2893627135119249414, 1, 13, 13, 1016740379636002846, 2254504342209351686] ++ tail) = some tail from by
      intro tail
      rfl) suffix78
  | decide +kernel

theorem ok_root_4_8 : run_root_4 T4_8 suffix78 = some suffix334 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_8 ([0, 3663849816609685566, 0, 0, 3147238497140602002, 9, 2228899937842623546, 2445239098205690306, 0, 9, 0, 9, 9, 2957450081940272046, 3299319720242573958, 9, 9, 9, 9, 0, 3753577185101738294, 9, 9, 9, 2993968573303309166, 3029839478734250838, 3174138414100612874, 0, 2759912080365580814, 3210026645431636014, 9, 9, 2597443561351803526, 3029464460126318702, 2877110300341957818, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 2732801615927964654, 3736643443439432078, 3174487985953371786, 3835572972642383562, 9, 9, 9, 9, 9, 2570575529614767458, 3326411815247213770, 9, 9, 2588653292254072838, 3093751083179909742, 2066401504553595126, 0, 1, 17, 1, 1, 1, 1958288472351436910, 1, 17, 1, 1, 1733275946917556590, 2282061029350772742, 1, 1, 1706016751872897430, 2173772088030605318, 1134376362295824390, 1, 2292301918824821518, 0, 17, 3165350808840810502, 3818592252501402826, 2228846973174149598, 2894800348268417030, 2589442247740880018, 4044105862635344366, 17, 17, 1, 2769710852170252334, 17, 2949134612291711470, 17, 9, 1958569697389572966, 2768858368477884422, 2346371149941585498, 3264069274023233162, 17, 17, 17, 1832171426374713350, 17, 2373394719819743942, 9, 2165089612928644130, 2632981176431669854, 9, 9, 1823314965503127774, 2300440773585782410, 1264831646096421630, 1705798686757228550, 1382601856089224770, 0, 9, 9, 17, 9, 1652184532733916458, 2336042822655431614, 9, 9, 1107884843115446502, 17, 720563950520890086, 1053322167891341318, 17, 1751802072101348930, 9, 9, 9, 9, 8364977458688678, 9, 9, 0, 3511183769412603910, 9, 3353091190839316486, 3645139840345825286, 3835160990789354310, 2939411473164173318, 3674083520866247158, 2839927279359713286, 1, 0, 4024321869751476230, 4609833551835194770, 3600745555617513478, 1, 4609595903116264382, 4554445439785096562, 1, 1, 3907659374948651014, 3816303702709629926, 3807806674951815894, 9, 3789502005792522374, 3608636741861663834, 4122838162266761010, 4040938325015246834, 2830982954138001718, 3520121657161381418, 2659634796256018438, 1, 3443331765576946738, 3433339404356580986, 3861682745848726006, 9, 3145609759558365550, 9, 13, 9, 2389427656462462982, 13, 0, 9, 9, 3181234580927726810, 13, 9, 9, 13, 9, 2308028835714261806, 13, 2875491184062330786, 3135987479447443514, 13, 13, 9, 9, 13, 9, 13, 3064299320826463778, 0, 3120603162880759922, 3444142392157595714, 17, 0, 17, 4043560496276728034, 17, 2733531046580714034, 9, 17, 9, 3084963030661966226, 17, 3728976905287310702, 9, 9, 1868990164629433050, 0, 9, 9, 9, 9, 17, 2543775298245422086, 9, 17, 9, 9, 2777900416590982718, 0, 9, 4403560643526022970, 3888853396064573394, 3628487637897059274, 9, 3038244527867321010, 3379692031776602802, 9, 9, 9, 9, 0, 9, 332012881933382646, 1345172319616289082, 0, 13, 1983884001489725690, 13, 0, 9, 0, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix334
  | decide +kernel

theorem ok_root_4_9 : run_root_4 T4_9 suffix334 = some suffix341 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_9 ([0, 0, 0, 0, 0, 3485509958077820262, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix341
  | decide +kernel

theorem ok_root_4_10 : run_root_4 T4_10 suffix341 = some suffix345 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_10 ([0, 0, 4566531743054834146, 2318095973305568034] ++ tail) = some tail from by
      intro tail
      rfl) suffix345
  | decide +kernel

theorem ok_root_4_11 : run_root_4 T4_11 suffix345 = some suffix347 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_11 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix347
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix39 = some suffix347 := by
  have h12 : allH [] run_root_4 suffix347 = some suffix347 := rfl
  have h11 := prepend (f := run_root_4) ok_root_4_11 h12
  have h10 := prepend (f := run_root_4) ok_root_4_10 h11
  have h9 := prepend (f := run_root_4) ok_root_4_9 h10
  have h8 := prepend (f := run_root_4) ok_root_4_8 h9
  have h7 := prepend (f := run_root_4) ok_root_4_7 h8
  have h6 := prepend (f := run_root_4) ok_root_4_6 h7
  have h5 := prepend (f := run_root_4) ok_root_4_5 h6
  have h4 := prepend (f := run_root_4) ok_root_4_4 h5
  have h3 := prepend (f := run_root_4) ok_root_4_3 h4
  have h2 := prepend (f := run_root_4) ok_root_4_2 h3
  have h1 := prepend (f := run_root_4) ok_root_4_1 h2
  have h0 := prepend (f := run_root_4) ok_root_4_0 h1
  exact h0

noncomputable def run_root_5 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_7.v).add T2_11.v).add T3_5.v).add v.v) T1_7 T2_11 T3_5 v L5

theorem ok_root_5_0 : run_root_5 T4_0 suffix347 = some suffix347 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix347
  | decide +kernel

theorem ok_root_5_1 : run_root_5 T4_1 suffix347 = some suffix347 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix347
  | decide +kernel

theorem ok_root_5_2 : run_root_5 T4_2 suffix347 = some suffix347 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix347
  | decide +kernel

theorem ok_root_5_3 : run_root_5 T4_3 suffix347 = some suffix347 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix347
  | decide +kernel

theorem ok_root_5_4 : run_root_5 T4_4 suffix347 = some suffix347 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix347
  | decide +kernel

theorem ok_root_5_5 : run_root_5 T4_5 suffix347 = some suffix347 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix347
  | decide +kernel

theorem ok_root_5_6 : run_root_5 T4_6 suffix347 = some suffix348 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_6 ([2634602758932763358] ++ tail) = some tail from by
      intro tail
      rfl) suffix348
  | decide +kernel

theorem ok_root_5_7 : run_root_5 T4_7 suffix348 = some suffix388 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_7 ([0, 1309586896365825142, 8028549359693150, 7921988008488062, 0, 2470814478657123346, 1426348998985249826, 0, 0, 5, 2893529527542084038, 5, 5, 5, 3207867274794889622, 2667398959055500570, 0, 2290732749121647094, 2596564700074340438, 5, 2443125438923403718, 1831620777259036902, 2200468015982235654, 2011079079658254422, 5, 2236083662313484646, 5, 1551888620875329542, 0, 2857263897855586310, 2793720758923161686, 1, 2406815949039177734, 2658710308247220230, 2505002775000117630, 2109711031935078406, 334231571156432546, 2567428141094007454, 6697406170912258, 1631279428644106838] ++ tail) = some tail from by
      intro tail
      rfl) suffix388
  | decide +kernel

noncomputable def run_root_5_8 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_7.v).add T2_11.v).add T3_5.v).add T4_8.v).add v.v) T1_7 T2_11 T3_5 T4_8 v

theorem ok_root_5_8_0 : run_root_5_8 T5_0 suffix388 = some suffix396 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_8 T5_0 ([0, 3607391932179006326, 3378235730517040026, 17, 2864296951133445058, 2522103749441169850, 2558334856371666782, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix396
  | decide +kernel

theorem ok_root_5_8_1 : run_root_5_8 T5_1 suffix396 = some suffix396 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_8 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix396
  | decide +kernel

theorem ok_root_5_8_2 : run_root_5_8 T5_2 suffix396 = some suffix396 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_8 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix396
  | decide +kernel

theorem ok_root_5_8_3 : run_root_5_8 T5_3 suffix396 = some suffix396 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_8 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix396
  | decide +kernel

theorem ok_root_5_8_4 : run_root_5_8 T5_4 suffix396 = some suffix396 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_8 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix396
  | decide +kernel

theorem ok_root_5_8_5 : run_root_5_8 T5_5 suffix396 = some suffix396 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_8 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix396
  | decide +kernel

theorem ok_root_5_8_6 : run_root_5_8 T5_6 suffix396 = some suffix396 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_8 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix396
  | decide +kernel

theorem ok_root_5_8_7 : run_root_5_8 T5_7 suffix396 = some suffix397 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_8 T5_7 ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix397
  | decide +kernel

theorem ok_root_5_8_8 : run_root_5_8 T5_8 suffix397 = some suffix398 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_8 T5_8 ([1080395458491920230] ++ tail) = some tail from by
      intro tail
      rfl) suffix398
  | decide +kernel

theorem ok_root_5_8_9 : run_root_5_8 T5_9 suffix398 = some suffix399 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_8 T5_9 ([8405042787176126] ++ tail) = some tail from by
      intro tail
      rfl) suffix399
  | decide +kernel

theorem ok_root_5_8_10 : run_root_5_8 T5_10 suffix399 = some suffix413 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_8 T5_10 ([0, 2570280019477657226, 2561444283789031874, 2209508204855605250, 1061780793504995930, 1489798679429543746, 1291354423329401658, 1822985886916078258, 1246107320899401986, 1237385994658736898, 1606483251875965602, 7847431050894478, 323560379033227262, 89170399550361374] ++ tail) = some tail from by
      intro tail
      rfl) suffix413
  | decide +kernel

theorem ok_root_5_8_11_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_11.l.v).add T3_5.l.v).add T4_8.l.v).add T5_11.l.v) T1_7.l T2_11.l T3_5.l T4_8.l T5_11.l suffix414 = some suffix431 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_11.l.v).add T3_5.l.v).add T4_8.l.v).add T5_11.l.v) T1_7.l T2_11.l T3_5.l T4_8.l T5_11.l ([0, 2786057982218073170, 3118806033523274574, 3002494139834037826, 3483790721494807954, 5, 2938292398196782178, 2804054075576940274, 3253640720581391994, 5, 2956404248612435162, 9, 9, 5, 5, 2569717670169540810, 3109095077343918306] ++ tail) = some tail from by
      intro tail
      rfl) suffix431
  | decide +kernel

theorem ok_root_5_8_11_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_11.l.v).add T3_5.l.v).add T4_8.l.v).add T5_11.r.v) T1_7.l T2_11.l T3_5.l T4_8.l T5_11.r suffix431 = some suffix440 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_11.l.v).add T3_5.l.v).add T4_8.l.v).add T5_11.r.v) T1_7.l T2_11.l T3_5.l T4_8.l T5_11.r ([0, 3518879513993802302, 3933245725864564042, 3333699542846534558, 3914364663613093410, 3441839576908297242, 9, 17, 3652637714072385866] ++ tail) = some tail from by
      intro tail
      rfl) suffix440
  | decide +kernel

theorem ok_root_5_8_11_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_11.l.v).add T3_5.l.v).add T4_8.r.v).add T5_11.l.v) T1_7.l T2_11.l T3_5.l T4_8.r T5_11.l suffix440 = some suffix441 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_11.l.v).add T3_5.l.v).add T4_8.r.v).add T5_11.l.v) T1_7.l T2_11.l T3_5.l T4_8.r T5_11.l ([4360997796798091162] ++ tail) = some tail from by
      intro tail
      rfl) suffix441
  | decide +kernel

theorem ok_root_5_8_11_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_11.l.v).add T3_5.l.v).add T4_8.r.v).add T5_11.r.v) T1_7.l T2_11.l T3_5.l T4_8.r T5_11.r suffix441 = some suffix442 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_11.l.v).add T3_5.l.v).add T4_8.r.v).add T5_11.r.v) T1_7.l T2_11.l T3_5.l T4_8.r T5_11.r ([3599900205780798106] ++ tail) = some tail from by
      intro tail
      rfl) suffix442
  | decide +kernel

theorem ok_root_5_8_11_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_11.l.v).add T3_5.r.v).add T4_8.l.v).add T5_11.l.v) T1_7.l T2_11.l T3_5.r T4_8.l T5_11.l suffix442 = some suffix446 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_11.l.v).add T3_5.r.v).add T4_8.l.v).add T5_11.l.v) T1_7.l T2_11.l T3_5.r T4_8.l T5_11.l ([0, 5, 5, 3046008747747964818] ++ tail) = some tail from by
      intro tail
      rfl) suffix446
  | decide +kernel

theorem ok_root_5_8_11_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_11.l.v).add T3_5.r.v).add T4_8.l.v).add T5_11.r.v) T1_7.l T2_11.l T3_5.r T4_8.l T5_11.r suffix446 = some suffix447 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_11.l.v).add T3_5.r.v).add T4_8.l.v).add T5_11.r.v) T1_7.l T2_11.l T3_5.r T4_8.l T5_11.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix447
  | decide +kernel

theorem ok_root_5_8_11_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_11.l.v).add T3_5.r.v).add T4_8.r.v).add T5_11.l.v) T1_7.l T2_11.l T3_5.r T4_8.r T5_11.l suffix447 = some suffix448 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_11.l.v).add T3_5.r.v).add T4_8.r.v).add T5_11.l.v) T1_7.l T2_11.l T3_5.r T4_8.r T5_11.l ([3100262156096797442] ++ tail) = some tail from by
      intro tail
      rfl) suffix448
  | decide +kernel

theorem ok_root_5_8_11_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_11.l.v).add T3_5.r.v).add T4_8.r.v).add T5_11.r.v) T1_7.l T2_11.l T3_5.r T4_8.r T5_11.r suffix448 = some suffix448 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_11.l.v).add T3_5.r.v).add T4_8.r.v).add T5_11.r.v) T1_7.l T2_11.l T3_5.r T4_8.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix448
  | decide +kernel

theorem ok_root_5_8_11_b8_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_5.l.l.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_7.l.l T2_11.r.l T3_5.l.l T4_8.l.l T5_11.l.l suffix449 = some suffix450 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_5.l.l.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_7.l.l T2_11.r.l T3_5.l.l T4_8.l.l T5_11.l.l ([2426033860828459870] ++ tail) = some tail from by
      intro tail
      rfl) suffix450
  | decide +kernel

theorem ok_root_5_8_11_b8_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_5.l.l.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_7.l.l T2_11.r.l T3_5.l.l T4_8.l.l T5_11.l.r suffix450 = some suffix483 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_5.l.l.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_7.l.l T2_11.r.l T3_5.l.l T4_8.l.l T5_11.l.r ([0, 2434812658168361606, 2821603917983379686, 2678085931889587174, 3217920478450545270, 5, 2704413424795775366, 2578901101264761914, 3046660401551897342, 2101801355663372622, 2425559864546471942, 2318088198888092294, 2803976332852064326, 2047661308706288094, 2344424530820182022, 2236900174536372990, 2650695461446349070, 5, 2731338694605664718, 2578901388578780378, 3163648919116706742, 5, 5, 5, 2992380011853378578, 1930585585232114198, 2281321797246767110, 2155870844427957110, 2650643191140708734, 5, 2191126487766134958, 2074682802946700246, 2506369484705493534] ++ tail) = some tail from by
      intro tail
      rfl) suffix483
  | decide +kernel

theorem ok_root_5_8_11_b8_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_5.l.l.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_7.l.l T2_11.r.l T3_5.l.l T4_8.l.r T5_11.l.l suffix483 = some suffix484 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_5.l.l.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_7.l.l T2_11.r.l T3_5.l.l T4_8.l.r T5_11.l.l ([2633546253266318682] ++ tail) = some tail from by
      intro tail
      rfl) suffix484
  | decide +kernel

theorem ok_root_5_8_11_b8_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_5.l.l.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_7.l.l T2_11.r.l T3_5.l.l T4_8.l.r T5_11.l.r suffix484 = some suffix517 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_5.l.l.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_7.l.l T2_11.r.l T3_5.l.l T4_8.l.r T5_11.l.r ([0, 2984453481970005426, 3816925289863181506, 3398977619880835098, 9, 2849213474720970210, 3537534841639662866, 3200634484374370322, 3906838561826617434, 2588484075085886482, 3371561448571400726, 2958042525442471514, 3952622148697773554, 2471236493243315306, 1747, 2777669842289776250, 1747, 9, 9, 9, 9, 2768016954479343354, 3537244939433801394, 3137434813296769410, 3582360031790840274, 2435269551793894738, 3263211620821627886, 2831862802447071234, 3474845446909818970, 2327015949359641986, 1939, 2660501673738237938, 1939] ++ tail) = some tail from by
      intro tail
      rfl) suffix517
  | decide +kernel

theorem ok_root_5_8_11_b8_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_5.l.r.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_7.l.l T2_11.r.l T3_5.l.r T4_8.l.l T5_11.l.l suffix517 = some suffix518 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_5.l.r.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_7.l.l T2_11.r.l T3_5.l.r T4_8.l.l T5_11.l.l ([2245643362117874810] ++ tail) = some tail from by
      intro tail
      rfl) suffix518
  | decide +kernel

theorem ok_root_5_8_11_b8_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_5.l.r.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_7.l.l T2_11.r.l T3_5.l.r T4_8.l.l T5_11.l.r suffix518 = some suffix550 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_5.l.r.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_7.l.l T2_11.r.l T3_5.l.r T4_8.l.l T5_11.l.r ([0, 5, 5, 5, 2911429130199233446, 5, 5, 5, 5, 5, 2263245250963173590, 2164736933001950094, 2524453797112050158, 5, 5, 5, 2416235335928246998, 5, 5, 5, 2848123931926197410, 5, 5, 5, 5, 5, 2002510761057842250, 2389126206411764446, 5, 5, 5, 2271882928067703734] ++ tail) = some tail from by
      intro tail
      rfl) suffix550
  | decide +kernel

theorem ok_root_5_8_11_b8_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_5.l.r.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_7.l.l T2_11.r.l T3_5.l.r T4_8.l.r T5_11.l.l suffix550 = some suffix551 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_5.l.r.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_7.l.l T2_11.r.l T3_5.l.r T4_8.l.r T5_11.l.l ([2399055384569443922] ++ tail) = some tail from by
      intro tail
      rfl) suffix551
  | decide +kernel

theorem ok_root_5_8_11_b8_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_5.l.r.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_7.l.l T2_11.r.l T3_5.l.r T4_8.l.r T5_11.l.r suffix551 = some suffix584 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_5.l.r.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_7.l.l T2_11.r.l T3_5.l.r T4_8.l.r T5_11.l.r ([0, 2732005458104546874, 3334723187723203994, 3038355304380102714, 3987691836570335402, 2623804623508469418, 3163436743995160130, 2894108123620948098, 3717291021134985506, 2372016486811170026, 1747, 2633365538478151378, 1747, 2281830059289343354, 1943, 2498090424099272522, 1747, 2650800116046231362, 3325399672297617170, 2984162781059611026, 3636165457930091074, 5, 3145088407135319978, 2839897973796633042, 3680884455552949010, 2227795934387893738, 1939, 2507185703977220130, 1939, 2128593494380377706, 1939, 2380917702999931010, 1939] ++ tail) = some tail from by
      intro tail
      rfl) suffix584
  | decide +kernel

theorem ok_root_5_8_11_b8_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.r.v).add T3_5.l.l.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_7.l.l T2_11.r.r T3_5.l.l T4_8.l.l T5_11.l.l suffix584 = some suffix585 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.r.v).add T3_5.l.l.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_7.l.l T2_11.r.r T3_5.l.l T4_8.l.l T5_11.l.l ([1912953400190825006] ++ tail) = some tail from by
      intro tail
      rfl) suffix585
  | decide +kernel

theorem ok_root_5_8_11_b8_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.r.v).add T3_5.l.l.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_7.l.l T2_11.r.r T3_5.l.l T4_8.l.l T5_11.l.r suffix585 = some suffix616 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.r.v).add T3_5.l.l.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_7.l.l T2_11.r.r T3_5.l.l T4_8.l.l T5_11.l.r ([0, 1, 1, 1913067689547395326, 2299793206440144902, 1714632456948150454, 1, 1858883679313457566, 2191618682797150214, 1, 1, 1, 1, 1, 1417830017856958478, 1, 1507519925374152902, 1, 1669811938705535470, 2065544753595535366, 1489391074660053334, 1777076866247290886, 1633637903215096430, 1939320629949820934, 1, 1107222677250109478, 1606353651548557318, 1043794265458601990, 1, 1107046652394336470, 1507186335750213638] ++ tail) = some tail from by
      intro tail
      rfl) suffix616
  | decide +kernel

theorem ok_root_5_8_11_b8_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.r.v).add T3_5.l.l.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_7.l.l T2_11.r.r T3_5.l.l T4_8.l.r T5_11.l.l suffix616 = some suffix617 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.r.v).add T3_5.l.l.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_7.l.l T2_11.r.r T3_5.l.l T4_8.l.r T5_11.l.l ([2039589917863965730] ++ tail) = some tail from by
      intro tail
      rfl) suffix617
  | decide +kernel

theorem ok_root_5_8_11_b8_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.r.v).add T3_5.l.l.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_7.l.l T2_11.r.r T3_5.l.l T4_8.l.r T5_11.l.r suffix617 = some suffix650 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.r.v).add T3_5.l.l.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_7.l.l T2_11.r.r T3_5.l.l T4_8.l.r T5_11.l.r ([0, 2129503881661510214, 1751, 2436011997519484042, 1751, 2039229527602754262, 1747, 2300648922269185242, 1747, 1562516487887908886, 1751, 1841967890437927574, 1751, 1526223773810815214, 1751, 1751623184823333638, 1747, 1886248160775369614, 1751, 2192940813959296514, 1751, 1813988179531789294, 1751, 1751, 1751, 1184187988381266270, 1751, 1481680177610765362, 1751, 1174916837775766022, 1751, 1751, 1751] ++ tail) = some tail from by
      intro tail
      rfl) suffix650
  | decide +kernel

theorem ok_root_5_8_11_b8_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.r.v).add T3_5.l.r.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_7.l.l T2_11.r.r T3_5.l.r T4_8.l.l T5_11.l.l suffix650 = some suffix651 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.r.v).add T3_5.l.r.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_7.l.l T2_11.r.r T3_5.l.r T4_8.l.l T5_11.l.l ([1714535274446320542] ++ tail) = some tail from by
      intro tail
      rfl) suffix651
  | decide +kernel

theorem ok_root_5_8_11_b8_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.r.v).add T3_5.l.r.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_7.l.l T2_11.r.r T3_5.l.r T4_8.l.l T5_11.l.r suffix651 = some suffix683 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.r.v).add T3_5.l.r.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_7.l.l T2_11.r.r T3_5.l.r T4_8.l.l T5_11.l.r ([0, 1678506808441827694, 1921226852282478598, 1804721642107040334, 2083452912280776710, 5, 1813061124665372750, 1741556812265550606, 1984224040935485718, 1, 1, 1390667596721811686, 1714342684555505670, 1291329134999367966, 1525033213582077958, 1345508352083358150, 1561167314651205638, 5, 1659895160504266758, 1579471472290689798, 1840074132151070926, 5, 5, 1516306616712950710, 1740827651490181598, 21, 1353861621284950022, 1088882621577949598, 1353984620533256198, 1182663116890877958, 1043723368374727278, 1142227271151407110] ++ tail) = some tail from by
      intro tail
      rfl) suffix683
  | decide +kernel

theorem ok_root_5_8_11_b8_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.r.v).add T3_5.l.r.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_7.l.l T2_11.r.r T3_5.l.r T4_8.l.r T5_11.l.l suffix683 = some suffix684 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.r.v).add T3_5.l.r.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_7.l.l T2_11.r.r T3_5.l.r T4_8.l.r T5_11.l.l ([1768977876012463514] ++ tail) = some tail from by
      intro tail
      rfl) suffix684
  | decide +kernel

theorem ok_root_5_8_11_b8_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.r.v).add T3_5.l.r.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_7.l.l T2_11.r.r T3_5.l.r T4_8.l.r T5_11.l.r suffix684 = some suffix717 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.r.v).add T3_5.l.r.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_7.l.l T2_11.r.r T3_5.l.r T4_8.l.r T5_11.l.r ([0, 1958006336033649534, 1747, 2183326633723508066, 1747, 1885821121429763114, 1747, 2093061127272175114, 1747, 1471978208072036814, 1747, 1679301708103799750, 1747, 1417776605601723062, 1747, 1616022614977500322, 1747, 1732760572786635890, 1939, 1939, 1747, 1651546151557526810, 1767, 1767, 1747, 1143180448369734334, 1751, 1265111279714841786, 1747, 1088970024086926230, 1755, 1219785012513944978, 1747] ++ tail) = some tail from by
      intro tail
      rfl) suffix717
  | decide +kernel

theorem ok_root_5_8_11_b8_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.l.v).add T3_5.l.l.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_7.l.r T2_11.r.l T3_5.l.l T4_8.l.l T5_11.l.l suffix717 = some suffix718 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.l.v).add T3_5.l.l.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_7.l.r T2_11.r.l T3_5.l.l T4_8.l.l T5_11.l.l ([1984637455906632930] ++ tail) = some tail from by
      intro tail
      rfl) suffix718
  | decide +kernel

theorem ok_root_5_8_11_b8_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.l.v).add T3_5.l.l.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_7.l.r T2_11.r.l T3_5.l.l T4_8.l.l T5_11.l.r suffix718 = some suffix741 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.l.v).add T3_5.l.l.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_7.l.r T2_11.r.l T3_5.l.l T4_8.l.l T5_11.l.r ([0, 5, 5, 9, 9, 5, 5, 2893019714089383274, 5, 2073945434329444646, 1957589564377789586, 2452230124184007438, 5, 5, 1894415904276477138, 2325961994475139958, 9, 5, 5, 1750265935047947738, 2217744314073609426, 5, 2100483375100851458] ++ tail) = some tail from by
      intro tail
      rfl) suffix741
  | decide +kernel

theorem ok_root_5_8_11_b8_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.l.v).add T3_5.l.l.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_7.l.r T2_11.r.l T3_5.l.l T4_8.l.r T5_11.l.l suffix741 = some suffix742 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.l.v).add T3_5.l.l.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_7.l.r T2_11.r.l T3_5.l.l T4_8.l.r T5_11.l.l ([2174161893713770370] ++ tail) = some tail from by
      intro tail
      rfl) suffix742
  | decide +kernel

theorem ok_root_5_8_11_b8_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.l.v).add T3_5.l.l.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_7.l.r T2_11.r.l T3_5.l.l T4_8.l.r T5_11.l.r suffix742 = some suffix768 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.l.v).add T3_5.l.l.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_7.l.r T2_11.r.l T3_5.l.l T4_8.l.r T5_11.l.r ([0, 9, 9, 9, 9, 9, 9, 2245977917366466242, 2947625901950162554, 9, 9, 2146731492766643914, 2830303398715192898, 2480190880267368858, 3136600760711789074, 5, 9, 9, 9, 9, 9, 9, 1939381513757915186, 2559780047199926378, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix768
  | decide +kernel

theorem ok_root_5_8_11_b8_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.l.v).add T3_5.l.r.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_7.l.r T2_11.r.l T3_5.l.r T4_8.l.l T5_11.l.l suffix768 = some suffix769 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.l.v).add T3_5.l.r.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_7.l.r T2_11.r.l T3_5.l.r T4_8.l.l T5_11.l.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix769
  | decide +kernel

theorem ok_root_5_8_11_b8_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.l.v).add T3_5.l.r.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_7.l.r T2_11.r.l T3_5.l.r T4_8.l.l T5_11.l.r suffix769 = some suffix784 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.l.v).add T3_5.l.r.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_7.l.r T2_11.r.l T3_5.l.r T4_8.l.l T5_11.l.r ([0, 5, 5, 5, 5, 5, 5, 5, 2208709894377305098, 5, 5, 5, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix784
  | decide +kernel

theorem ok_root_5_8_11_b8_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.l.v).add T3_5.l.r.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_7.l.r T2_11.r.l T3_5.l.r T4_8.l.r T5_11.l.l suffix784 = some suffix785 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.l.v).add T3_5.l.r.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_7.l.r T2_11.r.l T3_5.l.r T4_8.l.r T5_11.l.l ([1903580578196748402] ++ tail) = some tail from by
      intro tail
      rfl) suffix785
  | decide +kernel

theorem ok_root_5_8_11_b8_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.l.v).add T3_5.l.r.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_7.l.r T2_11.r.l T3_5.l.r T4_8.l.r T5_11.l.r suffix785 = some suffix814 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.l.v).add T3_5.l.r.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_7.l.r T2_11.r.l T3_5.l.r T4_8.l.r T5_11.l.r ([0, 5, 3261989066744248530, 2875865627023571714, 3361261669512829778, 5, 5, 2749615132354018114, 3387948800994106414, 2047502655978206994, 1939, 2344880478630181290, 3127294236596624042, 5, 2469575229559535474, 2209596456589851130, 3090834070242769898, 5, 5, 9, 9, 5, 2415348028220111042, 2137495362410117970, 2811814114017582058, 5, 5, 2011200930317335442, 2739320941576666406] ++ tail) = some tail from by
      intro tail
      rfl) suffix814
  | decide +kernel

theorem ok_root_5_8_11_b8_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.r.v).add T3_5.l.l.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_7.l.r T2_11.r.r T3_5.l.l T4_8.l.l T5_11.l.l suffix814 = some suffix815 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.r.v).add T3_5.l.l.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_7.l.r T2_11.r.r T3_5.l.l T4_8.l.l T5_11.l.l ([1142864651436946430] ++ tail) = some tail from by
      intro tail
      rfl) suffix815
  | decide +kernel

theorem ok_root_5_8_11_b8_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.r.v).add T3_5.l.l.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_7.l.r T2_11.r.r T3_5.l.l T4_8.l.l T5_11.l.r suffix815 = some suffix836 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.r.v).add T3_5.l.l.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_7.l.r T2_11.r.r T3_5.l.l T4_8.l.l T5_11.l.r ([0, 1246214613167501742, 1542854982028267526, 1399495054891938582, 1705107704730611830, 1228094541400109606, 1443670082658971654, 1372323812070126446, 1623840361090642214, 1, 728841409833988446, 1124433710649126918, 1088132063308591110, 755686965612900830, 1007207998771818502, 1106620642037331050, 1335522744866959982, 1088465368835421338, 1281276973296906966, 304717654130520070, 196428725619781654] ++ tail) = some tail from by
      intro tail
      rfl) suffix836
  | decide +kernel

theorem ok_root_5_8_11_b8_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.r.v).add T3_5.l.l.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_7.l.r T2_11.r.r T3_5.l.l T4_8.l.r T5_11.l.l suffix836 = some suffix837 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.r.v).add T3_5.l.l.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_7.l.r T2_11.r.r T3_5.l.l T4_8.l.r T5_11.l.l ([1116440435774977778] ++ tail) = some tail from by
      intro tail
      rfl) suffix837
  | decide +kernel

theorem ok_root_5_8_11_b8_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.r.v).add T3_5.l.l.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_7.l.r T2_11.r.r T3_5.l.l T4_8.l.r T5_11.l.r suffix837 = some suffix870 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.r.v).add T3_5.l.l.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_7.l.r T2_11.r.r T3_5.l.l T4_8.l.r T5_11.l.r ([0, 1606902147494966538, 1939, 1877539701095659530, 1939, 1543649331205109050, 1939, 1763, 1939, 783271199244284678, 1751, 1026816906859607570, 1751, 792014412864025446, 1751, 810573447091451354, 1751, 1291474607861135026, 1713886710699292154, 9, 9, 1246249358505014970, 240907266868377534, 1444684324317166042, 1939, 350750103662752994, 7889456761541134, 405320518485317706, 854653819956267290, 377525273693779210, 7471204910723678, 332972473463076882, 1755] ++ tail) = some tail from by
      intro tail
      rfl) suffix870
  | decide +kernel

theorem ok_root_5_8_11_b8_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.r.v).add T3_5.l.r.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_7.l.r T2_11.r.r T3_5.l.r T4_8.l.l T5_11.l.l suffix870 = some suffix871 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.r.v).add T3_5.l.r.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_7.l.r T2_11.r.r T3_5.l.r T4_8.l.l T5_11.l.l ([917380896049329514] ++ tail) = some tail from by
      intro tail
      rfl) suffix871
  | decide +kernel

theorem ok_root_5_8_11_b8_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.r.v).add T3_5.l.r.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_7.l.r T2_11.r.r T3_5.l.r T4_8.l.l T5_11.l.r suffix871 = some suffix890 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.r.v).add T3_5.l.r.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_7.l.r T2_11.r.r T3_5.l.r T4_8.l.l T5_11.l.r ([0, 5, 1371480375561285806, 1318157351122891766, 1542590652494115326, 5, 5, 1443326571115967222, 934930391024504838, 21, 808926306883186694, 21, 628615007227080870, 5, 1209025650757727102, 5, 5, 196199769729659142, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix890
  | decide +kernel

theorem ok_root_5_8_11_b8_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.r.v).add T3_5.l.r.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_7.l.r T2_11.r.r T3_5.l.r T4_8.l.r T5_11.l.l suffix890 = some suffix891 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.r.v).add T3_5.l.r.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_7.l.r T2_11.r.r T3_5.l.r T4_8.l.r T5_11.l.l ([818762687038093386] ++ tail) = some tail from by
      intro tail
      rfl) suffix891
  | decide +kernel

theorem ok_root_5_8_11_b8_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.r.v).add T3_5.l.r.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_7.l.r T2_11.r.r T3_5.l.r T4_8.l.r T5_11.l.r suffix891 = some suffix924 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.r.v).add T3_5.l.r.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_7.l.r T2_11.r.r T3_5.l.r T4_8.l.r T5_11.l.r ([0, 1471428906593547682, 1755, 1755, 1755, 1390205663543555634, 1755, 1755, 1755, 764790393467302910, 1755, 765211918376891978, 1751, 701563956707194042, 1755, 683891926960699130, 1755, 1174024510127470338, 402244493073447166, 1345371907620338154, 1755, 1097296066358802298, 478246611521108510, 1237065485728610890, 1755, 21, 6715092959012602, 296644489416538186, 1755, 21, 6740481455019194, 206317264452974810, 1755] ++ tail) = some tail from by
      intro tail
      rfl) suffix924
  | decide +kernel

theorem ok_root_5_8_11_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_11.r.v).add T3_5.l.v).add T4_8.l.v).add T5_11.l.v) T1_7.l T2_11.r T3_5.l T4_8.l T5_11.l suffix448 = some suffix924 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_7.l T2_11.r T3_5.l T4_8.l T5_11.l suffix449 = some suffix924
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix717)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix584)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix517)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix483)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix450)
            · exact ok_root_5_8_11_b8_b0
            · exact ok_root_5_8_11_b8_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix484)
            · exact ok_root_5_8_11_b8_b2
            · exact ok_root_5_8_11_b8_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix550)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix518)
            · exact ok_root_5_8_11_b8_b4
            · exact ok_root_5_8_11_b8_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix551)
            · exact ok_root_5_8_11_b8_b6
            · exact ok_root_5_8_11_b8_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix650)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix616)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix585)
            · exact ok_root_5_8_11_b8_b8
            · exact ok_root_5_8_11_b8_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix617)
            · exact ok_root_5_8_11_b8_b10
            · exact ok_root_5_8_11_b8_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix683)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix651)
            · exact ok_root_5_8_11_b8_b12
            · exact ok_root_5_8_11_b8_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix684)
            · exact ok_root_5_8_11_b8_b14
            · exact ok_root_5_8_11_b8_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix814)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix768)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix741)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix718)
            · exact ok_root_5_8_11_b8_b16
            · exact ok_root_5_8_11_b8_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix742)
            · exact ok_root_5_8_11_b8_b18
            · exact ok_root_5_8_11_b8_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix784)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix769)
            · exact ok_root_5_8_11_b8_b20
            · exact ok_root_5_8_11_b8_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix785)
            · exact ok_root_5_8_11_b8_b22
            · exact ok_root_5_8_11_b8_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix870)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix836)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix815)
            · exact ok_root_5_8_11_b8_b24
            · exact ok_root_5_8_11_b8_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix837)
            · exact ok_root_5_8_11_b8_b26
            · exact ok_root_5_8_11_b8_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix890)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix871)
            · exact ok_root_5_8_11_b8_b28
            · exact ok_root_5_8_11_b8_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix891)
            · exact ok_root_5_8_11_b8_b30
            · exact ok_root_5_8_11_b8_b31

theorem ok_root_5_8_11_b9_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_5.l.l.v).add T4_8.l.l.v).add T5_11.r.l.v) T1_7.l.l T2_11.r.l T3_5.l.l T4_8.l.l T5_11.r.l suffix925 = some suffix954 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_5.l.l.v).add T4_8.l.l.v).add T5_11.r.l.v) T1_7.l.l T2_11.r.l T3_5.l.l T4_8.l.l T5_11.r.l ([0, 3244221870953369606, 4185078556847476742, 4607402163007778926, 3171997005278720006, 3860709132302545134, 4400025225156423870, 1, 1, 3289486591482212358, 3734486353546231814, 2686039194479308806, 1, 3181232903069151238, 3626188710454632454, 3333854578129899526, 4184626128725381614, 4256024789475205974, 3198583659984580702, 3914233929078403678, 4021722976577577894, 2712902994817863686, 13, 3397116259491917830, 3716076620132950406, 2622681340016390150, 3036243668042280966, 3252754574972022790, 3679678387458957590] ++ tail) = some tail from by
      intro tail
      rfl) suffix954
  | decide +kernel

theorem ok_root_5_8_11_b9_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_5.l.l.v).add T4_8.l.l.v).add T5_11.r.r.v) T1_7.l.l T2_11.r.l T3_5.l.l T4_8.l.l T5_11.r.r suffix954 = some suffix955 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_5.l.l.v).add T4_8.l.l.v).add T5_11.r.r.v) T1_7.l.l T2_11.r.l T3_5.l.l T4_8.l.l T5_11.r.r ([3608437962338258950] ++ tail) = some tail from by
      intro tail
      rfl) suffix955
  | decide +kernel

theorem ok_root_5_8_11_b9_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_5.l.l.v).add T4_8.l.r.v).add T5_11.r.l.v) T1_7.l.l T2_11.r.l T3_5.l.l T4_8.l.r T5_11.r.l suffix955 = some suffix985 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_5.l.l.v).add T4_8.l.r.v).add T5_11.r.l.v) T1_7.l.l T2_11.r.l T3_5.l.l T4_8.l.r T5_11.r.l ([0, 4455347069966890162, 21, 21, 4608051488327685170, 21, 4428210693496146090, 4590692888726638598, 4607754049861870134, 4608847612062598754, 21, 4365204743891185670, 4607314202542408110, 4608504358528312858, 4607630397618718418, 9, 9, 9, 4166567187109369562, 4336974838253381426, 4040817914845604394, 21, 4230036019081180046, 4166322232993195306, 4077238490190997706, 4607630946619148594, 4508551204979814966, 4156910413736469730, 4274935070321969346, 4607199938346428690] ++ tail) = some tail from by
      intro tail
      rfl) suffix985
  | decide +kernel

theorem ok_root_5_8_11_b9_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_5.l.l.v).add T4_8.l.r.v).add T5_11.r.r.v) T1_7.l.l T2_11.r.l T3_5.l.l T4_8.l.r T5_11.r.r suffix985 = some suffix986 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_5.l.l.v).add T4_8.l.r.v).add T5_11.r.r.v) T1_7.l.l T2_11.r.l T3_5.l.l T4_8.l.r T5_11.r.r ([4607665959755940454] ++ tail) = some tail from by
      intro tail
      rfl) suffix986
  | decide +kernel

theorem ok_root_5_8_11_b9_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_5.l.r.v).add T4_8.l.l.v).add T5_11.r.l.v) T1_7.l.l T2_11.r.l T3_5.l.r T4_8.l.l T5_11.r.l suffix986 = some suffix987 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_5.l.r.v).add T4_8.l.l.v).add T5_11.r.l.v) T1_7.l.l T2_11.r.l T3_5.l.r T4_8.l.l T5_11.r.l ([3126740814672163150] ++ tail) = some tail from by
      intro tail
      rfl) suffix987
  | decide +kernel


end MUB6Joint.Seed0Native.Slab07_11
