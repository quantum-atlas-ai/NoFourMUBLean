import MUB6Joint.FirstArithmetic.Parts.Slab06_01.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab06_01
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_6.v).add T2_1.v).add v.v) T1_6 T2_1 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix6 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([2426714528694216962, 2507036052344695362, 2444447452494949058, 819652162028931410, 1044831297581845766, 558443000869588046] ++ tail) = some tail from by
      intro tail
      rfl) suffix6
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix6 = some suffix11 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([21, 17, 17, 1661694156447598818, 1751897686838889362] ++ tail) = some tail from by
      intro tail
      rfl) suffix11
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix11 = some suffix23 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([3833077860544515798, 1, 0, 0, 817581815992672254, 0, 1, 1, 0, 2056299808877867006, 1650976168639344630, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix23
  | decide +kernel

noncomputable def run_root_3 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_6.v).add T2_1.v).add T3_3.v).add v.v) T1_6 T2_1 T3_3 v L5

theorem ok_root_3_0 : run_root_3 T4_0 suffix23 = some suffix28 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_0 ([4031825582238076662, 4066756408739740210, 4437418601850336578, 4357365188056313934, 3452555857310756870] ++ tail) = some tail from by
      intro tail
      rfl) suffix28
  | decide +kernel

theorem ok_root_3_1 : run_root_3 T4_1 suffix28 = some suffix31 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_1 ([3350683905889921938, 3851197812565350858, 3581786677652559826] ++ tail) = some tail from by
      intro tail
      rfl) suffix31
  | decide +kernel

theorem ok_root_3_2 : run_root_3 T4_2 suffix31 = some suffix45 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_2 ([0, 1, 0, 3100482882747887614, 3334985898309111310, 3396845049988730878, 3343350983528352998, 3000682686162817022, 3424239853816282798, 3242597334259592774, 3544469252536450262, 3215574616189115678, 0, 3252751225719437786] ++ tail) = some tail from by
      intro tail
      rfl) suffix45
  | decide +kernel

noncomputable def run_root_3_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_6.v).add T2_1.v).add T3_3.v).add T4_3.v).add v.v) T1_6 T2_1 T3_3 T4_3 v

theorem ok_root_3_3_0 : run_root_3_3 T5_0 suffix45 = some suffix45 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_3 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix45
  | decide +kernel

theorem ok_root_3_3_1 : run_root_3_3 T5_1 suffix45 = some suffix45 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_3 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix45
  | decide +kernel

theorem ok_root_3_3_2 : run_root_3_3 T5_2 suffix45 = some suffix45 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_3 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix45
  | decide +kernel

theorem ok_root_3_3_3 : run_root_3_3 T5_3 suffix45 = some suffix54 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_3 T5_3 ([0, 1, 1416437661027991550, 2658568651708112894, 1992520310615965694, 1, 1317217869008916478, 2558658572780326910, 1874899263818489854] ++ tail) = some tail from by
      intro tail
      rfl) suffix54
  | decide +kernel

theorem ok_root_3_3_4_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_1.l.v).add T3_3.l.v).add T4_3.l.v).add T5_4.l.v) T1_6.l T2_1.l T3_3.l T4_3.l T5_4.l suffix55 = some suffix67 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_1.l.v).add T3_3.l.v).add T4_3.l.v).add T5_4.l.v) T1_6.l T2_1.l T3_3.l T4_3.l T5_4.l ([0, 1, 1, 1, 1, 1, 1, 1, 1, 2407553650845724670, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix67
  | decide +kernel

theorem ok_root_3_3_4_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_1.l.v).add T3_3.l.v).add T4_3.l.v).add T5_4.r.v) T1_6.l T2_1.l T3_3.l T4_3.l T5_4.r suffix67 = some suffix75 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_1.l.v).add T3_3.l.v).add T4_3.l.v).add T5_4.r.v) T1_6.l T2_1.l T3_3.l T4_3.l T5_4.r ([0, 13, 2651239765816160254, 3164007750672134142, 13, 2506904992781447166, 2552230589909450494, 1984302692887269374] ++ tail) = some tail from by
      intro tail
      rfl) suffix75
  | decide +kernel

theorem ok_root_3_3_4_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_1.l.v).add T3_3.l.v).add T4_3.r.v).add T5_4.l.v) T1_6.l T2_1.l T3_3.l T4_3.r T5_4.l suffix75 = some suffix81 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_1.l.v).add T3_3.l.v).add T4_3.r.v).add T5_4.l.v) T1_6.l T2_1.l T3_3.l T4_3.r T5_4.l ([0, 1, 1687628965387165694, 1, 1453239860739887102, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix81
  | decide +kernel

theorem ok_root_3_3_4_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_1.l.v).add T3_3.l.v).add T4_3.r.v).add T5_4.r.v) T1_6.l T2_1.l T3_3.l T4_3.r T5_4.r suffix81 = some suffix83 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_1.l.v).add T3_3.l.v).add T4_3.r.v).add T5_4.r.v) T1_6.l T2_1.l T3_3.l T4_3.r T5_4.r ([0, 1300561280291221494] ++ tail) = some tail from by
      intro tail
      rfl) suffix83
  | decide +kernel

theorem ok_root_3_3_4_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_1.l.v).add T3_3.r.v).add T4_3.l.v).add T5_4.l.v) T1_6.l T2_1.l T3_3.r T4_3.l T5_4.l suffix83 = some suffix159 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_1.l.v).add T3_3.r.v).add T4_3.l.v).add T5_4.l.v) T1_6.l T2_1.l T3_3.r T4_3.l T5_4.l ([0, 1, 1, 1, 2812850830415167486, 3519150145311731710, 1, 3118717322182221822, 1, 1, 1, 3244430885207609342, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3406542682348539902, 1, 1447, 1, 1, 1, 1, 1, 1, 1, 3563517870385680382, 2955779349770936318, 0, 1, 3555117378520907774, 1, 3217638029858963454, 3815912698064560126, 3397280930379865998, 3536918572024594430, 1, 1, 1, 1, 3379292542184194046, 17, 3716789602578780158, 3262102671154634750, 1447, 17, 17, 3815380998762536958, 17, 1, 1, 3136089511689027582, 17, 17, 3554251333731524606, 1, 1, 1, 1, 2577335599683055614] ++ tail) = some tail from by
      intro tail
      rfl) suffix159
  | decide +kernel

theorem ok_root_3_3_4_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_1.l.v).add T3_3.r.v).add T4_3.l.v).add T5_4.r.v) T1_6.l T2_1.l T3_3.r T4_3.l T5_4.r suffix159 = some suffix335 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_1.l.v).add T3_3.r.v).add T4_3.l.v).add T5_4.r.v) T1_6.l T2_1.l T3_3.r T4_3.l T5_4.r ([0, 13, 2930216420796428286, 13, 13, 3272111537959870462, 3038091371528006910, 1, 2713374836332367870, 13, 3474272074101649406, 13, 0, 1, 13, 2570122350802055166, 2543337937926385662, 3361928572080443390, 3380048283029008286, 2911982386442080254, 2930198742602207230, 1, 13, 1, 2381085197750767614, 1, 13, 1, 2749958009317347326, 3145923052330717182, 3209140203128786942, 2515973721863352318, 2444118283019579110, 3492216310264082430, 3510362400838971238, 1447, 1455, 1, 3019909880030507006, 1, 2254922895051124734, 1, 3325670835873910662, 1507, 1507, 0, 13, 2480573003464273886, 13, 2867324020391538470, 13, 13, 13, 13, 13, 13, 13, 2354125455309847838, 2255142926042119090, 3379889953015811550, 13, 2894204879980519006, 2714184040255675422, 13, 2156010708573339302, 13, 13, 2641862563778670302, 13, 3725822700168507190, 13, 0, 3636252239759339518, 3609336040375504702, 3262805666670903294, 3326013978602303486, 3933041137632051198, 3834111401984855790, 3636076584941019134, 3726253709580845006, 3501126650271346686, 13, 3091624874746978302, 3118778052953485310, 3779918750377017342, 13, 3442412996373520382, 3510045743220858878, 3860957206209417214, 3798073808194121438, 1447, 1455, 4274624155947864062, 4094752832372854366, 4040542915348029438, 1455, 3653800428192731134, 3608905031817858830, 1507, 1455, 4031491374583140350, 3887604841808891550, 3680351719462289406, 1455, 0, 13, 3209061031172869766, 13, 13, 3528288839864274430, 13, 13, 3028837881425374934, 13, 13, 3343588478709780054, 13, 3636120143410933086, 13, 1455, 1455, 3905825948295138526, 13, 1455, 1455, 13, 13, 1455, 2911568368960973846, 3725681963309321534, 13, 1455, 3298227026919975762, 3145298152561913846, 13, 722494053680103422, 2236265919266254414, 3360828820623191822, 13, 0, 1, 13, 1, 2956569293083709438, 13, 1, 3325345382032941054, 1, 1, 3451252656723455774, 1, 2992149446300348414, 17, 3716468056061136566, 3423664107202461694, 3459762877711667086, 1, 1, 1, 3216533313562398606, 0, 13, 13, 13, 13, 13, 13, 2857252494833487454, 13, 13, 13, 3261899163006127526, 13, 2659006150483545734, 3045673604443344350, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix335
  | decide +kernel

theorem ok_root_3_3_4_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_1.l.v).add T3_3.r.v).add T4_3.r.v).add T5_4.l.v) T1_6.l T2_1.l T3_3.r T4_3.r T5_4.l suffix335 = some suffix422 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_1.l.v).add T3_3.r.v).add T4_3.r.v).add T5_4.l.v) T1_6.l T2_1.l T3_3.r T4_3.r T5_4.l ([0, 1, 1957668978881282046, 872693823107505710, 5, 2308545259132427846, 1525236348150094818, 1, 1, 637992003417677046, 1830900407816544254, 0, 1, 1, 1, 882298751862349822, 1, 2263781494386753534, 1687418341448228422, 1390633695777398566, 1, 1, 21, 1, 1, 1, 1, 1, 1615672586116853758, 557758748110839806, 36018575496790014, 2182250997991350270, 1447, 1273061294173330998, 593770021931458422, 1, 1, 21, 21, 1, 1, 1, 458424212584005630, 827108646428090030, 8047495070490358, 2235740727290109622, 0, 2614402799684820678, 2623594450445672358, 5, 1903406319977635182, 5, 2866331580010339862, 5, 5, 1, 1, 1, 1759238226662399494, 1, 2758201088355081886, 5, 2119086426929765582, 2577996062824341206, 1447, 1821893441580178574, 1511, 2838747547961400646, 2928801767959305622, 5, 2037749607743626002, 1, 1131382388221493246, 1668726910735097150, 1326743644383747494, 2721627414860930542, 2757620821424873062, 2064612669758905350, 1884574255027330026, 5, 998131191146093418, 1, 961793254411603966, 21, 1, 1172785259100930046, 7172032009854118] ++ tail) = some tail from by
      intro tail
      rfl) suffix422
  | decide +kernel

theorem ok_root_3_3_4_b7_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_1.l.l.v).add T3_3.r.l.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_6.l.l T2_1.l.l T3_3.r.l T4_3.r.l T5_4.r.l suffix423 = some suffix424 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_1.l.l.v).add T3_3.r.l.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_6.l.l T2_1.l.l T3_3.r.l T4_3.r.l T5_4.r.l ([1868040578903359486] ++ tail) = some tail from by
      intro tail
      rfl) suffix424
  | decide +kernel

theorem ok_root_3_3_4_b7_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_1.l.l.v).add T3_3.r.l.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_6.l.l T2_1.l.l T3_3.r.l T4_3.r.l T5_4.r.r suffix424 = some suffix425 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_1.l.l.v).add T3_3.r.l.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_6.l.l T2_1.l.l T3_3.r.l T4_3.r.l T5_4.r.r ([1625592762967011318] ++ tail) = some tail from by
      intro tail
      rfl) suffix425
  | decide +kernel

theorem ok_root_3_3_4_b7_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_1.l.l.v).add T3_3.r.l.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_6.l.l T2_1.l.l T3_3.r.l T4_3.r.r T5_4.r.l suffix425 = some suffix426 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_1.l.l.v).add T3_3.r.l.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_6.l.l T2_1.l.l T3_3.r.l T4_3.r.r T5_4.r.l ([8908485991350006] ++ tail) = some tail from by
      intro tail
      rfl) suffix426
  | decide +kernel

theorem ok_root_3_3_4_b7_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_1.l.l.v).add T3_3.r.l.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_6.l.l T2_1.l.l T3_3.r.l T4_3.r.r T5_4.r.r suffix426 = some suffix426 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_1.l.l.v).add T3_3.r.l.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_6.l.l T2_1.l.l T3_3.r.l T4_3.r.r T5_4.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix426
  | decide +kernel

theorem ok_root_3_3_4_b7_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_1.l.l.v).add T3_3.r.r.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_6.l.l T2_1.l.l T3_3.r.r T4_3.r.l T5_4.r.l suffix426 = some suffix427 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_1.l.l.v).add T3_3.r.r.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_6.l.l T2_1.l.l T3_3.r.r T4_3.r.l T5_4.r.l ([2182962734847499982] ++ tail) = some tail from by
      intro tail
      rfl) suffix427
  | decide +kernel

theorem ok_root_3_3_4_b7_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_1.l.l.v).add T3_3.r.r.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_6.l.l T2_1.l.l T3_3.r.r T4_3.r.l T5_4.r.r suffix427 = some suffix428 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_1.l.l.v).add T3_3.r.r.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_6.l.l T2_1.l.l T3_3.r.r T4_3.r.l T5_4.r.r ([1922469700211129798] ++ tail) = some tail from by
      intro tail
      rfl) suffix428
  | decide +kernel

theorem ok_root_3_3_4_b7_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_1.l.l.v).add T3_3.r.r.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_6.l.l T2_1.l.l T3_3.r.r T4_3.r.r T5_4.r.l suffix428 = some suffix429 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_1.l.l.v).add T3_3.r.r.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_6.l.l T2_1.l.l T3_3.r.r T4_3.r.r T5_4.r.l ([1061836040353880890] ++ tail) = some tail from by
      intro tail
      rfl) suffix429
  | decide +kernel

theorem ok_root_3_3_4_b7_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_1.l.l.v).add T3_3.r.r.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_6.l.l T2_1.l.l T3_3.r.r T4_3.r.r T5_4.r.r suffix429 = some suffix430 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_1.l.l.v).add T3_3.r.r.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_6.l.l T2_1.l.l T3_3.r.r T4_3.r.r T5_4.r.r ([63039334802004410] ++ tail) = some tail from by
      intro tail
      rfl) suffix430
  | decide +kernel

theorem ok_root_3_3_4_b7_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_1.l.r.v).add T3_3.r.l.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_6.l.l T2_1.l.r T3_3.r.l T4_3.r.l T5_4.r.l suffix430 = some suffix431 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_1.l.r.v).add T3_3.r.l.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_6.l.l T2_1.l.r T3_3.r.l T4_3.r.l T5_4.r.l ([1007584739937333246] ++ tail) = some tail from by
      intro tail
      rfl) suffix431
  | decide +kernel

theorem ok_root_3_3_4_b7_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_1.l.r.v).add T3_3.r.l.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_6.l.l T2_1.l.r T3_3.r.l T4_3.r.l T5_4.r.r suffix431 = some suffix431 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_1.l.r.v).add T3_3.r.l.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_6.l.l T2_1.l.r T3_3.r.l T4_3.r.l T5_4.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix431
  | decide +kernel

theorem ok_root_3_3_4_b7_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_1.l.r.v).add T3_3.r.l.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_6.l.l T2_1.l.r T3_3.r.l T4_3.r.r T5_4.r.l suffix431 = some suffix431 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_1.l.r.v).add T3_3.r.l.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_6.l.l T2_1.l.r T3_3.r.l T4_3.r.r T5_4.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix431
  | decide +kernel

theorem ok_root_3_3_4_b7_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_1.l.r.v).add T3_3.r.l.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_6.l.l T2_1.l.r T3_3.r.l T4_3.r.r T5_4.r.r suffix431 = some suffix431 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_1.l.r.v).add T3_3.r.l.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_6.l.l T2_1.l.r T3_3.r.l T4_3.r.r T5_4.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix431
  | decide +kernel

theorem ok_root_3_3_4_b7_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_1.l.r.v).add T3_3.r.r.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_6.l.l T2_1.l.r T3_3.r.r T4_3.r.l T5_4.r.l suffix431 = some suffix432 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_1.l.r.v).add T3_3.r.r.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_6.l.l T2_1.l.r T3_3.r.r T4_3.r.l T5_4.r.l ([1164885109489524734] ++ tail) = some tail from by
      intro tail
      rfl) suffix432
  | decide +kernel

theorem ok_root_3_3_4_b7_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_1.l.r.v).add T3_3.r.r.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_6.l.l T2_1.l.r T3_3.r.r T4_3.r.l T5_4.r.r suffix432 = some suffix433 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_1.l.r.v).add T3_3.r.r.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_6.l.l T2_1.l.r T3_3.r.r T4_3.r.l T5_4.r.r ([764552015695027838] ++ tail) = some tail from by
      intro tail
      rfl) suffix433
  | decide +kernel

theorem ok_root_3_3_4_b7_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_1.l.r.v).add T3_3.r.r.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_6.l.l T2_1.l.r T3_3.r.r T4_3.r.r T5_4.r.l suffix433 = some suffix434 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_1.l.r.v).add T3_3.r.r.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_6.l.l T2_1.l.r T3_3.r.r T4_3.r.r T5_4.r.l ([7866124796623902] ++ tail) = some tail from by
      intro tail
      rfl) suffix434
  | decide +kernel

theorem ok_root_3_3_4_b7_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_1.l.r.v).add T3_3.r.r.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_6.l.l T2_1.l.r T3_3.r.r T4_3.r.r T5_4.r.r suffix434 = some suffix435 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_1.l.r.v).add T3_3.r.r.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_6.l.l T2_1.l.r T3_3.r.r T4_3.r.r T5_4.r.r ([7940608103504354] ++ tail) = some tail from by
      intro tail
      rfl) suffix435
  | decide +kernel

theorem ok_root_3_3_4_b7_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_1.l.l.v).add T3_3.r.l.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_6.l.r T2_1.l.l T3_3.r.l T4_3.r.l T5_4.r.l suffix435 = some suffix467 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_1.l.l.v).add T3_3.r.l.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_6.l.r T2_1.l.l T3_3.r.l T4_3.r.l T5_4.r.l ([0, 1769119904936833022, 1580399457992593406, 630501715125198726, 21, 2174008336688406526, 2039282646744616958, 963460113459503102, 774616663068720798, 1, 21, 21, 2020736351620431870, 1876924336335826942, 882096081566269438, 21, 1444922681662132078, 1489914688881462502, 189149595310058870, 423187079051676466, 1447, 1455, 81063376772234886, 243192739643009922, 1246605797012492286, 1116247586327146166, 21, 21, 1507, 1507, 8600785097981750, 8767781551869134] ++ tail) = some tail from by
      intro tail
      rfl) suffix467
  | decide +kernel

theorem ok_root_3_3_4_b7_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_1.l.l.v).add T3_3.r.l.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_6.l.r T2_1.l.l T3_3.r.l T4_3.r.l T5_4.r.r suffix467 = some suffix488 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_1.l.l.v).add T3_3.r.l.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_6.l.r T2_1.l.l T3_3.r.l T4_3.r.l T5_4.r.r ([0, 1499413743495827030, 1814665107970428926, 1607780716419788342, 765609360534293630, 17, 1643158946881359870, 1391335212925456150, 21, 1480916242770557738, 1426925755081210306, 567196585162774922, 1598132505938082854, 1481135599635954130, 324257352363395370, 351278804057446202, 1143260387998882966, 1071404352481189598, 981420295094991850, 8882010209340074, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix488
  | decide +kernel

theorem ok_root_3_3_4_b7_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_1.l.l.v).add T3_3.r.l.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_6.l.r T2_1.l.l T3_3.r.l T4_3.r.r T5_4.r.l suffix488 = some suffix489 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_1.l.l.v).add T3_3.r.l.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_6.l.r T2_1.l.l T3_3.r.l T4_3.r.r T5_4.r.l ([8258236039015394] ++ tail) = some tail from by
      intro tail
      rfl) suffix489
  | decide +kernel

theorem ok_root_3_3_4_b7_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_1.l.l.v).add T3_3.r.l.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_6.l.r T2_1.l.l T3_3.r.l T4_3.r.r T5_4.r.r suffix489 = some suffix490 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_1.l.l.v).add T3_3.r.l.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_6.l.r T2_1.l.l T3_3.r.l T4_3.r.r T5_4.r.r ([8416161987504362] ++ tail) = some tail from by
      intro tail
      rfl) suffix490
  | decide +kernel

theorem ok_root_3_3_4_b7_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_1.l.l.v).add T3_3.r.r.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_6.l.r T2_1.l.l T3_3.r.r T4_3.r.l T5_4.r.l suffix490 = some suffix523 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_1.l.l.v).add T3_3.r.r.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_6.l.r T2_1.l.l T3_3.r.r T4_3.r.l T5_4.r.l ([0, 1455, 1455, 1651626841447865846, 1455, 2938511984326352550, 1455, 2119350326766083150, 1455, 2416578036029063166, 2317762383185715198, 1471385927757602486, 927140573905690598, 2785327882778451798, 2803517687769202686, 1975164632658091254, 1732286706024979766, 1447, 1455, 1511, 1455, 1455, 1455, 1511, 1455, 1507, 1455, 1507, 1507, 1507, 1455, 1511, 1511] ++ tail) = some tail from by
      intro tail
      rfl) suffix523
  | decide +kernel

theorem ok_root_3_3_4_b7_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_1.l.l.v).add T3_3.r.r.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_6.l.r T2_1.l.l T3_3.r.r T4_3.r.l T5_4.r.r suffix523 = some suffix556 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_1.l.l.v).add T3_3.r.r.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_6.l.r T2_1.l.l T3_3.r.r T4_3.r.l T5_4.r.r ([0, 1455, 1455, 1455, 837666628888758922, 1455, 1455, 1455, 1463, 2165000120038592510, 1985036308688383510, 450356863927222054, 423335188628139094, 1455, 2506728188845395254, 1255498486850264462, 387305822168128782, 1455, 1455, 1455, 1467, 1455, 1455, 1455, 1455, 1455, 1515, 1515, 8723526767830922, 1455, 1455, 1455, 1455] ++ tail) = some tail from by
      intro tail
      rfl) suffix556
  | decide +kernel

theorem ok_root_3_3_4_b7_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_1.l.l.v).add T3_3.r.r.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_6.l.r T2_1.l.l T3_3.r.r T4_3.r.r T5_4.r.l suffix556 = some suffix588 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_1.l.l.v).add T3_3.r.r.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_6.l.r T2_1.l.l T3_3.r.r T4_3.r.r T5_4.r.l ([0, 890857961625230290, 135089024636296122, 305628075977087578, 8698423687944554, 1462194869970672298, 1070817194893384234, 5, 422607343235111106, 737629849597779078, 21, 21, 1336023574359579482, 926583079361846034, 827398772530092594, 21, 8390981397494138, 8549130206087074, 8276709556754378, 8382150660572842, 836186675183884346, 8206564959917562, 134087486577055450, 8188963853063538, 8117881875544730, 8258490087893242, 21, 21, 691956854607059322, 7906982577313786, 52886053354215458, 7986301681415906] ++ tail) = some tail from by
      intro tail
      rfl) suffix588
  | decide +kernel

theorem ok_root_3_3_4_b7_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_1.l.l.v).add T3_3.r.r.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_6.l.r T2_1.l.l T3_3.r.r T4_3.r.r T5_4.r.r suffix588 = some suffix616 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_1.l.l.v).add T3_3.r.r.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_6.l.r T2_1.l.l T3_3.r.r T4_3.r.r T5_4.r.r ([0, 162128051034823130, 17, 17, 324011451217877290, 117092029863647010, 8680909331330946, 17, 21, 21, 188648109658610322, 8706322795870410, 21, 17, 8672103366583810, 8751104785982602, 8470008243709338, 8391016110605310, 8522708063175246, 8303158108668986, 8390972775703342, 8372714416695170, 21, 21, 8073910319998514, 8205671008707754, 8091734233023946, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix616
  | decide +kernel

theorem ok_root_3_3_4_b7_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_1.l.r.v).add T3_3.r.l.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_6.l.r T2_1.l.r T3_3.r.l T4_3.r.l T5_4.r.l suffix616 = some suffix617 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_1.l.r.v).add T3_3.r.l.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_6.l.r T2_1.l.r T3_3.r.l T4_3.r.l T5_4.r.l ([7324248601718414] ++ tail) = some tail from by
      intro tail
      rfl) suffix617
  | decide +kernel

theorem ok_root_3_3_4_b7_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_1.l.r.v).add T3_3.r.l.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_6.l.r T2_1.l.r T3_3.r.l T4_3.r.l T5_4.r.r suffix617 = some suffix618 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_1.l.r.v).add T3_3.r.l.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_6.l.r T2_1.l.r T3_3.r.l T4_3.r.l T5_4.r.r ([7930594569629174] ++ tail) = some tail from by
      intro tail
      rfl) suffix618
  | decide +kernel

theorem ok_root_3_3_4_b7_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_1.l.r.v).add T3_3.r.l.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_6.l.r T2_1.l.r T3_3.r.l T4_3.r.r T5_4.r.l suffix618 = some suffix619 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_1.l.r.v).add T3_3.r.l.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_6.l.r T2_1.l.r T3_3.r.l T4_3.r.r T5_4.r.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix619
  | decide +kernel

theorem ok_root_3_3_4_b7_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_1.l.r.v).add T3_3.r.l.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_6.l.r T2_1.l.r T3_3.r.l T4_3.r.r T5_4.r.r suffix619 = some suffix619 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_1.l.r.v).add T3_3.r.l.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_6.l.r T2_1.l.r T3_3.r.l T4_3.r.r T5_4.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix619
  | decide +kernel

theorem ok_root_3_3_4_b7_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_1.l.r.v).add T3_3.r.r.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_6.l.r T2_1.l.r T3_3.r.r T4_3.r.l T5_4.r.l suffix619 = some suffix651 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_1.l.r.v).add T3_3.r.r.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_6.l.r T2_1.l.r T3_3.r.r T4_3.r.l T5_4.r.l ([0, 1, 2128461631088123902, 1, 21, 2641124570727235582, 2569224936938110974, 1803966136899870118, 1507018583572487710, 1, 1, 21, 1, 1, 1, 21, 496756680699129854, 1507, 205804528056934374, 1507, 2541315509832548350, 1507, 1317208491487665358, 1519, 1, 1542518750788063230, 21, 21, 1, 2099970967027523582, 952258394788470270, 403109373947624798] ++ tail) = some tail from by
      intro tail
      rfl) suffix651
  | decide +kernel

theorem ok_root_3_3_4_b7_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_1.l.r.v).add T3_3.r.r.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_6.l.r T2_1.l.r T3_3.r.r T4_3.r.l T5_4.r.r suffix651 = some suffix680 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_1.l.r.v).add T3_3.r.r.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_6.l.r T2_1.l.r T3_3.r.r T4_3.r.l T5_4.r.r ([0, 1957614678055432190, 13, 21, 21, 2461349145299632110, 2290397077208264126, 926581546528284390, 8686528218152678, 21, 2236019630467407862, 13, 21, 21, 1507, 1165130487723031774, 1515, 21, 1515, 1515, 1515, 1515, 1133033647958863870, 21, 21, 1829965588770565902, 1641201432145783870, 7161879203203970, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix680
  | decide +kernel

theorem ok_root_3_3_4_b7_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_1.l.r.v).add T3_3.r.r.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_6.l.r T2_1.l.r T3_3.r.r T4_3.r.r T5_4.r.l suffix680 = some suffix681 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_1.l.r.v).add T3_3.r.r.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_6.l.r T2_1.l.r T3_3.r.r T4_3.r.r T5_4.r.l ([7347687532890554] ++ tail) = some tail from by
      intro tail
      rfl) suffix681
  | decide +kernel

theorem ok_root_3_3_4_b7_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_1.l.r.v).add T3_3.r.r.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_6.l.r T2_1.l.r T3_3.r.r T4_3.r.r T5_4.r.r suffix681 = some suffix689 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_1.l.r.v).add T3_3.r.r.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_6.l.r T2_1.l.r T3_3.r.r T4_3.r.r T5_4.r.r ([0, 21, 21, 21, 7814095001831322, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix689
  | decide +kernel

theorem ok_root_3_3_4_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_1.l.v).add T3_3.r.v).add T4_3.r.v).add T5_4.r.v) T1_6.l T2_1.l T3_3.r T4_3.r T5_4.r suffix422 = some suffix689 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_6.l T2_1.l T3_3.r T4_3.r T5_4.r suffix423 = some suffix689
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix435)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix430)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix426)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix425)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix424)
            · exact ok_root_3_3_4_b7_b0
            · exact ok_root_3_3_4_b7_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix426)
            · exact ok_root_3_3_4_b7_b2
            · exact ok_root_3_3_4_b7_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix428)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix427)
            · exact ok_root_3_3_4_b7_b4
            · exact ok_root_3_3_4_b7_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix429)
            · exact ok_root_3_3_4_b7_b6
            · exact ok_root_3_3_4_b7_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix431)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix431)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix431)
            · exact ok_root_3_3_4_b7_b8
            · exact ok_root_3_3_4_b7_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix431)
            · exact ok_root_3_3_4_b7_b10
            · exact ok_root_3_3_4_b7_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix433)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix432)
            · exact ok_root_3_3_4_b7_b12
            · exact ok_root_3_3_4_b7_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix434)
            · exact ok_root_3_3_4_b7_b14
            · exact ok_root_3_3_4_b7_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix616)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix490)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix488)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix467)
            · exact ok_root_3_3_4_b7_b16
            · exact ok_root_3_3_4_b7_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix489)
            · exact ok_root_3_3_4_b7_b18
            · exact ok_root_3_3_4_b7_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix556)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix523)
            · exact ok_root_3_3_4_b7_b20
            · exact ok_root_3_3_4_b7_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix588)
            · exact ok_root_3_3_4_b7_b22
            · exact ok_root_3_3_4_b7_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix619)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix618)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix617)
            · exact ok_root_3_3_4_b7_b24
            · exact ok_root_3_3_4_b7_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix619)
            · exact ok_root_3_3_4_b7_b26
            · exact ok_root_3_3_4_b7_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix680)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix651)
            · exact ok_root_3_3_4_b7_b28
            · exact ok_root_3_3_4_b7_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix681)
            · exact ok_root_3_3_4_b7_b30
            · exact ok_root_3_3_4_b7_b31

theorem ok_root_3_3_4_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_1.r.v).add T3_3.l.v).add T4_3.l.v).add T5_4.l.v) T1_6.l T2_1.r T3_3.l T4_3.l T5_4.l suffix689 = some suffix690 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_1.r.v).add T3_3.l.v).add T4_3.l.v).add T5_4.l.v) T1_6.l T2_1.r T3_3.l T4_3.l T5_4.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix690
  | decide +kernel

theorem ok_root_3_3_4_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_1.r.v).add T3_3.l.v).add T4_3.l.v).add T5_4.r.v) T1_6.l T2_1.r T3_3.l T4_3.l T5_4.r suffix690 = some suffix690 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_1.r.v).add T3_3.l.v).add T4_3.l.v).add T5_4.r.v) T1_6.l T2_1.r T3_3.l T4_3.l T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix690
  | decide +kernel

theorem ok_root_3_3_4_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_1.r.v).add T3_3.l.v).add T4_3.r.v).add T5_4.l.v) T1_6.l T2_1.r T3_3.l T4_3.r T5_4.l suffix690 = some suffix691 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_1.r.v).add T3_3.l.v).add T4_3.r.v).add T5_4.l.v) T1_6.l T2_1.r T3_3.l T4_3.r T5_4.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix691
  | decide +kernel

theorem ok_root_3_3_4_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_1.r.v).add T3_3.l.v).add T4_3.r.v).add T5_4.r.v) T1_6.l T2_1.r T3_3.l T4_3.r T5_4.r suffix691 = some suffix691 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_1.r.v).add T3_3.l.v).add T4_3.r.v).add T5_4.r.v) T1_6.l T2_1.r T3_3.l T4_3.r T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix691
  | decide +kernel

theorem ok_root_3_3_4_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_1.r.v).add T3_3.r.v).add T4_3.l.v).add T5_4.l.v) T1_6.l T2_1.r T3_3.r T4_3.l T5_4.l suffix691 = some suffix692 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_1.r.v).add T3_3.r.v).add T4_3.l.v).add T5_4.l.v) T1_6.l T2_1.r T3_3.r T4_3.l T5_4.l ([1757566350187671550] ++ tail) = some tail from by
      intro tail
      rfl) suffix692
  | decide +kernel

theorem ok_root_3_3_4_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_1.r.v).add T3_3.r.v).add T4_3.l.v).add T5_4.r.v) T1_6.l T2_1.r T3_3.r T4_3.l T5_4.r suffix692 = some suffix693 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_1.r.v).add T3_3.r.v).add T4_3.l.v).add T5_4.r.v) T1_6.l T2_1.r T3_3.r T4_3.l T5_4.r ([1397637616335826414] ++ tail) = some tail from by
      intro tail
      rfl) suffix693
  | decide +kernel

theorem ok_root_3_3_4_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_1.r.v).add T3_3.r.v).add T4_3.r.v).add T5_4.l.v) T1_6.l T2_1.r T3_3.r T4_3.r T5_4.l suffix693 = some suffix694 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_1.r.v).add T3_3.r.v).add T4_3.r.v).add T5_4.l.v) T1_6.l T2_1.r T3_3.r T4_3.r T5_4.l ([6555609274559934] ++ tail) = some tail from by
      intro tail
      rfl) suffix694
  | decide +kernel

theorem ok_root_3_3_4_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_1.r.v).add T3_3.r.v).add T4_3.r.v).add T5_4.r.v) T1_6.l T2_1.r T3_3.r T4_3.r T5_4.r suffix694 = some suffix698 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_1.r.v).add T3_3.r.v).add T4_3.r.v).add T5_4.r.v) T1_6.l T2_1.r T3_3.r T4_3.r T5_4.r ([0, 6361254257765750, 6695205170825834, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix698
  | decide +kernel

theorem ok_root_3_3_4_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_1.l.v).add T3_3.l.v).add T4_3.l.v).add T5_4.l.v) T1_6.r T2_1.l T3_3.l T4_3.l T5_4.l suffix698 = some suffix705 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_1.l.v).add T3_3.l.v).add T4_3.l.v).add T5_4.l.v) T1_6.r T2_1.l T3_3.l T4_3.l T5_4.l ([0, 1, 1, 1, 2218051008903442430, 1, 1983319088737250894] ++ tail) = some tail from by
      intro tail
      rfl) suffix705
  | decide +kernel

theorem ok_root_3_3_4_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_1.l.v).add T3_3.l.v).add T4_3.l.v).add T5_4.r.v) T1_6.r T2_1.l T3_3.l T4_3.l T5_4.r suffix705 = some suffix713 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_1.l.v).add T3_3.l.v).add T4_3.l.v).add T5_4.r.v) T1_6.r T2_1.l T3_3.l T4_3.l T5_4.r ([0, 3145580167249719294, 5, 2290337000461299262, 2317560547588455454, 1668681681951866878, 5, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix713
  | decide +kernel

theorem ok_root_3_3_4_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_1.l.v).add T3_3.l.v).add T4_3.r.v).add T5_4.l.v) T1_6.r T2_1.l T3_3.l T4_3.r T5_4.l suffix713 = some suffix718 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_1.l.v).add T3_3.l.v).add T4_3.r.v).add T5_4.l.v) T1_6.r T2_1.l T3_3.l T4_3.r T5_4.l ([0, 1254483978658107390, 1016118618643083262, 21, 889455458919615734] ++ tail) = some tail from by
      intro tail
      rfl) suffix718
  | decide +kernel

theorem ok_root_3_3_4_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_1.l.v).add T3_3.l.v).add T4_3.r.v).add T5_4.r.v) T1_6.r T2_1.l T3_3.l T4_3.r T5_4.r suffix718 = some suffix719 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_1.l.v).add T3_3.l.v).add T4_3.r.v).add T5_4.r.v) T1_6.r T2_1.l T3_3.l T4_3.r T5_4.r ([142350154093452646] ++ tail) = some tail from by
      intro tail
      rfl) suffix719
  | decide +kernel

theorem ok_root_3_3_4_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_1.l.v).add T3_3.r.v).add T4_3.l.v).add T5_4.l.v) T1_6.r T2_1.l T3_3.r T4_3.l T5_4.l suffix719 = some suffix775 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_1.l.v).add T3_3.r.v).add T4_3.l.v).add T5_4.l.v) T1_6.r T2_1.l T3_3.r T4_3.l T5_4.l ([0, 17, 3279773844480692222, 2505393307229982718, 0, 1, 1, 1, 2461420846810623998, 1, 3545679358832062462, 1, 1447, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2316910366848720334, 3770116190218366974, 2982031365884456958, 3099098334920437758, 1, 1, 1, 17, 17, 2684916514501160958, 17, 17, 0, 17, 3432434872223465470, 1447, 17, 17, 17, 1927547454876544790, 17, 3431749231673920622, 17, 1, 1, 1, 2440957150997073726, 17, 17, 2404929331013287606, 17, 1711374697275752126] ++ tail) = some tail from by
      intro tail
      rfl) suffix775
  | decide +kernel

theorem ok_root_3_3_4_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_1.l.v).add T3_3.r.v).add T4_3.l.v).add T5_4.r.v) T1_6.r T2_1.l T3_3.r T4_3.l T5_4.r suffix775 = some suffix977 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_1.l.v).add T3_3.r.v).add T4_3.l.v).add T5_4.r.v) T1_6.r T2_1.l T3_3.r T4_3.l T5_4.r ([0, 3608579781273075710, 3464869007586761950, 0, 3235687241224073214, 3154807114194763390, 2389574324369321502, 2317648706086911006, 3698880524012990462, 3717061790282120958, 1447, 1507, 1, 3073671591397507070, 2173383619357069302, 2110474056551988614, 3451191349505052670, 3460339019671351110, 1507, 2704253465679929342, 3118268684946488846, 5, 2263131054111349634, 2218270953928604138, 4058302086943154174, 3752567614493162806, 1523, 2649939047362853274, 1, 5, 2037880480660471006, 5, 3653092495987105790, 3608302600979480198, 2631066548621541118, 2424635688990276314, 0, 5, 5, 2254703838650563226, 5, 3546153702827531542, 5, 2740669831891098378, 5, 5, 5, 3316434937769737622, 5, 2497387164841540766, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4021719034506600118, 3707214565448661842, 0, 4238463476749742078, 4094647278318120502, 1447, 1455, 17, 4526148418554760550, 3994698378580192414, 1455, 3914301095205253118, 3824466485291126422, 1507, 1507, 17, 4211001997914377702, 3733489407128817078, 1507, 4156827521376021894, 4354985509449940086, 1523, 1523, 17, 3458770941770270826, 3535331971967571610, 17, 4066755013349342558, 1507, 1507, 17, 17, 3287633803726731250, 0, 3896774767653633102, 3707869873917467290, 1455, 1467, 4274342663457532802, 4040480938217773506, 1455, 3707338132018951730, 3653589184103365854, 3482672300580821842, 1507, 2839071373672839498, 4004188258625694758, 3806320146024397466, 1523, 3553960237411071994, 3896287065293191682, 5, 1523, 5, 4129805941396338866, 3959003329714976546, 3450080083526546594, 3090487004568220638, 3797031694125497138, 5, 2739430284209420218, 5, 3913633047806196146, 3886760777398351922, 3287695152839128554, 2937197302701356258, 3153527094926925822, 3090867928882945342, 1946901817299542014, 1947341235513457742, 3449761985429839478, 3324215083520244690, 0, 1, 3590279304869146310, 3036249148469817342, 3063305371875430334, 3958853195465584166, 3463273283612946014, 3508308884611984750, 1, 1, 2720996616133562334, 17, 17, 3206567641005567454, 17, 3796538958674427382, 2882309415844805910, 2774486713869794114, 17, 17, 3044439269431138538, 17, 2468118613853207590, 17, 0, 3450909608878509374, 5, 2847550403920895254, 2613750414541060746, 3779034665662008470, 13, 3449911253495069634, 3180179060743199074, 3270743633710493046, 2550251256181947798, 5, 3580876282166758614, 13, 3098665667099982950, 2882932689419754066, 5, 5, 2523120973918501050, 5, 3715474595641711210, 5, 3017417430998595386, 2765910803109377498, 5, 5, 17, 5, 2756208541134788658, 5, 3472544620573883734, 5, 2423866872723143258, 5, 17, 3359972330812995626, 2702166744817743602, 2585882034312311994, 3044438627762306558, 5, 1793142877262445338, 5, 3071521953937357026, 2197763389478574066, 2144326858072651178] ++ tail) = some tail from by
      intro tail
      rfl) suffix977
  | decide +kernel

theorem ok_root_3_3_4_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_1.l.v).add T3_3.r.v).add T4_3.r.v).add T5_4.l.v) T1_6.r T2_1.l T3_3.r T4_3.r T5_4.l suffix977 = some suffix1059 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_1.l.v).add T3_3.r.v).add T4_3.r.v).add T5_4.l.v) T1_6.r T2_1.l T3_3.r T4_3.r T5_4.l ([0, 1515050909200924670, 0, 1, 1237243257505861334, 8188437715721758, 8434624587852806, 1911595808152182782, 1447, 277723037111950854, 7977692541627346, 1, 1, 21, 21, 1, 1507, 1, 7700057810955454, 844683362615717606, 1191697663363406650, 13, 7951328947931306, 1189864714173640702, 919094960197258958, 13, 259462750771078946, 1, 637746018614639886, 21, 1, 77787574599639038, 6785986136009402, 7137700346185874, 7067486596169486, 7331154329258906, 1910114874202030078, 0, 2496091895701184238, 1447, 1326085007046875994, 1511, 2909824996614347870, 3080469287396260866, 1928925105535064482, 1559586540001171450, 2252853243547770878, 1507, 1132377154676333686, 114854588565167230, 17, 2756209745101651358, 1757770482821634738, 1325363754283571634, 2251807878334679954, 1896023986683227230, 13, 1388115835223780010, 2639117180416566970, 13, 1505213825448240086, 17, 1648325304694967074, 591260177979521314, 411503220353746634, 17, 1140175965504554242, 13, 447998210410952802, 1, 276560771391877118, 21, 103590736470339502, 6504048363915698, 833658509095514006, 653883959242226610, 132719846741370914, 1585275708407416490, 13, 5382579158293542, 941260515545434146, 5756947221997106] ++ tail) = some tail from by
      intro tail
      rfl) suffix1059
  | decide +kernel

theorem ok_root_3_3_4_b23_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_1.l.l.v).add T3_3.r.l.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_6.r.l T2_1.l.l T3_3.r.l T4_3.r.l T5_4.r.l suffix1060 = some suffix1093 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_1.l.l.v).add T3_3.r.l.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_6.r.l T2_1.l.l T3_3.r.l T4_3.r.l T5_4.r.l ([0, 1399390333198732266, 1462475835045059090, 242647961260796394, 548786929403148362, 1447, 1507, 8302958314072378, 8557855522485986, 962628932705570222, 1106761661428357978, 21, 21, 1507, 1507, 7968209212942986, 8196774031231114, 1362974980533836090, 9, 368265326488925986, 9, 1523, 1551791982269953658, 115734590088779002, 386099688786359222, 944148925382195818, 1106383944825026754, 21, 21, 5311806054117170, 1209439091368654762, 7454238878922410, 7717992376718586] ++ tail) = some tail from by
      intro tail
      rfl) suffix1093
  | decide +kernel

theorem ok_root_3_3_4_b23_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_1.l.l.v).add T3_3.r.l.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_6.r.l T2_1.l.l T3_3.r.l T4_3.r.l T5_4.r.r suffix1093 = some suffix1117 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_1.l.l.v).add T3_3.r.l.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_6.r.l T2_1.l.l T3_3.r.l T4_3.r.l T5_4.r.r ([0, 1480542941393557682, 5, 692857982395438874, 1534471701813712874, 1615474862686467698, 269731114497479978, 638806042616001618, 1151837197171382714, 1124643895339121010, 1327217926616381330, 8363770656757442, 233499565435647338, 5, 9, 1669008494788867466, 5, 827381559748195206, 1052517273064960838, 5, 1407746819760322154, 5, 467075928845972570, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1117
  | decide +kernel

theorem ok_root_3_3_4_b23_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_1.l.l.v).add T3_3.r.l.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_6.r.l T2_1.l.l T3_3.r.l T4_3.r.r T5_4.r.l suffix1117 = some suffix1118 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_1.l.l.v).add T3_3.r.l.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_6.r.l T2_1.l.l T3_3.r.l T4_3.r.r T5_4.r.l ([7603575297837170] ++ tail) = some tail from by
      intro tail
      rfl) suffix1118
  | decide +kernel

theorem ok_root_3_3_4_b23_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_1.l.l.v).add T3_3.r.l.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_6.r.l T2_1.l.l T3_3.r.l T4_3.r.r T5_4.r.r suffix1118 = some suffix1119 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_1.l.l.v).add T3_3.r.l.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_6.r.l T2_1.l.l T3_3.r.l T4_3.r.r T5_4.r.r ([7840751957579130] ++ tail) = some tail from by
      intro tail
      rfl) suffix1119
  | decide +kernel


end MUB6Joint.Seed0Native.Slab06_01
