import MUB6Joint.FirstArithmetic.Parts.Slab11_03.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab11_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_11.v).add T2_3.v).add v.v) T1_11 T2_3 v L4 L5

noncomputable def run_root_0 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_11.v).add T2_3.v).add T3_0.v).add v.v) T1_11 T2_3 T3_0 v L5

theorem ok_root_0_0 : run_root_0 T4_0 suffix0 = some suffix0 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix0
  | decide +kernel

theorem ok_root_0_1 : run_root_0 T4_1 suffix0 = some suffix0 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix0
  | decide +kernel

theorem ok_root_0_2 : run_root_0 T4_2 suffix0 = some suffix0 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix0
  | decide +kernel

theorem ok_root_0_3 : run_root_0 T4_3 suffix0 = some suffix0 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix0
  | decide +kernel

theorem ok_root_0_4 : run_root_0 T4_4 suffix0 = some suffix10 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_4 ([0, 13, 0, 3492937342008666434, 3461429736769603914, 3609969359610505466, 4266386977302543470, 3817152534496200914, 3871230914187077898, 4042544530353596794] ++ tail) = some tail from by
      intro tail
      rfl) suffix10
  | decide +kernel

noncomputable def run_root_0_5 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_11.v).add T2_3.v).add T3_0.v).add T4_5.v).add v.v) T1_11 T2_3 T3_0 T4_5 v

theorem ok_root_0_5_0 : run_root_0_5 T5_0 suffix10 = some suffix10 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_5 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10
  | decide +kernel

theorem ok_root_0_5_1 : run_root_0_5 T5_1 suffix10 = some suffix10 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_5 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10
  | decide +kernel

theorem ok_root_0_5_2 : run_root_0_5 T5_2 suffix10 = some suffix10 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_5 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10
  | decide +kernel

theorem ok_root_0_5_3 : run_root_0_5 T5_3 suffix10 = some suffix10 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_5 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10
  | decide +kernel

theorem ok_root_0_5_4 : run_root_0_5 T5_4 suffix10 = some suffix19 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_5 T5_4 ([0, 3574072504530869106, 322871481212084126, 2064307405017960446, 3407070493088422802, 2677134899124407582, 1051064203097972734, 4546454199429491074, 3915291854844730686] ++ tail) = some tail from by
      intro tail
      rfl) suffix19
  | decide +kernel

theorem ok_root_0_5_5_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_0.l.v).add T4_5.l.v).add T5_5.l.v) T1_11.l T2_3.l T3_0.l T4_5.l T5_5.l suffix20 = some suffix31 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_0.l.v).add T4_5.l.v).add T5_5.l.v) T1_11.l T2_3.l T3_0.l T4_5.l T5_5.l ([0, 3818089317873482666, 13, 13, 3452941507396066114, 4087878685650102690, 13, 13, 2912447979251231790, 3664478747749763746, 4123889889929546490] ++ tail) = some tail from by
      intro tail
      rfl) suffix31
  | decide +kernel

theorem ok_root_0_5_5_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_0.l.v).add T4_5.l.v).add T5_5.r.v) T1_11.l T2_3.l T3_0.l T4_5.l T5_5.r suffix31 = some suffix36 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_0.l.v).add T4_5.l.v).add T5_5.r.v) T1_11.l T2_3.l T3_0.l T4_5.l T5_5.r ([0, 21, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix36
  | decide +kernel

theorem ok_root_0_5_5_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_0.l.v).add T4_5.r.v).add T5_5.l.v) T1_11.l T2_3.l T3_0.l T4_5.r T5_5.l suffix36 = some suffix43 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_0.l.v).add T4_5.r.v).add T5_5.l.v) T1_11.l T2_3.l T3_0.l T4_5.r T5_5.l ([0, 3755400507854691058, 4376492284812728410, 2570680664407940318, 4349777957213002394, 3462210059268790242, 4610626619369855714] ++ tail) = some tail from by
      intro tail
      rfl) suffix43
  | decide +kernel

theorem ok_root_0_5_5_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_0.l.v).add T4_5.r.v).add T5_5.r.v) T1_11.l T2_3.l T3_0.l T4_5.r T5_5.r suffix43 = some suffix48 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_0.l.v).add T4_5.r.v).add T5_5.r.v) T1_11.l T2_3.l T3_0.l T4_5.r T5_5.r ([0, 21, 4610574074338445138, 21, 4610795260992656490] ++ tail) = some tail from by
      intro tail
      rfl) suffix48
  | decide +kernel

theorem ok_root_0_5_5_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_0.r.v).add T4_5.l.v).add T5_5.l.v) T1_11.l T2_3.l T3_0.r T4_5.l T5_5.l suffix48 = some suffix52 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_0.r.v).add T4_5.l.v).add T5_5.l.v) T1_11.l T2_3.l T3_0.r T4_5.l T5_5.l ([0, 2426015238803950998, 3425735190521908194, 3389618431646191158] ++ tail) = some tail from by
      intro tail
      rfl) suffix52
  | decide +kernel

theorem ok_root_0_5_5_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_0.r.v).add T4_5.l.v).add T5_5.r.v) T1_11.l T2_3.l T3_0.r T4_5.l T5_5.r suffix52 = some suffix53 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_0.r.v).add T4_5.l.v).add T5_5.r.v) T1_11.l T2_3.l T3_0.r T4_5.l T5_5.r ([4159945074108738306] ++ tail) = some tail from by
      intro tail
      rfl) suffix53
  | decide +kernel

theorem ok_root_0_5_5_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_0.r.v).add T4_5.r.v).add T5_5.l.v) T1_11.l T2_3.l T3_0.r T4_5.r T5_5.l suffix53 = some suffix141 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_0.r.v).add T4_5.r.v).add T5_5.l.v) T1_11.l T2_3.l T3_0.r T4_5.r T5_5.l ([0, 3548710024559730110, 2544075306105314406, 1634063737080242174, 0, 2652616208968638278, 4323434094429715590, 2211097492664097974, 3728977751814904394, 2490213977603932158, 3917556283344186526, 2013106062684634774, 3737958493534501778, 2634020847841263414, 4466915526107802646, 2157009844551294358, 4386502764742851066, 2471583414937202686, 4331508469772070190, 1913841521912922110, 4233037230556126098, 3021699851265515390, 4611347450539547798, 2562333896536497478, 4350474036300667578, 2868260855912292350, 4277650292810943726, 2463465462663495582, 4188018959612304322, 1426618332831816830, 0, 5, 5, 3238068685042096506, 5, 1913491126183008914, 3530547523192100666, 5, 1643398147621264462, 3701912929457674418, 5, 3030507957302335106, 5, 5, 3809919975171299762, 5, 1043534453706682366, 0, 1841890111592390654, 3426603386396535722, 2345100261386276862, 3943737579347782934, 1814190781356703742, 3763994654003407842, 9, 1777726813646483454, 3461756817541860298, 2345958558786977790, 3818169868236352474, 251275973389983718, 0, 1553572651182595438, 3229026369564564122, 5, 2805565478435559594, 1292531109673844582, 3030243497716120250, 1283225367825357934, 2832657654726384034, 1301274014680882846, 3584467477750913562, 1328032528870677322, 3093708052537284482, 1134359413168463870, 3273033068336917130, 999357836901227782, 3093514658112731314, 1976796306084994566, 3719548915084130978, 5, 3345838923489220770, 1841741119000526846, 3462280872270588610, 1706396383591799998, 3363659884758661498, 4610714527875710246, 5, 3844722275458751550] ++ tail) = some tail from by
      intro tail
      rfl) suffix141
  | decide +kernel

theorem ok_root_0_5_5_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_0.r.v).add T4_5.r.v).add T5_5.r.v) T1_11.l T2_3.l T3_0.r T4_5.r T5_5.r suffix141 = some suffix150 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_0.r.v).add T4_5.r.v).add T5_5.r.v) T1_11.l T2_3.l T3_0.r T4_5.r T5_5.r ([0, 4610508300249229506, 21, 4610690239357998458, 21, 3898403911775619466, 3835416318003668786, 9, 4096528150389000354] ++ tail) = some tail from by
      intro tail
      rfl) suffix150
  | decide +kernel

theorem ok_root_0_5_5_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_0.l.v).add T4_5.l.v).add T5_5.l.v) T1_11.l T2_3.r T3_0.l T4_5.l T5_5.l suffix150 = some suffix182 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_0.l.v).add T4_5.l.v).add T5_5.l.v) T1_11.l T2_3.r T3_0.l T4_5.l T5_5.l ([0, 13, 13, 3425480105132190362, 4096446080447088866, 13, 13, 2984039380518783866, 3682044545750346226, 13, 13, 3510503140461406730, 4267019916543821850, 13, 13, 13, 3825649560632527202, 13, 13, 3817460398220475090, 4375853975045564762, 13, 3389512880294824818, 3952418852831865386, 13, 13, 3709048551856409138, 4330474931312150690, 13, 13, 13, 3925071799810673050] ++ tail) = some tail from by
      intro tail
      rfl) suffix182
  | decide +kernel

theorem ok_root_0_5_5_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_0.l.v).add T4_5.l.v).add T5_5.r.v) T1_11.l T2_3.r T3_0.l T4_5.l T5_5.r suffix182 = some suffix210 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_0.l.v).add T4_5.l.v).add T5_5.r.v) T1_11.l T2_3.r T3_0.l T4_5.l T5_5.r ([0, 21, 21, 21, 21, 13, 4186509276247820426, 21, 13, 21, 4609328947063227962, 21, 13, 4339112694342035426, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 13, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix210
  | decide +kernel

theorem ok_root_0_5_5_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_0.l.v).add T4_5.r.v).add T5_5.l.v) T1_11.l T2_3.r T3_0.l T4_5.r T5_5.l suffix210 = some suffix333 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_0.l.v).add T4_5.r.v).add T5_5.l.v) T1_11.l T2_3.r T3_0.l T4_5.r T5_5.l ([0, 3475336747544484386, 4610094353770641138, 4285942000873641122, 2813245643064556670, 0, 3192475998667070558, 21, 2606798697652033778, 4610988594818135122, 2840645471633960246, 4610375491987777930, 2591, 2591, 3245353712374328042, 4609602037835703890, 2921491862831241098, 4609849552790454990, 3829867288472570674, 4609399143346210898, 2591, 2591, 3372919282282273958, 21, 5, 3138336045369310646, 21, 2751194793181715370, 21, 3444211384752651242, 21, 3020962462733179146, 21, 3110509605471726758, 21, 3057122269114407922, 21, 2389891296492788234, 0, 5, 2147361802588002418, 4052569496953557902, 5, 2516160431454688530, 4258833884684759046, 2308968039577556690, 4609991175100346518, 2182903318911653058, 3772454414917816326, 5, 5, 2588503245097801834, 4610566992246854510, 5, 3996839124727626018, 4609206206250337706, 4609304058695193286, 3217487690313411378, 0, 3415197473082108258, 4608634631232111890, 3226223744482567490, 4608750161833664902, 13, 13, 2591, 2591, 13, 13, 4607760773495226494, 13, 13, 3242597151920514714, 4607487518918566542, 3492735032355039914, 21, 3628195939446953834, 21, 13, 4609188080071870570, 3510740635395758834, 4609413193889682698, 13, 21, 3833716812320851234, 21, 13, 13, 3869194638050920610, 4608327279052285010, 3010288285080885490, 0, 2929409970678370750, 4068662250701275142, 2712875878736278610, 4473616489149882374, 2578226665436123342, 3744482607372853254, 3071866468156023534, 4319618882192498694, 3020246810187797666, 21, 3038111082620130938, 4609427881466200598, 2731972986071421986, 4231346398849396742, 3554873585410036046, 4392578255943237638, 3491351817966666734, 4608407577978446094, 3388179560985423886, 4113381819437113350, 4610138582924245034, 3628555513383361710, 4610120535161616834, 4366892289658722266, 4285650093886937570, 4609672347237906186, 4609682066932872482, 3645883808199015258, 4609504748814756002, 3537745839134874050, 4609409190271268474] ++ tail) = some tail from by
      intro tail
      rfl) suffix333
  | decide +kernel

theorem ok_root_0_5_5_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_0.l.v).add T4_5.r.v).add T5_5.r.v) T1_11.l T2_3.r T3_0.l T4_5.r T5_5.r suffix333 = some suffix418 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_0.l.v).add T4_5.r.v).add T5_5.r.v) T1_11.l T2_3.r T3_0.l T4_5.r T5_5.r ([0, 21, 21, 0, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 4609937539297559310, 21, 4609294669063128006, 21, 0, 21, 21, 21, 1, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 4609040415454913078, 1, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix418
  | decide +kernel

theorem ok_root_0_5_5_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_0.r.v).add T4_5.l.v).add T5_5.l.v) T1_11.l T2_3.r T3_0.r T4_5.l T5_5.l suffix418 = some suffix433 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_0.r.v).add T4_5.l.v).add T5_5.l.v) T1_11.l T2_3.r T3_0.r T4_5.l T5_5.l ([0, 13, 13, 3461236222354115322, 2236028425651555934, 3406902755278171262, 13, 13, 13, 13, 13, 13, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix433
  | decide +kernel

theorem ok_root_0_5_5_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_0.r.v).add T4_5.l.v).add T5_5.r.v) T1_11.l T2_3.r T3_0.r T4_5.l T5_5.r suffix433 = some suffix444 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_0.r.v).add T4_5.l.v).add T5_5.r.v) T1_11.l T2_3.r T3_0.r T4_5.l T5_5.r ([0, 4042270942517635490, 21, 4276194239574739698, 13, 21, 13, 4213592446101236234, 13, 21, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix444
  | decide +kernel

theorem ok_root_0_5_5_b14_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_0.r.l.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_11.l.l T2_3.r.l T3_0.r.l T4_5.r.l T5_5.l.l suffix445 = some suffix473 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_0.r.l.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_11.l.l T2_3.r.l T3_0.r.l T4_5.r.l T5_5.l.l ([0, 268853252480667646, 1106531114984583166, 7803409475010358, 422420040101773310, 1088235327213572094, 7601013327417190, 485087795963936766, 13, 13, 7345845377756966, 385612462945107966, 13, 13, 7169820320952182, 511379017771184126, 1480694912923893758, 936182215073685502, 1, 1, 944802377428000766, 13, 13, 88823883109187582, 899541780767768574, 13, 160635117655617534, 953215540108824574] ++ tail) = some tail from by
      intro tail
      rfl) suffix473
  | decide +kernel

theorem ok_root_0_5_5_b14_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_0.r.l.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_11.l.l T2_3.r.l T3_0.r.l T4_5.r.l T5_5.l.r suffix473 = some suffix506 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_0.r.l.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_11.l.l T2_3.r.l T3_0.r.l T4_5.r.l T5_5.l.r ([0, 2591, 4312829967246306018, 2591, 2583, 2497738580862848670, 4141411706186632170, 2719, 2583, 2591, 4284928760679598554, 2591, 2591, 2578046910542024078, 4086559270650129130, 2591, 2591, 2930801026444504630, 4457420143975869338, 2688354847266184814, 4611022777335151066, 2813439155119918790, 4313041072874843246, 2525925961288400894, 4610785050434423666, 2921076945986522422, 4348559697232718506, 2591, 2591, 13, 13, 2719, 2719] ++ tail) = some tail from by
      intro tail
      rfl) suffix506
  | decide +kernel

theorem ok_root_0_5_5_b14_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_0.r.l.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_11.l.l T2_3.r.l T3_0.r.l T4_5.r.r T5_5.l.l suffix506 = some suffix523 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_0.r.l.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_11.l.l T2_3.r.l T3_0.r.l T4_5.r.r T5_5.l.l ([0, 386480230509845886, 7698302909570606, 8063254912024366, 197267997419642030, 7478409501097406, 70660668805840358, 359006347372534506, 7293536820063782, 7284552050163446, 7443542839164182, 7549379733118102, 584796625487011622, 701547168703454702, 7654030537596702, 332124086576865278, 548319846647995630] ++ tail) = some tail from by
      intro tail
      rfl) suffix523
  | decide +kernel

theorem ok_root_0_5_5_b14_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_0.r.l.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_11.l.l T2_3.r.l T3_0.r.l T4_5.r.r T5_5.l.r suffix523 = some suffix555 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_0.r.l.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_11.l.l T2_3.r.l T3_0.r.l T4_5.r.r T5_5.l.r ([0, 2583, 2583, 1814043177573685226, 3476012704928371494, 2583, 2583, 2583, 2583, 2591, 2583, 1903627219536713242, 4024541653221576710, 2595, 2583, 2599, 2583, 2300668495018334922, 4232941638491576090, 5, 2129628182507166926, 4611358106520230098, 5, 3683301041492727346, 2719, 2719, 2282166704140195770, 4295315898798969406, 2719, 2719, 2719, 2719] ++ tail) = some tail from by
      intro tail
      rfl) suffix555
  | decide +kernel

theorem ok_root_0_5_5_b14_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_0.r.r.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_11.l.l T2_3.r.l T3_0.r.r T4_5.r.l T5_5.l.l suffix555 = some suffix565 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_0.r.r.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_11.l.l T2_3.r.l T3_0.r.r T4_5.r.l T5_5.l.l ([0, 1, 520800002123313150, 547549032455229438, 1132435548764622846, 6976271814315950, 574156810703663102, 627936252051697662, 944490167472803838, 979946926715162622] ++ tail) = some tail from by
      intro tail
      rfl) suffix565
  | decide +kernel

theorem ok_root_0_5_5_b14_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_0.r.r.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_11.l.l T2_3.r.l T3_0.r.r T4_5.r.l T5_5.l.r suffix565 = some suffix595 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_0.r.r.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_11.l.l T2_3.r.l T3_0.r.r T4_5.r.l T5_5.l.r ([0, 2398395506027114366, 4141130230807653606, 2719, 2579, 2344044618739929086, 4086770624644586870, 2603, 3933860185359625238, 2496735826452098630, 4041250595220421586, 2595, 2595, 2460372777646972726, 4148958753833188550, 2036937947934937086, 4608014066453756930, 2741152862403694478, 4339825175716785494, 2390290412793384958, 4286064288362900494, 2335838447746011134, 3916329696519900146, 2749473966864559718, 4158942319504813118, 2719, 2719, 4302749643855494438, 2479064775622143998, 4536946195845467206] ++ tail) = some tail from by
      intro tail
      rfl) suffix595
  | decide +kernel

theorem ok_root_0_5_5_b14_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_0.r.r.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_11.l.l T2_3.r.l T3_0.r.r T4_5.r.r T5_5.l.l suffix595 = some suffix626 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_0.r.r.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_11.l.l T2_3.r.l T3_0.r.r T4_5.r.r T5_5.l.l ([0, 7522312229252710, 7733315298361246, 7654640171392390, 7923152894377398, 7346373088513670, 7425460410626030, 7487454182395326, 7637202356641318, 7117528959880822, 6967780772646814, 7267500619246966, 7232513966357862, 6941581229199022, 42679918183182334, 7091509938908606, 6933343498317326, 7856434839224158, 440452618582876158, 5, 503164406491578366, 5, 8186872060780526, 7451625800064870, 448804225830191102, 7575260745104982, 7830493546454846, 1, 538533213418852350, 7381677870374558, 7452158199390182] ++ tail) = some tail from by
      intro tail
      rfl) suffix626
  | decide +kernel

theorem ok_root_0_5_5_b14_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_0.r.r.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_11.l.l T2_3.r.l T3_0.r.r T4_5.r.r T5_5.l.r suffix626 = some suffix659 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_0.r.r.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_11.l.l T2_3.r.l T3_0.r.r T4_5.r.r T5_5.l.r ([0, 2719, 2579, 2599, 2583, 2603, 2579, 2587, 2587, 2595, 2595, 2599, 2599, 2603, 2603, 2607, 2607, 1931575085303340982, 4259479175239170586, 1814192349622836098, 3989642692660303682, 1894983449614983166, 3844563206774737546, 1607053214727806342, 3817978063586285690, 2719, 2719, 2719, 2719, 2719, 2719, 2723, 2719] ++ tail) = some tail from by
      intro tail
      rfl) suffix659
  | decide +kernel

theorem ok_root_0_5_5_b14_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.r.v).add T3_0.r.l.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_11.l.l T2_3.r.r T3_0.r.l T4_5.r.l T5_5.l.l suffix659 = some suffix688 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.r.v).add T3_0.r.l.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_11.l.l T2_3.r.r T3_0.r.l T4_5.r.l T5_5.l.l ([0, 13, 13, 6791520021040942, 735881674811403926, 17, 13, 6615452014555046, 591493507095506942, 13, 1207884604818902222, 17, 17, 17, 13, 13, 88304716329594878, 925744998779047934, 13, 13, 205187131479863294, 1015526745649573886, 13, 13, 13, 1181420974845546214, 13, 17, 1208257734070472590] ++ tail) = some tail from by
      intro tail
      rfl) suffix688
  | decide +kernel

theorem ok_root_0_5_5_b14_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.r.v).add T3_0.r.l.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_11.l.l T2_3.r.r T3_0.r.l T4_5.r.l T5_5.l.r suffix688 = some suffix721 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.r.v).add T3_0.r.l.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_11.l.l T2_3.r.r T3_0.r.l T4_5.r.l T5_5.l.r ([0, 13, 13, 2591, 2591, 13, 13, 2591, 2591, 13, 13, 2999402359298210066, 4598180754100737154, 13, 13, 2810251028550916778, 4291935794504472202, 13, 13, 2591, 2591, 13, 13, 2719, 2591, 13, 13, 3315401399464364778, 4608079795910251858, 13, 13, 3063138247273974822, 4607785515728746434] ++ tail) = some tail from by
      intro tail
      rfl) suffix721
  | decide +kernel

theorem ok_root_0_5_5_b14_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.r.v).add T3_0.r.l.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_11.l.l T2_3.r.r T3_0.r.l T4_5.r.r T5_5.l.l suffix721 = some suffix743 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.r.v).add T3_0.r.l.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_11.l.l T2_3.r.r T3_0.r.l T4_5.r.r T5_5.l.l ([0, 646065881357626370, 646339479363811746, 6774421588422190, 393582466471292350, 6933283830050030, 384866500358429514, 978131286438906882, 996384055632857506, 7363777050377886, 601715636741471750, 764004678114482922, 7161269225287470, 349196973008297982, 7293803342511582, 331430046269127966, 1132067338142927878, 1181810266385226074, 51546170259328814, 942581468467244510, 96697198641745294, 987829640419797786] ++ tail) = some tail from by
      intro tail
      rfl) suffix743
  | decide +kernel

theorem ok_root_0_5_5_b14_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.r.v).add T3_0.r.l.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_11.l.l T2_3.r.r T3_0.r.l T4_5.r.r T5_5.l.r suffix743 = some suffix776 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.r.v).add T3_0.r.l.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_11.l.l T2_3.r.r T3_0.r.l T4_5.r.r T5_5.l.r ([0, 2591, 2591, 2325620027938140926, 3969337055906504710, 2595, 2591, 2727, 2727, 2918338876330714458, 4607259542079627462, 2882680855348461966, 3968532063256387590, 2702165741568608186, 4309951254046675790, 2711174169535783918, 4283159419995045894, 2727, 2591, 2650714438356702578, 4609375968179449910, 2719, 2591, 2727, 2727, 2731, 2591, 3306555696095318582, 4464231452856164358, 2727, 2591, 2727, 2727] ++ tail) = some tail from by
      intro tail
      rfl) suffix776
  | decide +kernel

theorem ok_root_0_5_5_b14_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.r.v).add T3_0.r.r.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_11.l.l T2_3.r.r T3_0.r.r T4_5.r.l T5_5.l.l suffix776 = some suffix777 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.r.v).add T3_0.r.r.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_11.l.l T2_3.r.r T3_0.r.r T4_5.r.l T5_5.l.l ([2153393590928388094] ++ tail) = some tail from by
      intro tail
      rfl) suffix777
  | decide +kernel

theorem ok_root_0_5_5_b14_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.r.v).add T3_0.r.r.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_11.l.l T2_3.r.r T3_0.r.r T4_5.r.l T5_5.l.r suffix777 = some suffix807 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.r.v).add T3_0.r.r.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_11.l.l T2_3.r.r T3_0.r.r T4_5.r.l T5_5.l.r ([0, 13, 13, 2423433586090860030, 4607354300668877090, 17, 13, 2368941789516758830, 4354985827378387498, 17, 17, 17, 4030727007292274658, 17, 17, 13, 13, 2730632736215182934, 4608361427062848058, 13, 13, 2703210915916894038, 4607987661447600954, 13, 13, 2954858341894077710, 4607468684313205018, 17, 17, 4544136874397932042] ++ tail) = some tail from by
      intro tail
      rfl) suffix807
  | decide +kernel

theorem ok_root_0_5_5_b14_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.r.v).add T3_0.r.r.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_11.l.l T2_3.r.r T3_0.r.r T4_5.r.r T5_5.l.l suffix807 = some suffix840 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.r.v).add T3_0.r.r.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_11.l.l T2_3.r.r T3_0.r.r T4_5.r.r T5_5.l.l ([0, 6598387950038678, 132012777687355246, 6757207242018166, 114333605669727462, 17, 158739680280719358, 6572403288788438, 5895224695713286, 17, 17, 17, 815887969119472410, 17, 17, 17, 17, 6950042616541078, 528997892834627582, 7091329868750430, 6818702960451366, 6730092945952742, 654790887521210366, 6871341535088326, 42425158330380286, 17, 743996104984629182, 6396284287438462, 780259128044506326, 17, 17, 17, 572543548853866142] ++ tail) = some tail from by
      intro tail
      rfl) suffix840
  | decide +kernel

theorem ok_root_0_5_5_b14_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.r.v).add T3_0.r.r.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_11.l.l T2_3.r.r T3_0.r.r T4_5.r.r T5_5.l.r suffix840 = some suffix873 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.r.v).add T3_0.r.r.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_11.l.l T2_3.r.r T3_0.r.r T4_5.r.r T5_5.l.r ([0, 2595, 2595, 2607, 2595, 2607, 2595, 2607, 2595, 2558050415659784498, 4021720714417943866, 2540037013825586762, 4147822474789212654, 17, 3814555114135869066, 2458972056909178818, 3895620706392871910, 2719, 2719, 2723, 2719, 2723, 2719, 2607, 2607, 2727, 2727, 2727, 2727, 3985690297588165994, 4490094714115594066, 2607, 2607] ++ tail) = some tail from by
      intro tail
      rfl) suffix873
  | decide +kernel

theorem ok_root_0_5_5_b14_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.l.v).add T3_0.r.l.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_11.l.r T2_3.r.l T3_0.r.l T4_5.r.l T5_5.l.l suffix873 = some suffix874 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.l.v).add T3_0.r.l.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_11.l.r T2_3.r.l T3_0.r.l T4_5.r.l T5_5.l.l ([3047380046320287366] ++ tail) = some tail from by
      intro tail
      rfl) suffix874
  | decide +kernel

theorem ok_root_0_5_5_b14_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.l.v).add T3_0.r.l.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_11.l.r T2_3.r.l T3_0.r.l T4_5.r.l T5_5.l.r suffix874 = some suffix875 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.l.v).add T3_0.r.l.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_11.l.r T2_3.r.l T3_0.r.l T4_5.r.l T5_5.l.r ([4591947591676103610] ++ tail) = some tail from by
      intro tail
      rfl) suffix875
  | decide +kernel

theorem ok_root_0_5_5_b14_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.l.v).add T3_0.r.l.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_11.l.r T2_3.r.l T3_0.r.l T4_5.r.r T5_5.l.l suffix875 = some suffix876 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.l.v).add T3_0.r.l.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_11.l.r T2_3.r.l T3_0.r.l T4_5.r.r T5_5.l.l ([2632944921035676726] ++ tail) = some tail from by
      intro tail
      rfl) suffix876
  | decide +kernel

theorem ok_root_0_5_5_b14_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.l.v).add T3_0.r.l.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_11.l.r T2_3.r.l T3_0.r.l T4_5.r.r T5_5.l.r suffix876 = some suffix892 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.l.v).add T3_0.r.l.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_11.l.r T2_3.r.l T3_0.r.l T4_5.r.r T5_5.l.r ([0, 5, 5, 4566453922650135010, 5, 2786933774389091066, 21, 5, 2778014071931280734, 4610544133303236762, 5, 4529748840877659586, 5, 5, 21, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix892
  | decide +kernel

theorem ok_root_0_5_5_b14_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.l.v).add T3_0.r.r.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_11.l.r T2_3.r.l T3_0.r.r T4_5.r.l T5_5.l.l suffix892 = some suffix893 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.l.v).add T3_0.r.r.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_11.l.r T2_3.r.l T3_0.r.r T4_5.r.l T5_5.l.l ([2515542285741027326] ++ tail) = some tail from by
      intro tail
      rfl) suffix893
  | decide +kernel

theorem ok_root_0_5_5_b14_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.l.v).add T3_0.r.r.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_11.l.r T2_3.r.l T3_0.r.r T4_5.r.l T5_5.l.r suffix893 = some suffix894 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.l.v).add T3_0.r.r.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_11.l.r T2_3.r.l T3_0.r.r T4_5.r.l T5_5.l.r ([4609531255511862790] ++ tail) = some tail from by
      intro tail
      rfl) suffix894
  | decide +kernel

theorem ok_root_0_5_5_b14_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.l.v).add T3_0.r.r.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_11.l.r T2_3.r.l T3_0.r.r T4_5.r.r T5_5.l.l suffix894 = some suffix895 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.l.v).add T3_0.r.r.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_11.l.r T2_3.r.l T3_0.r.r T4_5.r.r T5_5.l.l ([2119262090496581470] ++ tail) = some tail from by
      intro tail
      rfl) suffix895
  | decide +kernel

theorem ok_root_0_5_5_b14_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.l.v).add T3_0.r.r.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_11.l.r T2_3.r.l T3_0.r.r T4_5.r.r T5_5.l.r suffix895 = some suffix920 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.l.v).add T3_0.r.r.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_11.l.r T2_3.r.l T3_0.r.r T4_5.r.r T5_5.l.r ([0, 2535163022427561646, 4205603028168571538, 5, 4043729507792722066, 2516937517186785278, 3880838217088666298, 2264675327991094542, 3899183276539615562, 2768883344669401086, 4610227370447882714, 2453483276430482354, 4610527640359999258, 2687216207640141822, 4375635698177026682, 2471427245504208422, 4483987011405908034, 3264710354680160126, 4610627532374391410, 5, 4610848431282591842, 3228233033841213438, 4285941920449399466, 2976094148756512094, 4385241822030305562] ++ tail) = some tail from by
      intro tail
      rfl) suffix920
  | decide +kernel

theorem ok_root_0_5_5_b14_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.r.v).add T3_0.r.l.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_11.l.r T2_3.r.r T3_0.r.l T4_5.r.l T5_5.l.l suffix920 = some suffix921 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.r.v).add T3_0.r.l.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_11.l.r T2_3.r.r T3_0.r.l T4_5.r.l T5_5.l.l ([3244746781771492550] ++ tail) = some tail from by
      intro tail
      rfl) suffix921
  | decide +kernel

theorem ok_root_0_5_5_b14_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.r.v).add T3_0.r.l.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_11.l.r T2_3.r.r T3_0.r.l T4_5.r.l T5_5.l.r suffix921 = some suffix954 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.r.v).add T3_0.r.l.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_11.l.r T2_3.r.r T3_0.r.l T4_5.r.l T5_5.l.r ([0, 13, 21, 3308544843815431454, 21, 13, 13, 2731, 4609461033116035562, 13, 13, 3424618087748332490, 21, 13, 13, 3208234199134014622, 4608642996922714346, 13, 21, 3574877345851088246, 21, 13, 21, 3380831135567482350, 21, 13, 21, 3565030120099327046, 21, 13, 13, 3371093860969991390, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix954
  | decide +kernel

theorem ok_root_0_5_5_b14_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.r.v).add T3_0.r.l.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_11.l.r T2_3.r.r T3_0.r.l T4_5.r.r T5_5.l.l suffix954 = some suffix971 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.r.v).add T3_0.r.l.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_11.l.r T2_3.r.r T3_0.r.l T4_5.r.r T5_5.l.l ([0, 1106725613110042206, 133692891087912958, 935324562135375870, 1007462424808267046, 115335462625337222, 1150855298916277830, 1272585731541310178, 178148130776190974, 1042416617294696446, 43155165666631406, 1015545820294241566, 1471776207451283454, 1615526341128494798, 556907810026938366, 1561130949474361342, 1570209698697715030] ++ tail) = some tail from by
      intro tail
      rfl) suffix971
  | decide +kernel

theorem ok_root_0_5_5_b14_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.r.v).add T3_0.r.l.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_11.l.r T2_3.r.r T3_0.r.l T4_5.r.r T5_5.l.r suffix971 = some suffix1003 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.r.v).add T3_0.r.l.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_11.l.r T2_3.r.r T3_0.r.l T4_5.r.r T5_5.l.r ([0, 2731, 21, 2849373777572140914, 21, 2731, 2731, 2727, 2727, 4608748286428469722, 21, 3627458746780751002, 21, 2731, 2731, 2727, 2727, 3372330944768777002, 21, 5, 3620098549636668934, 21, 5, 21, 4186905599310568210, 21, 3520207536957429538, 21, 4042306127542410566, 21, 3735504738783861138, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1003
  | decide +kernel

theorem ok_root_0_5_5_b14_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.r.v).add T3_0.r.r.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_11.l.r T2_3.r.r T3_0.r.r T4_5.r.l T5_5.l.l suffix1003 = some suffix1004 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.r.v).add T3_0.r.r.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_11.l.r T2_3.r.r T3_0.r.r T4_5.r.l T5_5.l.l ([2991999844628516582] ++ tail) = some tail from by
      intro tail
      rfl) suffix1004
  | decide +kernel

theorem ok_root_0_5_5_b14_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.r.v).add T3_0.r.r.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_11.l.r T2_3.r.r T3_0.r.r T4_5.r.l T5_5.l.r suffix1004 = some suffix1029 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.r.v).add T3_0.r.r.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_11.l.r T2_3.r.r T3_0.r.r T4_5.r.l T5_5.l.r ([0, 13, 13, 3010629968777506430, 4609170658657094394, 13, 3010278124755021654, 4608854084855679930, 13, 13, 3108908716509474126, 4608370171750439434, 13, 3108587658879626766, 4608066740611824346, 13, 3290460075648020094, 4609786410661194594, 4609513825948339194, 13, 13, 3289773980803861870, 4609126575272209074, 3289492505600970254, 4608853947659987802] ++ tail) = some tail from by
      intro tail
      rfl) suffix1029
  | decide +kernel

theorem ok_root_0_5_5_b14_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.r.v).add T3_0.r.r.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_11.l.r T2_3.r.r T3_0.r.r T4_5.r.r T5_5.l.l suffix1029 = some suffix1056 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.r.v).add T3_0.r.r.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_11.l.r T2_3.r.r T3_0.r.r T4_5.r.r T5_5.l.l ([0, 232516927288799230, 1025000712986193918, 7513379074244494, 520941345875967998, 1096724115342446590, 7258189163511798, 691611886827577342, 313009760038719486, 1163697164604002302, 6862245230174142, 771893614082801510, 17, 1253470175552892926, 96652676692209662, 879557680569937918, 1498397565543710718, 1354472314007199430, 1, 1273139085065945086, 655723050126413822, 1605779917332754430, 376649875263619070, 1326742146082070526, 1650481747702976510, 493435541955510270, 1443378330535370750] ++ tail) = some tail from by
      intro tail
      rfl) suffix1056
  | decide +kernel

theorem ok_root_0_5_5_b14_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.r.v).add T3_0.r.r.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_11.l.r T2_3.r.r T3_0.r.r T4_5.r.r T5_5.l.r suffix1056 = some suffix1089 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.r.v).add T3_0.r.r.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_11.l.r T2_3.r.r T3_0.r.r T4_5.r.r T5_5.l.r ([0, 2731, 2719, 2723, 2719, 2723, 2719, 2723, 2719, 2731, 2731, 2727, 2727, 3481559595408559910, 4404525680590331750, 2723, 2723, 3646772349103546366, 4609857685751974274, 3281938461392641002, 4609973031569221426, 3475046465235341310, 4609558661203733050, 3673575422903197430, 4609647549997320218, 2731, 2731, 2731, 21, 3744100981175086894, 4608810847780219226, 2731, 2731] ++ tail) = some tail from by
      intro tail
      rfl) suffix1089
  | decide +kernel

theorem ok_root_0_5_5_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_0.r.v).add T4_5.r.v).add T5_5.l.v) T1_11.l T2_3.r T3_0.r T4_5.r T5_5.l suffix444 = some suffix1089 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_11.l T2_3.r T3_0.r T4_5.r T5_5.l suffix445 = some suffix1089
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix873)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix659)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix555)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix506)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix473)
            · exact ok_root_0_5_5_b14_b0
            · exact ok_root_0_5_5_b14_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix523)
            · exact ok_root_0_5_5_b14_b2
            · exact ok_root_0_5_5_b14_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix595)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix565)
            · exact ok_root_0_5_5_b14_b4
            · exact ok_root_0_5_5_b14_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix626)
            · exact ok_root_0_5_5_b14_b6
            · exact ok_root_0_5_5_b14_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix776)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix721)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix688)
            · exact ok_root_0_5_5_b14_b8
            · exact ok_root_0_5_5_b14_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix743)
            · exact ok_root_0_5_5_b14_b10
            · exact ok_root_0_5_5_b14_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix807)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix777)
            · exact ok_root_0_5_5_b14_b12
            · exact ok_root_0_5_5_b14_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix840)
            · exact ok_root_0_5_5_b14_b14
            · exact ok_root_0_5_5_b14_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix920)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix892)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix875)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix874)
            · exact ok_root_0_5_5_b14_b16
            · exact ok_root_0_5_5_b14_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix876)
            · exact ok_root_0_5_5_b14_b18
            · exact ok_root_0_5_5_b14_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix894)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix893)
            · exact ok_root_0_5_5_b14_b20
            · exact ok_root_0_5_5_b14_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix895)
            · exact ok_root_0_5_5_b14_b22
            · exact ok_root_0_5_5_b14_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1003)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix954)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix921)
            · exact ok_root_0_5_5_b14_b24
            · exact ok_root_0_5_5_b14_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix971)
            · exact ok_root_0_5_5_b14_b26
            · exact ok_root_0_5_5_b14_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1029)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1004)
            · exact ok_root_0_5_5_b14_b28
            · exact ok_root_0_5_5_b14_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1056)
            · exact ok_root_0_5_5_b14_b30
            · exact ok_root_0_5_5_b14_b31

theorem ok_root_0_5_5_b15_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_0.r.l.v).add T4_5.r.l.v).add T5_5.r.l.v) T1_11.l.l T2_3.r.l T3_0.r.l T4_5.r.l T5_5.r.l suffix1090 = some suffix1123 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_0.r.l.v).add T4_5.r.l.v).add T5_5.r.l.v) T1_11.l.l T2_3.r.l T3_0.r.l T4_5.r.l T5_5.r.l ([0, 21, 21, 21, 21, 4609628519048775834, 21, 4609778821462451874, 21, 21, 21, 4609286318271644874, 21, 13, 21, 4609092657940702682, 21, 21, 21, 21, 21, 21, 9, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1123
  | decide +kernel

theorem ok_root_0_5_5_b15_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_0.r.l.v).add T4_5.r.l.v).add T5_5.r.r.v) T1_11.l.l T2_3.r.l T3_0.r.l T4_5.r.l T5_5.r.r suffix1123 = some suffix1124 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_0.r.l.v).add T4_5.r.l.v).add T5_5.r.r.v) T1_11.l.l T2_3.r.l T3_0.r.l T4_5.r.l T5_5.r.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1124
  | decide +kernel

theorem ok_root_0_5_5_b15_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_0.r.l.v).add T4_5.r.r.v).add T5_5.r.l.v) T1_11.l.l T2_3.r.l T3_0.r.l T4_5.r.r T5_5.r.l suffix1124 = some suffix1156 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_0.r.l.v).add T4_5.r.r.v).add T5_5.r.l.v) T1_11.l.l T2_3.r.l T3_0.r.l T4_5.r.r T5_5.r.l ([0, 4610210818290008854, 21, 4610537223078375478, 21, 4610017192230765626, 21, 4610343596993986918, 21, 4609445507081683510, 21, 4438520617957400582, 21, 4609243033452708702, 21, 4609463820679479446, 21, 21, 21, 21, 4610298512395404722, 21, 4610563237124920174, 21, 21, 21, 21, 21, 21, 21, 4609806636131295878, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1156
  | decide +kernel

theorem ok_root_0_5_5_b15_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_0.r.l.v).add T4_5.r.r.v).add T5_5.r.r.v) T1_11.l.l T2_3.r.l T3_0.r.l T4_5.r.r T5_5.r.r suffix1156 = some suffix1157 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_0.r.l.v).add T4_5.r.r.v).add T5_5.r.r.v) T1_11.l.l T2_3.r.l T3_0.r.l T4_5.r.r T5_5.r.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1157
  | decide +kernel

theorem ok_root_0_5_5_b15_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_0.r.r.v).add T4_5.r.l.v).add T5_5.r.l.v) T1_11.l.l T2_3.r.l T3_0.r.r T4_5.r.l T5_5.r.l suffix1157 = some suffix1181 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_0.r.r.v).add T4_5.r.l.v).add T5_5.r.l.v) T1_11.l.l T2_3.r.l T3_0.r.r T4_5.r.l T5_5.r.l ([0, 4609435064821705026, 9, 4609576528159180666, 4609532891308320242, 9, 4339140828487936034, 4608836793510598842, 4609022039635859218, 4608890313156511426, 4609057808173630826, 4608634620516661570, 4608661691720447866, 4608908343060239866, 9, 4537844355110709330, 9, 4609276572173461858, 9, 4609321244169947058, 21, 9, 4609119036816287818, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1181
  | decide +kernel

theorem ok_root_0_5_5_b15_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_0.r.r.v).add T4_5.r.l.v).add T5_5.r.r.v) T1_11.l.l T2_3.r.l T3_0.r.r T4_5.r.l T5_5.r.r suffix1181 = some suffix1182 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_0.r.r.v).add T4_5.r.l.v).add T5_5.r.r.v) T1_11.l.l T2_3.r.l T3_0.r.r T4_5.r.l T5_5.r.r ([4609383306078463578] ++ tail) = some tail from by
      intro tail
      rfl) suffix1182
  | decide +kernel

theorem ok_root_0_5_5_b15_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_0.r.r.v).add T4_5.r.r.v).add T5_5.r.l.v) T1_11.l.l T2_3.r.l T3_0.r.r T4_5.r.r T5_5.r.l suffix1182 = some suffix1214 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_0.r.r.v).add T4_5.r.r.v).add T5_5.r.l.v) T1_11.l.l T2_3.r.l T3_0.r.r T4_5.r.r T5_5.r.l ([0, 4609797263758255418, 4609656637964485682, 4610106050523718286, 4609841965895254598, 4348324645387462226, 4474390353661117706, 4402632522570032134, 4555622839656604462, 4609014265996199018, 4609137574381511582, 4609217443844497854, 4609278904675738022, 4608768009407685970, 4608988066301682762, 4608962339598213846, 4609120566134784630, 4583074595574900370, 21, 4610343291472553066, 21, 4249518012209588058, 4312780174649845154, 4438687407220442258, 4609427553283974586, 21, 4609586664767816582, 21, 4609207693589595770, 4609260650536453442, 4609357957415683178, 4609357931637719982] ++ tail) = some tail from by
      intro tail
      rfl) suffix1214
  | decide +kernel


end MUB6Joint.Seed0Native.Slab11_03
