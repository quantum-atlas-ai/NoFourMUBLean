import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell09_09
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay09_09
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_9.v).add T2_9.v).add v.v) T1_9 T2_9 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix23 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([782953577009117866, 7847066356840930, 1390605138367437178, 116104088210373010, 7469294664407282, 7276167441271098, 241083480759995306, 1124422170206181810, 7477107558373882, 7337336487201210, 538206552245914742, 3880343667253209706, 3916056792907389786, 4591938797033331242, 4258566871517739018, 3799447266859686178, 0, 4611559537162125518, 5, 3191892617679870210, 3864014699347580594, 2732880137680381810, 2255562138724604562] ++ tail) = some tail from by
      intro tail
      rfl) suffix23
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix23 = some suffix62 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([2417229781997426762, 900066232315672106, 7690004158473930, 0, 0, 2444738892910032586, 1273987743319323786, 8151360939144466, 0, 323630260227864490, 1219323218556507778, 7566412431083626, 7565863065753434, 0, 1957720043066550594, 13, 7776269427714762, 1813235419423009714, 817975086415903034, 2182143560665901594, 0, 1634503961190855494, 8739921950847790, 0, 0, 2613002839539563734, 0, 0, 0, 0, 4331984320057827334, 0, 0, 2742100722822705158, 2094170122413551966, 1391062535967536794, 2462376015528204738, 494673801162791858, 1750707641418640486] ++ tail) = some tail from by
      intro tail
      rfl) suffix62
  | decide +kernel

noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_9.v).add T2_9.v).add T3_2.v).add v.v) T1_9 T2_9 T3_2 v L5

theorem ok_root_2_0 : run_root_2 T4_0 suffix62 = some suffix70 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_0 ([8627148004553246, 0, 8028859268606234, 198157009816987858, 0, 8881693483306382, 1445653960391621918, 2669449495992867998] ++ tail) = some tail from by
      intro tail
      rfl) suffix70
  | decide +kernel

noncomputable def run_root_2_1 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_9.v).add T3_2.v).add T4_1.v).add v.v) T1_9 T2_9 T3_2 T4_1 v

theorem ok_root_2_1_0 : run_root_2_1 T5_0 suffix70 = some suffix70 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_1 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix70
  | decide +kernel

theorem ok_root_2_1_1 : run_root_2_1 T5_1 suffix70 = some suffix70 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_1 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix70
  | decide +kernel

theorem ok_root_2_1_2 : run_root_2_1 T5_2 suffix70 = some suffix70 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_1 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix70
  | decide +kernel

theorem ok_root_2_1_3 : run_root_2_1 T5_3 suffix70 = some suffix70 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_1 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix70
  | decide +kernel

theorem ok_root_2_1_4 : run_root_2_1 T5_4 suffix70 = some suffix71 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_1 T5_4 ([2732385282357876442] ++ tail) = some tail from by
      intro tail
      rfl) suffix71
  | decide +kernel

theorem ok_root_2_1_5 : run_root_2_1 T5_5 suffix71 = some suffix72 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_1 T5_5 ([2210746162988708166] ++ tail) = some tail from by
      intro tail
      rfl) suffix72
  | decide +kernel

theorem ok_root_2_1_6 : run_root_2_1 T5_6 suffix72 = some suffix73 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_1 T5_6 ([909144566131109894] ++ tail) = some tail from by
      intro tail
      rfl) suffix73
  | decide +kernel

theorem ok_root_2_1_7 : run_root_2_1 T5_7 suffix73 = some suffix140 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_1 T5_7 ([0, 18011515004924254, 0, 1481178509298607570, 2031119186883494814, 1044207604671762438, 1562366448443478358, 0, 2372558499905011718, 7993537869387058, 0, 8204248192924098, 8001492241323778, 8837695106165130, 8063837600953482, 8705239460500706, 21, 21, 21, 7532068933523258, 117090327557797978, 7874832657283306, 8204378225504750, 0, 268835900891329342, 449077677530280110, 773595498366881798, 1831075197708881926, 21, 7215444557304858, 7224043249636370, 556187977596793094, 459020178584237038, 7645868638992018, 259486473789633430, 27019941680877574, 0, 17, 837667006981649070, 1823955711595168014, 8126139099797810, 7897355533104594, 8592705810289414, 17, 8345594816215162, 180142353023432602, 1291589920631345158, 0, 1786752096502263814, 1, 2381130850741542918, 187676157754208526, 1299431629776318470, 1142509758901137414, 1229479174305706390, 2074972976716345350, 2112185272055853070, 8134223189660842, 719108928427782446, 423028613168755190, 1498319882271928326, 8397212861413474, 8362183536424082, 8519607199290938, 729580460370663138, 711460698701426806, 873695082530583206] ++ tail) = some tail from by
      intro tail
      rfl) suffix140
  | decide +kernel

theorem ok_root_2_1_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.l.v).add T3_2.l.v).add T4_1.l.v).add T5_8.l.v) T1_9.l T2_9.l T3_2.l T4_1.l T5_8.l suffix141 = some suffix145 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.l.v).add T3_2.l.v).add T4_1.l.v).add T5_8.l.v) T1_9.l T2_9.l T3_2.l T4_1.l T5_8.l ([0, 2642570651367376898, 3057297641111766770, 3538769384909719762] ++ tail) = some tail from by
      intro tail
      rfl) suffix145
  | decide +kernel

theorem ok_root_2_1_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.l.v).add T3_2.l.v).add T4_1.l.v).add T5_8.r.v) T1_9.l T2_9.l T3_2.l T4_1.l T5_8.r suffix145 = some suffix145 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.l.v).add T3_2.l.v).add T4_1.l.v).add T5_8.r.v) T1_9.l T2_9.l T3_2.l T4_1.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix145
  | decide +kernel

theorem ok_root_2_1_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.l.v).add T3_2.l.v).add T4_1.r.v).add T5_8.l.v) T1_9.l T2_9.l T3_2.l T4_1.r T5_8.l suffix145 = some suffix146 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.l.v).add T3_2.l.v).add T4_1.r.v).add T5_8.l.v) T1_9.l T2_9.l T3_2.l T4_1.r T5_8.l ([2350390830429770978] ++ tail) = some tail from by
      intro tail
      rfl) suffix146
  | decide +kernel

theorem ok_root_2_1_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.l.v).add T3_2.l.v).add T4_1.r.v).add T5_8.r.v) T1_9.l T2_9.l T3_2.l T4_1.r T5_8.r suffix146 = some suffix147 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.l.v).add T3_2.l.v).add T4_1.r.v).add T5_8.r.v) T1_9.l T2_9.l T3_2.l T4_1.r T5_8.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix147
  | decide +kernel

theorem ok_root_2_1_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.l.v).add T3_2.r.v).add T4_1.l.v).add T5_8.l.v) T1_9.l T2_9.l T3_2.r T4_1.l T5_8.l suffix147 = some suffix150 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.l.v).add T3_2.r.v).add T4_1.l.v).add T5_8.l.v) T1_9.l T2_9.l T3_2.r T4_1.l T5_8.l ([0, 3710935313398613266, 4043559571158628378] ++ tail) = some tail from by
      intro tail
      rfl) suffix150
  | decide +kernel

theorem ok_root_2_1_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.l.v).add T3_2.r.v).add T4_1.l.v).add T5_8.r.v) T1_9.l T2_9.l T3_2.r T4_1.l T5_8.r suffix150 = some suffix150 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.l.v).add T3_2.r.v).add T4_1.l.v).add T5_8.r.v) T1_9.l T2_9.l T3_2.r T4_1.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix150
  | decide +kernel

theorem ok_root_2_1_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.l.v).add T3_2.r.v).add T4_1.r.v).add T5_8.l.v) T1_9.l T2_9.l T3_2.r T4_1.r T5_8.l suffix150 = some suffix151 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.l.v).add T3_2.r.v).add T4_1.r.v).add T5_8.l.v) T1_9.l T2_9.l T3_2.r T4_1.r T5_8.l ([3291757501210624262] ++ tail) = some tail from by
      intro tail
      rfl) suffix151
  | decide +kernel

theorem ok_root_2_1_8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.l.v).add T3_2.r.v).add T4_1.r.v).add T5_8.r.v) T1_9.l T2_9.l T3_2.r T4_1.r T5_8.r suffix151 = some suffix152 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.l.v).add T3_2.r.v).add T4_1.r.v).add T5_8.r.v) T1_9.l T2_9.l T3_2.r T4_1.r T5_8.r ([3426069443457296082] ++ tail) = some tail from by
      intro tail
      rfl) suffix152
  | decide +kernel

theorem ok_root_2_1_8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.r.v).add T3_2.l.v).add T4_1.l.v).add T5_8.l.v) T1_9.l T2_9.r T3_2.l T4_1.l T5_8.l suffix152 = some suffix321 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.r.v).add T3_2.l.v).add T4_1.l.v).add T5_8.l.v) T1_9.l T2_9.r T3_2.l T4_1.l T5_8.l ([0, 495392296941210774, 2282959979441966486, 873166171240499418, 918294527357406162, 1193451090248837258, 2715666423531339190, 0, 1523, 1523, 1523, 3763786638725162954, 1523, 1523, 1523, 1523, 1523, 1523, 1523, 1523, 1523, 1523, 1523, 1523, 1523, 1523, 2049133515414334418, 1523, 1523, 1523, 0, 3944304456984247114, 4123916279189674194, 1523, 4313164220528744610, 4430143461630892378, 927737862941620646, 347, 347, 347, 347, 347, 347, 347, 4007275687047862834, 2958860716893707894, 3327460841457036122, 3818018949565283114, 1523, 3773686639826976198, 1523, 3953250083587881794, 21, 179885609813078014, 8005727543462498, 0, 1070598877455264586, 8480120118860954, 347, 347, 347, 21, 347, 347, 347, 347, 1283521604380307038, 3093150515548228750, 21, 1193300327179014142, 0, 1523, 269844454387953206, 1523, 1523, 21, 21, 1523, 8029372932762726, 1523, 21, 0, 1472674020214697926, 347, 1688592007613075278, 347, 95, 347, 347, 864117286471036494, 1661544038749581238, 347, 347, 1688653485775064830, 2598573407474679774, 891173999887945238, 1661579154402332494, 0, 1523, 1523, 1523, 347, 1523, 347, 1523, 347, 21, 347, 21, 347, 1523, 347, 1523, 347, 1523, 161898611841027614, 21, 13507146991974650, 1523, 1523, 1523, 1523, 21, 21, 21, 1523, 1523, 1523, 699, 0, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 1526716983982862102, 2877795983604621182, 117089406176447242, 347, 1523, 347, 347, 347, 179772410301001334, 347, 347, 347, 347, 347, 347, 347, 1418629773892569626, 2643063231661910786, 21, 378060482284269062, 1044832012916887286, 8441570486508202, 990787946361974134] ++ tail) = some tail from by
      intro tail
      rfl) suffix321
  | decide +kernel

theorem ok_root_2_1_8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.r.v).add T3_2.l.v).add T4_1.l.v).add T5_8.r.v) T1_9.l T2_9.r T3_2.l T4_1.l T5_8.r suffix321 = some suffix355 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.r.v).add T3_2.l.v).add T4_1.l.v).add T5_8.r.v) T1_9.l T2_9.r T3_2.l T4_1.l T5_8.r ([0, 3281637595772242626, 3619653858303417018, 1011529015805235198, 2724163801611157502, 0, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 3817469194413522126, 2606937677476728166] ++ tail) = some tail from by
      intro tail
      rfl) suffix355
  | decide +kernel

theorem ok_root_2_1_8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.r.v).add T3_2.l.v).add T4_1.r.v).add T5_8.l.v) T1_9.l T2_9.r T3_2.l T4_1.r T5_8.l suffix355 = some suffix517 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.r.v).add T3_2.l.v).add T4_1.r.v).add T5_8.l.v) T1_9.l T2_9.r T3_2.l T4_1.r T5_8.l ([0, 1660350526907282770, 2803983356920915898, 2209173955480367838, 3001728324547741162, 1049334701411816174, 0, 4285553285224523410, 4492789236844369442, 4546841228281051002, 4609416686352917486, 4006189371133076962, 347, 4005565175458087838, 9, 347, 347, 4185762014420345582, 347, 4168899498989320154, 3610435553034897466, 13, 3861995018195174786, 13, 1523, 4123845910428776682, 4096278955841537266, 4285482916446840514, 2686749244784791574, 3380162634759521306, 6994460684211802, 1200358842705037370, 582777571150656302, 2001305106094503282, 0, 6371286410269590, 44302299893859758, 699204144275124318, 1838702038019723590, 1523, 347, 1131699207589842950, 2127002817275228254, 21, 347, 21, 356715480381125070, 6389346109961506, 347, 194916043091603998, 347, 7057080153929402, 7618905211942610, 303546808494191342, 1163715629299814862, 1523, 1523, 519816347664773566, 1551183501158150262, 21, 6916600162105274, 21, 6151332587050090, 1523, 699, 6336376513336466, 699, 0, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 301226611890637102, 347, 2974434228808631306, 3834850275128510106, 347, 347, 872999089852634462, 347, 347, 347, 43435399400413302, 347, 347, 347, 347, 347, 1051345661150097478, 0, 9, 9, 3216811839050842558, 347, 2117454890227757526, 347, 347, 347, 2567806048281682182, 347, 3072977537541292798, 13, 3289211926665871950, 4077525952343253982, 3288965932414050782, 9, 1784452056995885662, 2919582660305544166, 2018709623543116166, 347, 2441898480704127334, 3144609014988849822, 1588618387551881154, 13, 1931283385094596242, 2840566307108178018, 2398984845967475718, 13, 7600978152437882, 1210122504806205962, 304310243519624642, 1785879570318120826, 8106727362508642, 0, 2057718425238703010, 13, 2651010503029368626, 13, 699, 3417418484820355898, 2930444785995097818, 3673389190778087498, 699, 1769655174493556214, 7152557998618434, 2407754550403680474, 699, 347, 699, 347, 2103176985229233422, 13, 13, 13, 699, 699, 699, 699, 709924601093682102, 2119392233230673426] ++ tail) = some tail from by
      intro tail
      rfl) suffix517
  | decide +kernel

theorem ok_root_2_1_8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.r.v).add T3_2.l.v).add T4_1.r.v).add T5_8.r.v) T1_9.l T2_9.r T3_2.l T4_1.r T5_8.r suffix517 = some suffix588 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.r.v).add T3_2.l.v).add T4_1.r.v).add T5_8.r.v) T1_9.l T2_9.r T3_2.l T4_1.r T5_8.r ([0, 13, 3619161277589661818, 3645813439803893434, 2839528369058187730, 3037158987526195106, 0, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 3780877447974517322, 0, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 3780437643701438554, 13, 13, 0, 13, 13, 13, 3228100174753696846, 13, 347, 347, 347, 347, 699, 699, 13, 2983916235649050642, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix588
  | decide +kernel

theorem ok_root_2_1_8_b12_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_9.l.l T2_9.r.l T3_2.r.l T4_1.l.l T5_8.l.l suffix589 = some suffix591 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_9.l.l T2_9.r.l T3_2.r.l T4_1.l.l T5_8.l.l ([0, 95] ++ tail) = some tail from by
      intro tail
      rfl) suffix591
  | decide +kernel

theorem ok_root_2_1_8_b12_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_9.l.l T2_9.r.l T3_2.r.l T4_1.l.l T5_8.l.r suffix591 = some suffix592 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_9.l.l T2_9.r.l T3_2.r.l T4_1.l.l T5_8.l.r ([3102976575256485070] ++ tail) = some tail from by
      intro tail
      rfl) suffix592
  | decide +kernel

theorem ok_root_2_1_8_b12_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_9.l.l T2_9.r.l T3_2.r.l T4_1.l.r T5_8.l.l suffix592 = some suffix609 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_9.l.l T2_9.r.l T3_2.r.l T4_1.l.r T5_8.l.l ([0, 1523, 1523, 1523, 1523, 1523, 1523, 1523, 1523, 95, 1523, 1523, 1523, 1523, 1523, 1523, 1523] ++ tail) = some tail from by
      intro tail
      rfl) suffix609
  | decide +kernel

theorem ok_root_2_1_8_b12_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_9.l.l T2_9.r.l T3_2.r.l T4_1.l.r T5_8.l.r suffix609 = some suffix634 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_9.l.l T2_9.r.l T3_2.r.l T4_1.l.r T5_8.l.r ([0, 1523, 1523, 4610375407630588218, 95, 1523, 95, 95, 95, 347, 95, 95, 95, 95, 95, 1523, 1523, 1523, 95, 1523, 1523, 95, 95, 95, 95] ++ tail) = some tail from by
      intro tail
      rfl) suffix634
  | decide +kernel

theorem ok_root_2_1_8_b12_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_9.l.l T2_9.r.l T3_2.r.r T4_1.l.l T5_8.l.l suffix634 = some suffix635 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_9.l.l T2_9.r.l T3_2.r.r T4_1.l.l T5_8.l.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix635
  | decide +kernel

theorem ok_root_2_1_8_b12_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_9.l.l T2_9.r.l T3_2.r.r T4_1.l.l T5_8.l.r suffix635 = some suffix636 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_9.l.l T2_9.r.l T3_2.r.r T4_1.l.l T5_8.l.r ([3467768647320091634] ++ tail) = some tail from by
      intro tail
      rfl) suffix636
  | decide +kernel

theorem ok_root_2_1_8_b12_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_9.l.l T2_9.r.l T3_2.r.r T4_1.l.r T5_8.l.l suffix636 = some suffix642 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_9.l.l T2_9.r.l T3_2.r.r T4_1.l.r T5_8.l.l ([0, 95, 1523, 95, 95, 1523] ++ tail) = some tail from by
      intro tail
      rfl) suffix642
  | decide +kernel

theorem ok_root_2_1_8_b12_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_9.l.l T2_9.r.l T3_2.r.r T4_1.l.r T5_8.l.r suffix642 = some suffix656 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_9.l.l T2_9.r.l T3_2.r.r T4_1.l.r T5_8.l.r ([0, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95] ++ tail) = some tail from by
      intro tail
      rfl) suffix656
  | decide +kernel

theorem ok_root_2_1_8_b12_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_9.l.l T2_9.r.r T3_2.r.l T4_1.l.l T5_8.l.l suffix656 = some suffix671 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_9.l.l T2_9.r.r T3_2.r.l T4_1.l.l T5_8.l.l ([0, 95, 1523, 95, 1523, 95, 404530668830756190, 1523, 95, 95, 1523, 95, 1523, 1523, 95] ++ tail) = some tail from by
      intro tail
      rfl) suffix671
  | decide +kernel

theorem ok_root_2_1_8_b12_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_9.l.l T2_9.r.r T3_2.r.l T4_1.l.l T5_8.l.r suffix671 = some suffix696 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_9.l.l T2_9.r.r T3_2.r.l T4_1.l.l T5_8.l.r ([0, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95] ++ tail) = some tail from by
      intro tail
      rfl) suffix696
  | decide +kernel

theorem ok_root_2_1_8_b12_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_9.l.l T2_9.r.r T3_2.r.l T4_1.l.r T5_8.l.l suffix696 = some suffix729 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_9.l.l T2_9.r.r T3_2.r.l T4_1.l.r T5_8.l.l ([0, 1523, 95, 1523, 347, 1523, 95, 1523, 95, 1523, 347, 1523, 347, 1523, 95, 1523, 95, 1523, 1523, 1523, 1523, 1523, 95, 1523, 1523, 1523, 1523, 1523, 699, 1523, 95, 1523, 699] ++ tail) = some tail from by
      intro tail
      rfl) suffix729
  | decide +kernel

theorem ok_root_2_1_8_b12_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_9.l.l T2_9.r.r T3_2.r.l T4_1.l.r T5_8.l.r suffix729 = some suffix762 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_9.l.l T2_9.r.r T3_2.r.l T4_1.l.r T5_8.l.r ([0, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 347, 95, 95, 95, 95, 95, 95, 95, 347, 95, 95, 95, 95, 95] ++ tail) = some tail from by
      intro tail
      rfl) suffix762
  | decide +kernel

theorem ok_root_2_1_8_b12_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_9.l.l T2_9.r.r T3_2.r.r T4_1.l.l T5_8.l.l suffix762 = some suffix767 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_9.l.l T2_9.r.r T3_2.r.r T4_1.l.l T5_8.l.l ([0, 95, 95, 95, 95] ++ tail) = some tail from by
      intro tail
      rfl) suffix767
  | decide +kernel

theorem ok_root_2_1_8_b12_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_9.l.l T2_9.r.r T3_2.r.r T4_1.l.l T5_8.l.r suffix767 = some suffix783 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_9.l.l T2_9.r.r T3_2.r.r T4_1.l.l T5_8.l.r ([0, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95] ++ tail) = some tail from by
      intro tail
      rfl) suffix783
  | decide +kernel

theorem ok_root_2_1_8_b12_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_9.l.l T2_9.r.r T3_2.r.r T4_1.l.r T5_8.l.l suffix783 = some suffix810 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_9.l.l T2_9.r.r T3_2.r.r T4_1.l.r T5_8.l.l ([0, 1523, 95, 1523, 95, 95, 1523, 95, 1523, 95, 1523, 95, 95, 1523, 95, 95, 1523, 95, 1523, 95, 1523, 95, 1523, 95, 95, 1523, 95] ++ tail) = some tail from by
      intro tail
      rfl) suffix810
  | decide +kernel

theorem ok_root_2_1_8_b12_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_9.l.l T2_9.r.r T3_2.r.r T4_1.l.r T5_8.l.r suffix810 = some suffix843 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_9.l.l T2_9.r.r T3_2.r.r T4_1.l.r T5_8.l.r ([0, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95] ++ tail) = some tail from by
      intro tail
      rfl) suffix843
  | decide +kernel

theorem ok_root_2_1_8_b12_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_9.l.r T2_9.r.l T3_2.r.l T4_1.l.l T5_8.l.l suffix843 = some suffix843 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_9.l.r T2_9.r.l T3_2.r.l T4_1.l.l T5_8.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix843
  | decide +kernel

theorem ok_root_2_1_8_b12_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_9.l.r T2_9.r.l T3_2.r.l T4_1.l.l T5_8.l.r suffix843 = some suffix843 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_9.l.r T2_9.r.l T3_2.r.l T4_1.l.l T5_8.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix843
  | decide +kernel

theorem ok_root_2_1_8_b12_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_9.l.r T2_9.r.l T3_2.r.l T4_1.l.r T5_8.l.l suffix843 = some suffix844 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_9.l.r T2_9.r.l T3_2.r.l T4_1.l.r T5_8.l.l ([1977076694193998114] ++ tail) = some tail from by
      intro tail
      rfl) suffix844
  | decide +kernel

theorem ok_root_2_1_8_b12_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_9.l.r T2_9.r.l T3_2.r.l T4_1.l.r T5_8.l.r suffix844 = some suffix845 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_9.l.r T2_9.r.l T3_2.r.l T4_1.l.r T5_8.l.r ([3039925381903960850] ++ tail) = some tail from by
      intro tail
      rfl) suffix845
  | decide +kernel

theorem ok_root_2_1_8_b12_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_9.l.r T2_9.r.l T3_2.r.r T4_1.l.l T5_8.l.l suffix845 = some suffix845 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_9.l.r T2_9.r.l T3_2.r.r T4_1.l.l T5_8.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix845
  | decide +kernel

theorem ok_root_2_1_8_b12_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_9.l.r T2_9.r.l T3_2.r.r T4_1.l.l T5_8.l.r suffix845 = some suffix845 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_9.l.r T2_9.r.l T3_2.r.r T4_1.l.l T5_8.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix845
  | decide +kernel

theorem ok_root_2_1_8_b12_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_9.l.r T2_9.r.l T3_2.r.r T4_1.l.r T5_8.l.l suffix845 = some suffix846 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_9.l.r T2_9.r.l T3_2.r.r T4_1.l.r T5_8.l.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix846
  | decide +kernel

theorem ok_root_2_1_8_b12_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_9.l.r T2_9.r.l T3_2.r.r T4_1.l.r T5_8.l.r suffix846 = some suffix847 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_9.l.r T2_9.r.l T3_2.r.r T4_1.l.r T5_8.l.r ([3310141977673083442] ++ tail) = some tail from by
      intro tail
      rfl) suffix847
  | decide +kernel

theorem ok_root_2_1_8_b12_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_9.l.r T2_9.r.r T3_2.r.l T4_1.l.l T5_8.l.l suffix847 = some suffix848 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_9.l.r T2_9.r.r T3_2.r.l T4_1.l.l T5_8.l.l ([621257132358446246] ++ tail) = some tail from by
      intro tail
      rfl) suffix848
  | decide +kernel

theorem ok_root_2_1_8_b12_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_9.l.r T2_9.r.r T3_2.r.l T4_1.l.l T5_8.l.r suffix848 = some suffix849 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_9.l.r T2_9.r.r T3_2.r.l T4_1.l.l T5_8.l.r ([1526691119446478438] ++ tail) = some tail from by
      intro tail
      rfl) suffix849
  | decide +kernel

theorem ok_root_2_1_8_b12_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_9.l.r T2_9.r.r T3_2.r.l T4_1.l.r T5_8.l.l suffix849 = some suffix866 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_9.l.r T2_9.r.r T3_2.r.l T4_1.l.r T5_8.l.l ([0, 1523, 1523, 1523, 1523, 1523, 1523, 1523, 1523, 699, 1523, 1523, 1523, 699, 1523, 699, 699] ++ tail) = some tail from by
      intro tail
      rfl) suffix866
  | decide +kernel

theorem ok_root_2_1_8_b12_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_9.l.r T2_9.r.r T3_2.r.l T4_1.l.r T5_8.l.r suffix866 = some suffix893 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_9.l.r T2_9.r.r T3_2.r.l T4_1.l.r T5_8.l.r ([0, 1523, 1523, 699, 1523, 95, 95, 1523, 95, 699, 1805729449540898526, 699, 347, 95, 95, 95, 95, 1523, 2841767504111521406, 1523, 1523, 699, 699, 1523, 1895643284212657734, 699, 699] ++ tail) = some tail from by
      intro tail
      rfl) suffix893
  | decide +kernel

theorem ok_root_2_1_8_b12_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_9.l.r T2_9.r.r T3_2.r.r T4_1.l.l T5_8.l.l suffix893 = some suffix894 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_9.l.r T2_9.r.r T3_2.r.r T4_1.l.l T5_8.l.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix894
  | decide +kernel

theorem ok_root_2_1_8_b12_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_9.l.r T2_9.r.r T3_2.r.r T4_1.l.l T5_8.l.r suffix894 = some suffix895 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_9.l.r T2_9.r.r T3_2.r.r T4_1.l.l T5_8.l.r ([1994793136816581958] ++ tail) = some tail from by
      intro tail
      rfl) suffix895
  | decide +kernel

theorem ok_root_2_1_8_b12_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_9.l.r T2_9.r.r T3_2.r.r T4_1.l.r T5_8.l.l suffix895 = some suffix896 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_9.l.r T2_9.r.r T3_2.r.r T4_1.l.r T5_8.l.l ([1044832940412520802] ++ tail) = some tail from by
      intro tail
      rfl) suffix896
  | decide +kernel

theorem ok_root_2_1_8_b12_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_9.l.r T2_9.r.r T3_2.r.r T4_1.l.r T5_8.l.r suffix896 = some suffix916 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_9.l.r T2_9.r.r T3_2.r.r T4_1.l.r T5_8.l.r ([0, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 699, 95, 95, 95] ++ tail) = some tail from by
      intro tail
      rfl) suffix916
  | decide +kernel

theorem ok_root_2_1_8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.r.v).add T3_2.r.v).add T4_1.l.v).add T5_8.l.v) T1_9.l T2_9.r T3_2.r T4_1.l T5_8.l suffix588 = some suffix916 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_9.r T3_2.r T4_1.l T5_8.l suffix589 = some suffix916
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix843)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix656)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix634)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix592)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix591)
            · exact ok_root_2_1_8_b12_b0
            · exact ok_root_2_1_8_b12_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix609)
            · exact ok_root_2_1_8_b12_b2
            · exact ok_root_2_1_8_b12_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix636)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix635)
            · exact ok_root_2_1_8_b12_b4
            · exact ok_root_2_1_8_b12_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix642)
            · exact ok_root_2_1_8_b12_b6
            · exact ok_root_2_1_8_b12_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix762)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix696)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix671)
            · exact ok_root_2_1_8_b12_b8
            · exact ok_root_2_1_8_b12_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix729)
            · exact ok_root_2_1_8_b12_b10
            · exact ok_root_2_1_8_b12_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix783)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix767)
            · exact ok_root_2_1_8_b12_b12
            · exact ok_root_2_1_8_b12_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix810)
            · exact ok_root_2_1_8_b12_b14
            · exact ok_root_2_1_8_b12_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix847)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix845)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix843)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix843)
            · exact ok_root_2_1_8_b12_b16
            · exact ok_root_2_1_8_b12_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix844)
            · exact ok_root_2_1_8_b12_b18
            · exact ok_root_2_1_8_b12_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix845)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix845)
            · exact ok_root_2_1_8_b12_b20
            · exact ok_root_2_1_8_b12_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix846)
            · exact ok_root_2_1_8_b12_b22
            · exact ok_root_2_1_8_b12_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix893)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix849)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix848)
            · exact ok_root_2_1_8_b12_b24
            · exact ok_root_2_1_8_b12_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix866)
            · exact ok_root_2_1_8_b12_b26
            · exact ok_root_2_1_8_b12_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix895)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix894)
            · exact ok_root_2_1_8_b12_b28
            · exact ok_root_2_1_8_b12_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix896)
            · exact ok_root_2_1_8_b12_b30
            · exact ok_root_2_1_8_b12_b31

theorem ok_root_2_1_8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.r.v).add T3_2.r.v).add T4_1.l.v).add T5_8.r.v) T1_9.l T2_9.r T3_2.r T4_1.l T5_8.r suffix916 = some suffix1070 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.r.v).add T3_2.r.v).add T4_1.l.v).add T5_8.r.v) T1_9.l T2_9.r T3_2.r T4_1.l T5_8.r ([0, 3656180346610785454, 4133411661354801826, 4205461103276202410, 0, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 3520558138661018950, 0, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 3970697572678376510, 0, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 5, 0, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 3934660572003441482, 3566221990417972130, 4080168909184089094, 2634602264782331870, 0, 3476774708148854646, 3773616271091269022, 4016467603752344806, 95, 95, 95, 95, 3454221525631459326, 347, 347, 95, 95, 95, 95, 3575853848470224566, 699, 3512776928010952542, 95, 95, 95, 3656126857155632526, 2904818658725748614, 0, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 3935579024151027142] ++ tail) = some tail from by
      intro tail
      rfl) suffix1070
  | decide +kernel

theorem ok_root_2_1_8_b14_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_8.l.l.v) T1_9.l.l T2_9.r.l T3_2.r.l T4_1.r.l T5_8.l.l suffix1071 = some suffix1096 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_8.l.l.v) T1_9.l.l T2_9.r.l T3_2.r.l T4_1.r.l T5_8.l.l ([0, 1523, 1523, 4420169166088642846, 1523, 4582334074484924486, 1523, 1523, 2748956773408538630, 1523, 1523, 1523, 1523, 1523, 1523, 4447726852652868334, 1523, 1523, 1523, 1523, 1523, 1523, 1523, 1523, 1523] ++ tail) = some tail from by
      intro tail
      rfl) suffix1096
  | decide +kernel

theorem ok_root_2_1_8_b14_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_8.l.r.v) T1_9.l.l T2_9.r.l T3_2.r.l T4_1.r.l T5_8.l.r suffix1096 = some suffix1127 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_8.l.r.v) T1_9.l.l T2_9.r.l T3_2.r.l T4_1.r.l T5_8.l.r ([0, 4609935723939558826, 4609926919071840042, 4609452093962601350, 4609548790570833258, 1523, 4609944691583555290, 4609478688316179230, 4609566563095147786, 347, 347, 4356942883804643886, 347, 1523, 95, 1523, 347, 1523, 4421118670240643210, 4510794839294567738, 1523, 4592343416985606234, 4609918140368823490, 1523, 1523, 1523, 4474704469557220946, 1523, 1523, 1247, 4609874116903564762] ++ tail) = some tail from by
      intro tail
      rfl) suffix1127
  | decide +kernel

theorem ok_root_2_1_8_b14_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_8.l.l.v) T1_9.l.l T2_9.r.l T3_2.r.l T4_1.r.r T5_8.l.l suffix1127 = some suffix1128 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_8.l.l.v) T1_9.l.l T2_9.r.l T3_2.r.l T4_1.r.r T5_8.l.l ([2948011658069114886] ++ tail) = some tail from by
      intro tail
      rfl) suffix1128
  | decide +kernel

theorem ok_root_2_1_8_b14_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_8.l.r.v) T1_9.l.l T2_9.r.l T3_2.r.l T4_1.r.r T5_8.l.r suffix1128 = some suffix1129 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_8.l.r.v) T1_9.l.l T2_9.r.l T3_2.r.l T4_1.r.r T5_8.l.r ([3943314898571854086] ++ tail) = some tail from by
      intro tail
      rfl) suffix1129
  | decide +kernel

theorem ok_root_2_1_8_b14_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_8.l.l.v) T1_9.l.l T2_9.r.l T3_2.r.r T4_1.r.l T5_8.l.l suffix1129 = some suffix1130 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_8.l.l.v) T1_9.l.l T2_9.r.l T3_2.r.r T4_1.r.l T5_8.l.l ([3137959253124562950] ++ tail) = some tail from by
      intro tail
      rfl) suffix1130
  | decide +kernel

theorem ok_root_2_1_8_b14_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_8.l.r.v) T1_9.l.l T2_9.r.l T3_2.r.r T4_1.r.l T5_8.l.r suffix1130 = some suffix1131 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_8.l.r.v) T1_9.l.l T2_9.r.l T3_2.r.r T4_1.r.l T5_8.l.r ([4610978129598529790] ++ tail) = some tail from by
      intro tail
      rfl) suffix1131
  | decide +kernel

theorem ok_root_2_1_8_b14_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_8.l.l.v) T1_9.l.l T2_9.r.l T3_2.r.r T4_1.r.r T5_8.l.l suffix1131 = some suffix1132 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_8.l.l.v) T1_9.l.l T2_9.r.l T3_2.r.r T4_1.r.r T5_8.l.l ([3101160970146758662] ++ tail) = some tail from by
      intro tail
      rfl) suffix1132
  | decide +kernel

theorem ok_root_2_1_8_b14_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_8.l.r.v) T1_9.l.l T2_9.r.l T3_2.r.r T4_1.r.r T5_8.l.r suffix1132 = some suffix1133 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_8.l.r.v) T1_9.l.l T2_9.r.l T3_2.r.r T4_1.r.r T5_8.l.r ([3979414871360847878] ++ tail) = some tail from by
      intro tail
      rfl) suffix1133
  | decide +kernel

theorem ok_root_2_1_8_b14_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_8.l.l.v) T1_9.l.l T2_9.r.r T3_2.r.l T4_1.r.l T5_8.l.l suffix1133 = some suffix1166 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_8.l.l.v) T1_9.l.l T2_9.r.r T3_2.r.l T4_1.r.l T5_8.l.l ([0, 1523, 347, 1523, 1523, 1523, 1523, 1523, 1523, 1523, 347, 375060071194816790, 347, 1523, 347, 1523, 347, 1523, 1523, 1523, 1523, 1523, 1523, 1523, 1247, 1523, 699, 1523, 699, 1523, 699, 1523, 699] ++ tail) = some tail from by
      intro tail
      rfl) suffix1166
  | decide +kernel

theorem ok_root_2_1_8_b14_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_8.l.r.v) T1_9.l.l T2_9.r.r T3_2.r.l T4_1.r.l T5_8.l.r suffix1166 = some suffix1199 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_8.l.r.v) T1_9.l.l T2_9.r.r T3_2.r.l T4_1.r.l T5_8.l.r ([0, 347, 347, 347, 347, 95, 95, 347, 347, 347, 347, 347, 347, 95, 95, 347, 347, 347, 347, 347, 347, 347, 95, 1247, 347, 347, 347, 347, 347, 95, 95, 347, 347] ++ tail) = some tail from by
      intro tail
      rfl) suffix1199
  | decide +kernel

theorem ok_root_2_1_8_b14_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_8.l.l.v) T1_9.l.l T2_9.r.r T3_2.r.l T4_1.r.r T5_8.l.l suffix1199 = some suffix1200 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_8.l.l.v) T1_9.l.l T2_9.r.r T3_2.r.l T4_1.r.r T5_8.l.l ([1830706362963046406] ++ tail) = some tail from by
      intro tail
      rfl) suffix1200
  | decide +kernel

theorem ok_root_2_1_8_b14_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_8.l.r.v) T1_9.l.l T2_9.r.r T3_2.r.l T4_1.r.r T5_8.l.r suffix1200 = some suffix1233 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_8.l.r.v) T1_9.l.l T2_9.r.r T3_2.r.l T4_1.r.r T5_8.l.r ([0, 347, 347, 3351823285597102294, 9, 3500617952210952286, 347, 3450937739080712246, 3851845697479319894, 347, 347, 2711974055865286766, 347, 347, 347, 2829155658587947014, 347, 3482928352013336958, 347, 3424117970419687734, 3951161821152305782, 1247, 347, 3554766425977831558, 4050276300405711310, 347, 347, 2622104081399709878, 347, 347, 347, 2784286513245798406, 347] ++ tail) = some tail from by
      intro tail
      rfl) suffix1233
  | decide +kernel

theorem ok_root_2_1_8_b14_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_8.l.l.v) T1_9.l.l T2_9.r.r T3_2.r.r T4_1.r.l T5_8.l.l suffix1233 = some suffix1264 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_8.l.l.v) T1_9.l.l T2_9.r.r T3_2.r.r T4_1.r.l T5_8.l.l ([0, 1523, 1247, 1523, 1247, 1523, 1247, 1247, 1523, 1247, 1086787013110820870, 1247, 348733750533681230, 95, 1247, 1523, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1523, 1247, 1523, 1247, 1523, 1247, 1247, 1247] ++ tail) = some tail from by
      intro tail
      rfl) suffix1264
  | decide +kernel

theorem ok_root_2_1_8_b14_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_8.l.r.v) T1_9.l.l T2_9.r.r T3_2.r.r T4_1.r.l T5_8.l.r suffix1264 = some suffix1297 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_8.l.r.v) T1_9.l.l T2_9.r.r T3_2.r.r T4_1.r.l T5_8.l.r ([0, 95, 95, 1247, 95, 95, 95, 1247, 95, 95, 95, 347, 95, 95, 95, 95, 95, 95, 95, 1247, 95, 95, 95, 1247, 95, 95, 95, 347, 95, 95, 95, 95, 95] ++ tail) = some tail from by
      intro tail
      rfl) suffix1297
  | decide +kernel

theorem ok_root_2_1_8_b14_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_8.l.l.v) T1_9.l.l T2_9.r.r T3_2.r.r T4_1.r.r T5_8.l.l suffix1297 = some suffix1298 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_8.l.l.v) T1_9.l.l T2_9.r.r T3_2.r.r T4_1.r.r T5_8.l.l ([2326252155770429446] ++ tail) = some tail from by
      intro tail
      rfl) suffix1298
  | decide +kernel

theorem ok_root_2_1_8_b14_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_8.l.r.v) T1_9.l.l T2_9.r.r T3_2.r.r T4_1.r.r T5_8.l.r suffix1298 = some suffix1329 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_8.l.r.v) T1_9.l.l T2_9.r.r T3_2.r.r T4_1.r.r T5_8.l.r ([0, 1247, 347, 1247, 1247, 1247, 1247, 1247, 347, 347, 1247, 347, 1247, 347, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 347, 1247, 347, 1247, 347, 1247, 1247] ++ tail) = some tail from by
      intro tail
      rfl) suffix1329
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay09_09
