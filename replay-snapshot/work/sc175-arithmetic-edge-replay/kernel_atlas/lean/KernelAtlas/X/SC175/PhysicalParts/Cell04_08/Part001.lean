import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell04_08.Part000

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay04_08
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_8_7_5 : run_root_8_7 T5_5 suffix676 = some suffix827 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_5 ([0, 17, 4607198132996261230, 3616397641783114862, 0, 17, 17, 3296642656348380262, 17, 3080470182868798518, 17, 3440757797255265066, 17, 0, 4048743060681914906, 4607514011670583346, 3589815651734133762, 3018263273742015694, 3698552172435217042, 3841577804122610522, 3851156225739725378, 0, 3859592150745266514, 17, 3715477228471371946, 17, 4607197815792916226, 3670722201478241066, 4327966314574751250, 3670441044077812370, 3733491541450152258, 17, 4129808051409295346, 3958671514245801818, 3535333304092351098, 3544340383012215878, 2981882976473718126, 0, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 2918340511313993318, 0, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 2937374282180729974, 0, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 2837926092403121438, 3607390889330662122, 3296721765971008734, 3404729158999231154, 3161534805259443366, 3976685775906486858, 3180138022783949846, 3661434209379752410, 3179707413536185494, 3017507179155430910, 3581028844183755378, 3607391168570456658, 3188697037784751254] ++ tail) = some tail from by
      intro tail
      rfl) suffix827
  | decide +kernel

theorem ok_root_8_7_6 : run_root_8_7 T5_6 suffix827 = some suffix828 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_6 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix828
  | decide +kernel

theorem ok_root_8_7_7 : run_root_8_7 T5_7 suffix828 = some suffix828 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix828
  | decide +kernel

theorem ok_root_8_7_8 : run_root_8_7 T5_8 suffix828 = some suffix828 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix828
  | decide +kernel

theorem ok_root_8_7_9 : run_root_8_7 T5_9 suffix828 = some suffix828 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix828
  | decide +kernel

theorem ok_root_8_7_10 : run_root_8_7 T5_10 suffix828 = some suffix828 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix828
  | decide +kernel

theorem ok_root_8_7_11 : run_root_8_7 T5_11 suffix828 = some suffix828 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix828
  | decide +kernel

theorem ok_root_8_7 : run_root_8 T4_7 suffix124 = some suffix828 := by
  have h12 : allH [] run_root_8_7 suffix828 = some suffix828 := rfl
  have h11 := prepend (f := run_root_8_7) ok_root_8_7_11 h12
  have h10 := prepend (f := run_root_8_7) ok_root_8_7_10 h11
  have h9 := prepend (f := run_root_8_7) ok_root_8_7_9 h10
  have h8 := prepend (f := run_root_8_7) ok_root_8_7_8 h9
  have h7 := prepend (f := run_root_8_7) ok_root_8_7_7 h8
  have h6 := prepend (f := run_root_8_7) ok_root_8_7_6 h7
  have h5 := prepend (f := run_root_8_7) ok_root_8_7_5 h6
  have h4 := prepend (f := run_root_8_7) ok_root_8_7_4 h5
  have h3 := prepend (f := run_root_8_7) ok_root_8_7_3 h4
  have h2 := prepend (f := run_root_8_7) ok_root_8_7_2 h3
  have h1 := prepend (f := run_root_8_7) ok_root_8_7_1 h2
  have h0 := prepend (f := run_root_8_7) ok_root_8_7_0 h1
  exact h0

noncomputable def run_root_8_8 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_8.v).add T3_8.v).add T4_8.v).add v.v) T1_4 T2_8 T3_8 T4_8 v

theorem ok_root_8_8_0 : run_root_8_8 T5_0 suffix828 = some suffix828 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_8 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix828
  | decide +kernel

theorem ok_root_8_8_1 : run_root_8_8 T5_1 suffix828 = some suffix828 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_8 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix828
  | decide +kernel

theorem ok_root_8_8_2 : run_root_8_8 T5_2 suffix828 = some suffix828 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_8 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix828
  | decide +kernel

theorem ok_root_8_8_3 : run_root_8_8 T5_3 suffix828 = some suffix828 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_8 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix828
  | decide +kernel

theorem ok_root_8_8_4 : run_root_8_8 T5_4 suffix828 = some suffix946 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_8 T5_4 ([0, 4292342282817261574, 3760513527177296218, 3915838713426055174, 0, 4499745895570370566, 4183851979294884874, 4111794856810632038, 3942314550891032582, 4535738972549427206, 3807233344945172486, 4238625026992713734, 4229977974204846086, 4553146913228866014, 4427046539570180470, 3442064259347518474, 3508321697628469138, 2784288428826728362, 3762417259125862406, 0, 4373750676400680966, 367, 3923628516834275590, 4156831230798156510, 1127, 367, 3852198980922191878, 431, 4607331236069142790, 367, 4598183908272492662, 3967679729375225034, 1127, 4607339573526864390, 4247852055432720390, 431, 571, 367, 571, 571, 571, 367, 3109448493006057990, 571, 571, 367, 3288542182360159434, 571, 571, 367, 3734583005725815158, 3616671971727783138, 3190610111898792414, 0, 3442073201469665950, 3472996313165526058, 3126636741528122610, 3609075295702741150, 431, 3352467049774313870, 3388030040300991102, 3833240216990904990, 3823626448304075954, 4085758026252808230, 431, 3743682486647894350, 3806113212139270838, 2559860178404455882, 2415367119105570706, 2442889673265526330, 2316516462513272722, 2740267805772157862, 2541713993118479794, 2542179808091722930, 2370770618245609018, 2910622271908722106, 2856029784422475698, 2649255370004944818, 3135986799432373142, 3054319997753251274, 2847958664700540082, 2739468014141576794, 4166207487893640038, 3643420427497678762, 4265998468142256134, 0, 4445060903719649950, 3976686465632667082, 4318960474314322590, 3868600366138942906, 4607603378748526750, 4400024590339146662, 4607480692341256230, 4255909762470478742, 3904628811582531130, 4607304487771472270, 4201866223981642930, 4589176143209558350, 4084772908103599282, 4102787778141500458, 571, 3742719984534885554, 3449766064125618098, 1127, 1127, 4328161470446391614, 3769521526125782474, 4030729969753351410, 3652427489887659922, 3517319801211242418, 4481089735098303102, 3922643321702377018, 4282931823223558838, 3751506896069461594, 3743814410863210870, 3724714382277719178, 3117664752415585166, 4373003567236858766] ++ tail) = some tail from by
      intro tail
      rfl) suffix946
  | decide +kernel

theorem ok_root_8_8_5 : run_root_8_8 T5_5 suffix946 = some suffix1130 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_8 T5_5 ([0, 3544340150691890762, 17, 3431750297170281786, 3071462480835423058, 17, 0, 3598383908197959690, 17, 17, 4111793978441991482, 3517318905381976474, 3967679223411917914, 3413736349672941738, 3823563774080272082, 17, 3733492017278371402, 17, 2945362571535412130, 2702168020654636526, 2666324489606105874, 2504009954173947254, 0, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 3562355617498662874, 367, 367, 367, 431, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 0, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 17, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 0, 3368868439256778498, 3107492449918749170, 3144031505113814714, 2981620444163287362, 431, 3350686675438004378, 3423342531263845482, 3179734847378098162, 3481291124304644002, 3224585782909643218, 3377822861978478426, 17, 431, 431, 431, 3323665154765260946, 2252723399307094586, 2108335533000953006, 2172005836798110074, 2036524229123558338, 2279868142298368266, 1319, 2163183269597669498, 1937568182674058106, 2693601174176918042, 2567262890655984710, 2558748271684692394, 2459422789814094738, 431, 2585277289341488158, 2603863432804100298, 2432453968708610898, 0, 2891319496634600470, 17, 17, 17, 3008412958432558010, 2783232900273888766, 2927348482338867994, 2720182728326184270, 17, 17, 3134513602070764338, 17, 17, 17, 2009036439472168678, 1973025029042216958, 1955230737981959598, 1900985232854302590, 367, 1874200666575003646, 1802187515668704790, 1739005077072814078, 2486004583844552238, 17, 17, 17, 2440959791737560734, 2333101773167796062, 2324147675916709254, 2251905364469768054, 3224585456810699402, 17, 3395722234396158354, 3044441421055908990, 3179549881007974730, 2873304875222842382, 0, 17, 17, 17, 17, 2441662367830908438, 17, 2270042367853600574, 17, 2819551522021449094, 17, 0, 3895622049505530702, 17, 2369790601281390690, 2162079661714803742, 2972569264485501138, 2756211524867894162, 0, 2080671727293595406, 0, 3463276117246650682, 3197563705282370442, 3314657586705033498, 17, 3026426713510362114] ++ tail) = some tail from by
      intro tail
      rfl) suffix1130
  | decide +kernel

theorem ok_root_8_8_6 : run_root_8_8 T5_6 suffix1130 = some suffix1132 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_8 T5_6 ([0, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1132
  | decide +kernel

theorem ok_root_8_8_7 : run_root_8_8 T5_7 suffix1132 = some suffix1132 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_8 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1132
  | decide +kernel

theorem ok_root_8_8_8 : run_root_8_8 T5_8 suffix1132 = some suffix1132 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_8 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1132
  | decide +kernel

theorem ok_root_8_8_9 : run_root_8_8 T5_9 suffix1132 = some suffix1132 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_8 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1132
  | decide +kernel

theorem ok_root_8_8_10 : run_root_8_8 T5_10 suffix1132 = some suffix1132 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_8 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1132
  | decide +kernel

theorem ok_root_8_8_11 : run_root_8_8 T5_11 suffix1132 = some suffix1132 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_8 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1132
  | decide +kernel

theorem ok_root_8_8 : run_root_8 T4_8 suffix828 = some suffix1132 := by
  have h12 : allH [] run_root_8_8 suffix1132 = some suffix1132 := rfl
  have h11 := prepend (f := run_root_8_8) ok_root_8_8_11 h12
  have h10 := prepend (f := run_root_8_8) ok_root_8_8_10 h11
  have h9 := prepend (f := run_root_8_8) ok_root_8_8_9 h10
  have h8 := prepend (f := run_root_8_8) ok_root_8_8_8 h9
  have h7 := prepend (f := run_root_8_8) ok_root_8_8_7 h8
  have h6 := prepend (f := run_root_8_8) ok_root_8_8_6 h7
  have h5 := prepend (f := run_root_8_8) ok_root_8_8_5 h6
  have h4 := prepend (f := run_root_8_8) ok_root_8_8_4 h5
  have h3 := prepend (f := run_root_8_8) ok_root_8_8_3 h4
  have h2 := prepend (f := run_root_8_8) ok_root_8_8_2 h3
  have h1 := prepend (f := run_root_8_8) ok_root_8_8_1 h2
  have h0 := prepend (f := run_root_8_8) ok_root_8_8_0 h1
  exact h0

theorem ok_root_8_9 : run_root_8 T4_9 suffix1132 = some suffix1134 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_9 ([0, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1134
  | decide +kernel

theorem ok_root_8_10 : run_root_8 T4_10 suffix1134 = some suffix1134 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1134
  | decide +kernel

theorem ok_root_8_11 : run_root_8 T4_11 suffix1134 = some suffix1134 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1134
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix110 = some suffix1134 := by
  have h12 : allH [] run_root_8 suffix1134 = some suffix1134 := rfl
  have h11 := prepend (f := run_root_8) ok_root_8_11 h12
  have h10 := prepend (f := run_root_8) ok_root_8_10 h11
  have h9 := prepend (f := run_root_8) ok_root_8_9 h10
  have h8 := prepend (f := run_root_8) ok_root_8_8 h9
  have h7 := prepend (f := run_root_8) ok_root_8_7 h8
  have h6 := prepend (f := run_root_8) ok_root_8_6 h7
  have h5 := prepend (f := run_root_8) ok_root_8_5 h6
  have h4 := prepend (f := run_root_8) ok_root_8_4 h5
  have h3 := prepend (f := run_root_8) ok_root_8_3 h4
  have h2 := prepend (f := run_root_8) ok_root_8_2 h3
  have h1 := prepend (f := run_root_8) ok_root_8_1 h2
  have h0 := prepend (f := run_root_8) ok_root_8_0 h1
  exact h0

noncomputable def run_root_9 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_4.v).add T2_8.v).add T3_9.v).add v.v) T1_4 T2_8 T3_9 v L5

theorem ok_root_9_0 : run_root_9 T4_0 suffix1134 = some suffix1134 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1134
  | decide +kernel

theorem ok_root_9_1 : run_root_9 T4_1 suffix1134 = some suffix1134 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1134
  | decide +kernel

theorem ok_root_9_2 : run_root_9 T4_2 suffix1134 = some suffix1134 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1134
  | decide +kernel

theorem ok_root_9_3 : run_root_9 T4_3 suffix1134 = some suffix1134 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1134
  | decide +kernel

theorem ok_root_9_4 : run_root_9 T4_4 suffix1134 = some suffix1134 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1134
  | decide +kernel

theorem ok_root_9_5 : run_root_9 T4_5 suffix1134 = some suffix1134 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1134
  | decide +kernel

theorem ok_root_9_6 : run_root_9 T4_6 suffix1134 = some suffix1136 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_6 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1136
  | decide +kernel

noncomputable def run_root_9_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_8.v).add T3_9.v).add T4_7.v).add v.v) T1_4 T2_8 T3_9 T4_7 v

theorem ok_root_9_7_0 : run_root_9_7 T5_0 suffix1136 = some suffix1137 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_7 T5_0 ([1453972966885511174] ++ tail) = some tail from by
      intro tail
      rfl) suffix1137
  | decide +kernel

theorem ok_root_9_7_1 : run_root_9_7 T5_1 suffix1137 = some suffix1138 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_7 T5_1 ([2336257933872799750] ++ tail) = some tail from by
      intro tail
      rfl) suffix1138
  | decide +kernel

theorem ok_root_9_7_2 : run_root_9_7 T5_2 suffix1138 = some suffix1139 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_7 T5_2 ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1139
  | decide +kernel

theorem ok_root_9_7_3 : run_root_9_7 T5_3 suffix1139 = some suffix1142 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_7 T5_3 ([0, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1142
  | decide +kernel

theorem ok_root_9_7_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_9.l.v).add T4_7.l.v).add T5_4.l.v) T1_4.l T2_8.l T3_9.l T4_7.l T5_4.l suffix1143 = some suffix1143 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_9.l.v).add T4_7.l.v).add T5_4.l.v) T1_4.l T2_8.l T3_9.l T4_7.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1143
  | decide +kernel

theorem ok_root_9_7_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_9.l.v).add T4_7.l.v).add T5_4.r.v) T1_4.l T2_8.l T3_9.l T4_7.l T5_4.r suffix1143 = some suffix1143 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_9.l.v).add T4_7.l.v).add T5_4.r.v) T1_4.l T2_8.l T3_9.l T4_7.l T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1143
  | decide +kernel

theorem ok_root_9_7_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_9.l.v).add T4_7.r.v).add T5_4.l.v) T1_4.l T2_8.l T3_9.l T4_7.r T5_4.l suffix1143 = some suffix1144 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_9.l.v).add T4_7.r.v).add T5_4.l.v) T1_4.l T2_8.l T3_9.l T4_7.r T5_4.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1144
  | decide +kernel

theorem ok_root_9_7_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_9.l.v).add T4_7.r.v).add T5_4.r.v) T1_4.l T2_8.l T3_9.l T4_7.r T5_4.r suffix1144 = some suffix1145 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_9.l.v).add T4_7.r.v).add T5_4.r.v) T1_4.l T2_8.l T3_9.l T4_7.r T5_4.r ([3753531961884139526] ++ tail) = some tail from by
      intro tail
      rfl) suffix1145
  | decide +kernel

theorem ok_root_9_7_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_9.r.v).add T4_7.l.v).add T5_4.l.v) T1_4.l T2_8.l T3_9.r T4_7.l T5_4.l suffix1145 = some suffix1145 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_9.r.v).add T4_7.l.v).add T5_4.l.v) T1_4.l T2_8.l T3_9.r T4_7.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1145
  | decide +kernel

theorem ok_root_9_7_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_9.r.v).add T4_7.l.v).add T5_4.r.v) T1_4.l T2_8.l T3_9.r T4_7.l T5_4.r suffix1145 = some suffix1145 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_9.r.v).add T4_7.l.v).add T5_4.r.v) T1_4.l T2_8.l T3_9.r T4_7.l T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1145
  | decide +kernel

theorem ok_root_9_7_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_9.r.v).add T4_7.r.v).add T5_4.l.v) T1_4.l T2_8.l T3_9.r T4_7.r T5_4.l suffix1145 = some suffix1145 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_9.r.v).add T4_7.r.v).add T5_4.l.v) T1_4.l T2_8.l T3_9.r T4_7.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1145
  | decide +kernel

theorem ok_root_9_7_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_9.r.v).add T4_7.r.v).add T5_4.r.v) T1_4.l T2_8.l T3_9.r T4_7.r T5_4.r suffix1145 = some suffix1146 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_9.r.v).add T4_7.r.v).add T5_4.r.v) T1_4.l T2_8.l T3_9.r T4_7.r T5_4.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1146
  | decide +kernel

theorem ok_root_9_7_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_9.l.v).add T4_7.l.v).add T5_4.l.v) T1_4.l T2_8.r T3_9.l T4_7.l T5_4.l suffix1146 = some suffix1146 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_9.l.v).add T4_7.l.v).add T5_4.l.v) T1_4.l T2_8.r T3_9.l T4_7.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1146
  | decide +kernel

theorem ok_root_9_7_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_9.l.v).add T4_7.l.v).add T5_4.r.v) T1_4.l T2_8.r T3_9.l T4_7.l T5_4.r suffix1146 = some suffix1146 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_9.l.v).add T4_7.l.v).add T5_4.r.v) T1_4.l T2_8.r T3_9.l T4_7.l T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1146
  | decide +kernel

theorem ok_root_9_7_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_9.l.v).add T4_7.r.v).add T5_4.l.v) T1_4.l T2_8.r T3_9.l T4_7.r T5_4.l suffix1146 = some suffix1146 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_9.l.v).add T4_7.r.v).add T5_4.l.v) T1_4.l T2_8.r T3_9.l T4_7.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1146
  | decide +kernel

theorem ok_root_9_7_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_9.l.v).add T4_7.r.v).add T5_4.r.v) T1_4.l T2_8.r T3_9.l T4_7.r T5_4.r suffix1146 = some suffix1146 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_9.l.v).add T4_7.r.v).add T5_4.r.v) T1_4.l T2_8.r T3_9.l T4_7.r T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1146
  | decide +kernel

theorem ok_root_9_7_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_9.r.v).add T4_7.l.v).add T5_4.l.v) T1_4.l T2_8.r T3_9.r T4_7.l T5_4.l suffix1146 = some suffix1146 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_9.r.v).add T4_7.l.v).add T5_4.l.v) T1_4.l T2_8.r T3_9.r T4_7.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1146
  | decide +kernel

theorem ok_root_9_7_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_9.r.v).add T4_7.l.v).add T5_4.r.v) T1_4.l T2_8.r T3_9.r T4_7.l T5_4.r suffix1146 = some suffix1146 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_9.r.v).add T4_7.l.v).add T5_4.r.v) T1_4.l T2_8.r T3_9.r T4_7.l T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1146
  | decide +kernel

theorem ok_root_9_7_4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_9.r.v).add T4_7.r.v).add T5_4.l.v) T1_4.l T2_8.r T3_9.r T4_7.r T5_4.l suffix1146 = some suffix1146 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_9.r.v).add T4_7.r.v).add T5_4.l.v) T1_4.l T2_8.r T3_9.r T4_7.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1146
  | decide +kernel

theorem ok_root_9_7_4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_9.r.v).add T4_7.r.v).add T5_4.r.v) T1_4.l T2_8.r T3_9.r T4_7.r T5_4.r suffix1146 = some suffix1146 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_9.r.v).add T4_7.r.v).add T5_4.r.v) T1_4.l T2_8.r T3_9.r T4_7.r T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1146
  | decide +kernel

theorem ok_root_9_7_4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.l.v).add T3_9.l.v).add T4_7.l.v).add T5_4.l.v) T1_4.r T2_8.l T3_9.l T4_7.l T5_4.l suffix1146 = some suffix1147 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.l.v).add T3_9.l.v).add T4_7.l.v).add T5_4.l.v) T1_4.r T2_8.l T3_9.l T4_7.l T5_4.l ([4015513804152516614] ++ tail) = some tail from by
      intro tail
      rfl) suffix1147
  | decide +kernel

theorem ok_root_9_7_4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.l.v).add T3_9.l.v).add T4_7.l.v).add T5_4.r.v) T1_4.r T2_8.l T3_9.l T4_7.l T5_4.r suffix1147 = some suffix1157 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.l.v).add T3_9.l.v).add T4_7.l.v).add T5_4.r.v) T1_4.r T2_8.l T3_9.l T4_7.l T5_4.r ([0, 4141236379376713734, 4609240996170039518, 4060505245244203550, 4294639743656443910, 4348366186016793350, 3871653127806304390, 3754418800332784334, 4501278179392397318, 4608810580459078502] ++ tail) = some tail from by
      intro tail
      rfl) suffix1157
  | decide +kernel

theorem ok_root_9_7_4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.l.v).add T3_9.l.v).add T4_7.r.v).add T5_4.l.v) T1_4.r T2_8.l T3_9.l T4_7.r T5_4.l suffix1157 = some suffix1172 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.l.v).add T3_9.l.v).add T4_7.r.v).add T5_4.l.v) T1_4.r T2_8.l T3_9.l T4_7.r T5_4.l ([0, 1, 1, 1, 1, 1, 3781212746531590150, 1, 3619048383201939462, 1, 1, 3879984448689672198, 3744850449160900614, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1172
  | decide +kernel

theorem ok_root_9_7_4_b19_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.l T2_8.l.l T3_9.l.l T4_7.r.l T5_4.r.l suffix1173 = some suffix1174 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.l T2_8.l.l T3_9.l.l T4_7.r.l T5_4.r.l ([3960987304678318086] ++ tail) = some tail from by
      intro tail
      rfl) suffix1174
  | decide +kernel

theorem ok_root_9_7_4_b19_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.l T2_8.l.l T3_9.l.l T4_7.r.l T5_4.r.r suffix1174 = some suffix1175 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.l T2_8.l.l T3_9.l.l T4_7.r.l T5_4.r.r ([4491972007573323782] ++ tail) = some tail from by
      intro tail
      rfl) suffix1175
  | decide +kernel

theorem ok_root_9_7_4_b19_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.l T2_8.l.l T3_9.l.l T4_7.r.r T5_4.r.l suffix1175 = some suffix1176 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.l T2_8.l.l T3_9.l.l T4_7.r.r T5_4.r.l ([3816802155536379910] ++ tail) = some tail from by
      intro tail
      rfl) suffix1176
  | decide +kernel

theorem ok_root_9_7_4_b19_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.l T2_8.l.l T3_9.l.l T4_7.r.r T5_4.r.r suffix1176 = some suffix1177 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.l T2_8.l.l T3_9.l.l T4_7.r.r T5_4.r.r ([4203654258377916422] ++ tail) = some tail from by
      intro tail
      rfl) suffix1177
  | decide +kernel

theorem ok_root_9_7_4_b19_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.l T2_8.l.l T3_9.l.r T4_7.r.l T5_4.r.l suffix1177 = some suffix1178 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.l T2_8.l.l T3_9.l.r T4_7.r.l T5_4.r.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1178
  | decide +kernel

theorem ok_root_9_7_4_b19_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.l T2_8.l.l T3_9.l.r T4_7.r.l T5_4.r.r suffix1178 = some suffix1179 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.l T2_8.l.l T3_9.l.r T4_7.r.l T5_4.r.r ([4051296165187788806] ++ tail) = some tail from by
      intro tail
      rfl) suffix1179
  | decide +kernel

theorem ok_root_9_7_4_b19_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.l T2_8.l.l T3_9.l.r T4_7.r.r T5_4.r.l suffix1179 = some suffix1180 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.l T2_8.l.l T3_9.l.r T4_7.r.r T5_4.r.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1180
  | decide +kernel

theorem ok_root_9_7_4_b19_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.l T2_8.l.l T3_9.l.r T4_7.r.r T5_4.r.r suffix1180 = some suffix1181 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.l T2_8.l.l T3_9.l.r T4_7.r.r T5_4.r.r ([3871011940497997830] ++ tail) = some tail from by
      intro tail
      rfl) suffix1181
  | decide +kernel

theorem ok_root_9_7_4_b19_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.l T2_8.l.r T3_9.l.l T4_7.r.l T5_4.r.l suffix1181 = some suffix1182 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.l T2_8.l.r T3_9.l.l T4_7.r.l T5_4.r.l ([4113687913327001606] ++ tail) = some tail from by
      intro tail
      rfl) suffix1182
  | decide +kernel

theorem ok_root_9_7_4_b19_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.l T2_8.l.r T3_9.l.l T4_7.r.l T5_4.r.r suffix1182 = some suffix1183 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.l T2_8.l.r T3_9.l.l T4_7.r.l T5_4.r.r ([4608371483874566374] ++ tail) = some tail from by
      intro tail
      rfl) suffix1183
  | decide +kernel

theorem ok_root_9_7_4_b19_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.l T2_8.l.r T3_9.l.l T4_7.r.r T5_4.r.l suffix1183 = some suffix1184 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.l T2_8.l.r T3_9.l.l T4_7.r.r T5_4.r.l ([3969520317708058630] ++ tail) = some tail from by
      intro tail
      rfl) suffix1184
  | decide +kernel

theorem ok_root_9_7_4_b19_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.l T2_8.l.r T3_9.l.l T4_7.r.r T5_4.r.r suffix1184 = some suffix1185 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.l T2_8.l.r T3_9.l.l T4_7.r.r T5_4.r.r ([4572171617884987398] ++ tail) = some tail from by
      intro tail
      rfl) suffix1185
  | decide +kernel

theorem ok_root_9_7_4_b19_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.l T2_8.l.r T3_9.l.r T4_7.r.l T5_4.r.l suffix1185 = some suffix1186 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.l T2_8.l.r T3_9.l.r T4_7.r.l T5_4.r.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1186
  | decide +kernel

theorem ok_root_9_7_4_b19_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.l T2_8.l.r T3_9.l.r T4_7.r.l T5_4.r.r suffix1186 = some suffix1187 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.l T2_8.l.r T3_9.l.r T4_7.r.l T5_4.r.r ([4239955309535657990] ++ tail) = some tail from by
      intro tail
      rfl) suffix1187
  | decide +kernel

theorem ok_root_9_7_4_b19_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.l T2_8.l.r T3_9.l.r T4_7.r.r T5_4.r.l suffix1187 = some suffix1188 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.l T2_8.l.r T3_9.l.r T4_7.r.r T5_4.r.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1188
  | decide +kernel

theorem ok_root_9_7_4_b19_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.l T2_8.l.r T3_9.l.r T4_7.r.r T5_4.r.r suffix1188 = some suffix1189 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.l T2_8.l.r T3_9.l.r T4_7.r.r T5_4.r.r ([4059679850840621062] ++ tail) = some tail from by
      intro tail
      rfl) suffix1189
  | decide +kernel

theorem ok_root_9_7_4_b19_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.r T2_8.l.l T3_9.l.l T4_7.r.l T5_4.r.l suffix1189 = some suffix1222 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.r T2_8.l.l T3_9.l.l T4_7.r.l T5_4.r.l ([0, 1127, 1127, 459, 1127, 1127, 1127, 459, 1127, 459, 1127, 459, 1127, 459, 1127, 459, 459, 459, 1127, 459, 1127, 459, 1127, 459, 459, 459, 1127, 459, 459, 459, 459, 459, 459] ++ tail) = some tail from by
      intro tail
      rfl) suffix1222
  | decide +kernel

theorem ok_root_9_7_4_b19_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.r T2_8.l.l T3_9.l.l T4_7.r.l T5_4.r.r suffix1222 = some suffix1255 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.r T2_8.l.l T3_9.l.l T4_7.r.l T5_4.r.r ([0, 1127, 367, 1127, 367, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 367, 1127, 367, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 367, 1127, 1127, 1127, 1127] ++ tail) = some tail from by
      intro tail
      rfl) suffix1255
  | decide +kernel

theorem ok_root_9_7_4_b19_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.r T2_8.l.l T3_9.l.l T4_7.r.r T5_4.r.l suffix1255 = some suffix1288 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.r T2_8.l.l T3_9.l.l T4_7.r.r T5_4.r.l ([0, 459, 1127, 1127, 1127, 459, 1127, 459, 1127, 459, 459, 459, 1127, 459, 459, 459, 459, 459, 459, 459, 1127, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459] ++ tail) = some tail from by
      intro tail
      rfl) suffix1288
  | decide +kernel

theorem ok_root_9_7_4_b19_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.r T2_8.l.l T3_9.l.l T4_7.r.r T5_4.r.r suffix1288 = some suffix1321 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.r T2_8.l.l T3_9.l.l T4_7.r.r T5_4.r.r ([0, 1127, 367, 1127, 367, 1127, 1127, 1127, 431, 1127, 367, 1127, 1127, 1127, 1127, 1127, 431, 571, 367, 571, 367, 1127, 1127, 1127, 1127, 1127, 367, 1127, 367, 459, 1127, 459, 1127] ++ tail) = some tail from by
      intro tail
      rfl) suffix1321
  | decide +kernel

theorem ok_root_9_7_4_b19_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.r T2_8.l.l T3_9.l.r T4_7.r.l T5_4.r.l suffix1321 = some suffix1322 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.r T2_8.l.l T3_9.l.r T4_7.r.l T5_4.r.l ([3781475994178650118] ++ tail) = some tail from by
      intro tail
      rfl) suffix1322
  | decide +kernel

theorem ok_root_9_7_4_b19_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.r T2_8.l.l T3_9.l.r T4_7.r.l T5_4.r.r suffix1322 = some suffix1323 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.r T2_8.l.l T3_9.l.r T4_7.r.l T5_4.r.r ([3952577183929041110] ++ tail) = some tail from by
      intro tail
      rfl) suffix1323
  | decide +kernel

theorem ok_root_9_7_4_b19_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.r T2_8.l.l T3_9.l.r T4_7.r.r T5_4.r.l suffix1323 = some suffix1324 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.r T2_8.l.l T3_9.l.r T4_7.r.r T5_4.r.l ([3610242940597792774] ++ tail) = some tail from by
      intro tail
      rfl) suffix1324
  | decide +kernel

theorem ok_root_9_7_4_b19_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.r T2_8.l.l T3_9.l.r T4_7.r.r T5_4.r.r suffix1324 = some suffix1357 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.r T2_8.l.l T3_9.l.r T4_7.r.r T5_4.r.r ([0, 1127, 1127, 1127, 431, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 431, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 459, 1127, 459, 1127, 1127, 1127, 459, 1127] ++ tail) = some tail from by
      intro tail
      rfl) suffix1357
  | decide +kernel

theorem ok_root_9_7_4_b19_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.r T2_8.l.r T3_9.l.l T4_7.r.l T5_4.r.l suffix1357 = some suffix1382 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.r T2_8.l.r T3_9.l.l T4_7.r.l T5_4.r.l ([0, 459, 1127, 459, 459, 1127, 459, 459, 21, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 21, 459, 459, 459, 459, 459] ++ tail) = some tail from by
      intro tail
      rfl) suffix1382
  | decide +kernel

theorem ok_root_9_7_4_b19_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.r T2_8.l.r T3_9.l.l T4_7.r.l T5_4.r.r suffix1382 = some suffix1411 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.r T2_8.l.r T3_9.l.l T4_7.r.l T5_4.r.r ([0, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 21, 21, 4608573553454137478, 4608173537672995502, 1127, 1127, 1127, 1127, 1127, 1127, 459, 1127, 21, 21, 1127, 1127, 4608801809926799774, 5, 459, 1127] ++ tail) = some tail from by
      intro tail
      rfl) suffix1411
  | decide +kernel

theorem ok_root_9_7_4_b19_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.r T2_8.l.r T3_9.l.l T4_7.r.r T5_4.r.l suffix1411 = some suffix1443 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.r T2_8.l.r T3_9.l.l T4_7.r.r T5_4.r.l ([0, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459] ++ tail) = some tail from by
      intro tail
      rfl) suffix1443
  | decide +kernel

theorem ok_root_9_7_4_b19_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.r T2_8.l.r T3_9.l.l T4_7.r.r T5_4.r.r suffix1443 = some suffix1476 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.r T2_8.l.r T3_9.l.l T4_7.r.r T5_4.r.r ([0, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 4608015782732276006, 4607541043110101854, 4607910538476462254, 4607400631670465262, 1127, 1127, 1127, 4607919051638006174, 459, 1127, 459, 1127, 459, 1127, 459, 1127, 459, 1127, 459, 1127, 459, 1127, 459, 1127] ++ tail) = some tail from by
      intro tail
      rfl) suffix1476
  | decide +kernel

theorem ok_root_9_7_4_b19_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.r T2_8.l.r T3_9.l.r T4_7.r.l T5_4.r.l suffix1476 = some suffix1477 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.r T2_8.l.r T3_9.l.r T4_7.r.l T5_4.r.l ([3889228597515051014] ++ tail) = some tail from by
      intro tail
      rfl) suffix1477
  | decide +kernel

theorem ok_root_9_7_4_b19_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.r T2_8.l.r T3_9.l.r T4_7.r.l T5_4.r.r suffix1477 = some suffix1478 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.r T2_8.l.r T3_9.l.r T4_7.r.l T5_4.r.r ([4438394687465848838] ++ tail) = some tail from by
      intro tail
      rfl) suffix1478
  | decide +kernel

theorem ok_root_9_7_4_b19_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.r T2_8.l.r T3_9.l.r T4_7.r.r T5_4.r.l suffix1478 = some suffix1479 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.r T2_8.l.r T3_9.l.r T4_7.r.r T5_4.r.l ([3726985120912982022] ++ tail) = some tail from by
      intro tail
      rfl) suffix1479
  | decide +kernel

theorem ok_root_9_7_4_b19_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.r T2_8.l.r T3_9.l.r T4_7.r.r T5_4.r.r suffix1479 = some suffix1511 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.r T2_8.l.r T3_9.l.r T4_7.r.r T5_4.r.r ([0, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 4608547113803055334, 459, 1127, 4527974407907655686, 1, 4392778814294876166, 459, 1127, 459, 1127, 459, 1127, 459, 1127, 459, 1127, 459, 459, 459, 1127, 459, 459] ++ tail) = some tail from by
      intro tail
      rfl) suffix1511
  | decide +kernel

theorem ok_root_9_7_4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.l.v).add T3_9.l.v).add T4_7.r.v).add T5_4.r.v) T1_4.r T2_8.l T3_9.l T4_7.r T5_4.r suffix1172 = some suffix1511 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_8.l T3_9.l T4_7.r T5_4.r suffix1173 = some suffix1511
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1189)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1181)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1177)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1175)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1174)
            · exact ok_root_9_7_4_b19_b0
            · exact ok_root_9_7_4_b19_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1176)
            · exact ok_root_9_7_4_b19_b2
            · exact ok_root_9_7_4_b19_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1179)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1178)
            · exact ok_root_9_7_4_b19_b4
            · exact ok_root_9_7_4_b19_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1180)
            · exact ok_root_9_7_4_b19_b6
            · exact ok_root_9_7_4_b19_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1185)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1183)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1182)
            · exact ok_root_9_7_4_b19_b8
            · exact ok_root_9_7_4_b19_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1184)
            · exact ok_root_9_7_4_b19_b10
            · exact ok_root_9_7_4_b19_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1187)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1186)
            · exact ok_root_9_7_4_b19_b12
            · exact ok_root_9_7_4_b19_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1188)
            · exact ok_root_9_7_4_b19_b14
            · exact ok_root_9_7_4_b19_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1357)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1321)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1255)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1222)
            · exact ok_root_9_7_4_b19_b16
            · exact ok_root_9_7_4_b19_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1288)
            · exact ok_root_9_7_4_b19_b18
            · exact ok_root_9_7_4_b19_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1323)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1322)
            · exact ok_root_9_7_4_b19_b20
            · exact ok_root_9_7_4_b19_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1324)
            · exact ok_root_9_7_4_b19_b22
            · exact ok_root_9_7_4_b19_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1476)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1411)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1382)
            · exact ok_root_9_7_4_b19_b24
            · exact ok_root_9_7_4_b19_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1443)
            · exact ok_root_9_7_4_b19_b26
            · exact ok_root_9_7_4_b19_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1478)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1477)
            · exact ok_root_9_7_4_b19_b28
            · exact ok_root_9_7_4_b19_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1479)
            · exact ok_root_9_7_4_b19_b30
            · exact ok_root_9_7_4_b19_b31

theorem ok_root_9_7_4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.l.v).add T3_9.r.v).add T4_7.l.v).add T5_4.l.v) T1_4.r T2_8.l T3_9.r T4_7.l T5_4.l suffix1511 = some suffix1511 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.l.v).add T3_9.r.v).add T4_7.l.v).add T5_4.l.v) T1_4.r T2_8.l T3_9.r T4_7.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1511
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay04_08
