import MUB6Joint.FirstArithmetic.Parts.Slab01_00.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab01_00
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_1.v).add T2_0.v).add v.v) T1_1 T2_0 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix7 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([1670225230326833150, 1741851828390199294, 1535705986789818366, 1733881765691452478, 1751210411653574654, 1760762325001186726, 2076138371276799998] ++ tail) = some tail from by
      intro tail
      rfl) suffix7
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix7 = some suffix11 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([1804747188595281486, 1184002505761902166, 1525968214354463750, 2435572194123721886] ++ tail) = some tail from by
      intro tail
      rfl) suffix11
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix11 = some suffix21 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([13, 5, 0, 1251997762142111038, 0, 315248106367748674, 13, 13, 13, 1214204649193200866] ++ tail) = some tail from by
      intro tail
      rfl) suffix21
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix21 = some suffix47 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([2473193928509550590, 3226987467223014814, 4033434330071046274, 3326659443482957346, 0, 0, 0, 0, 8942257406085186, 675473979987745106, 8590581415127330, 288129228097735218, 225175908132599314, 0, 54039319692577042, 0, 13, 0, 13, 0, 13, 547908641936349290, 2848262888008759986, 0, 0, 979928750997949130] ++ tail) = some tail from by
      intro tail
      rfl) suffix47
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix47 = some suffix56 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([0, 0, 0, 0, 0, 1495675434018977514, 0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix56
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix56 = some suffix76 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([0, 0, 8170268074375322, 0, 21, 21, 0, 7734904248362826, 0, 21, 21, 0, 21, 0, 21, 21, 0, 7416515930193502, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix76
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix76 = some suffix131 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([0, 0, 3563597317429129214, 4609313633393057182, 3146513027755417206, 5, 5, 0, 8557747104929634, 8108931198265138, 8311773854701026, 0, 8073884491679170, 0, 7906522560071130, 9, 21, 21, 8073858805916914, 7959535463162854, 7994590805812522, 21, 21, 21, 21, 7682535360398602, 8021477015864410, 1, 7752775204882106, 7959809808246130, 8187834294199970, 0, 2300853889743724142, 0, 7897708867823426, 21, 0, 7699981492241962, 21, 7805998448108658, 1, 21, 21, 21, 7735586687132986, 7612553045885970, 21, 21, 0, 7743184308406554, 0, 21, 3017417721822129934, 0, 4311592435803704186] ++ tail) = some tail from by
      intro tail
      rfl) suffix131
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix131 = some suffix161 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([2126389524420632334, 0, 1, 1, 1, 0, 3563676465128304638, 3906170544086511502, 1, 3726421988660908030, 3716904267926597630, 1, 3734519401787969534, 1, 1, 1, 3689681386091941806, 1, 1, 0, 2821170921666981598, 0, 2233457662899527206, 2152201084020462042, 0, 0, 772925886065737942, 0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix161
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix161 = some suffix175 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([0, 0, 0, 0, 2046828604891234310, 0, 564959859178037822, 6529890969405426, 0, 1, 0, 1911965966689476614, 7548847235212418, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix175
  | decide +kernel

noncomputable def run_root_9 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_1.v).add T2_0.v).add T3_9.v).add v.v) T1_1 T2_0 T3_9 v L5

theorem ok_root_9_0 : run_root_9 T4_0 suffix175 = some suffix175 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix175
  | decide +kernel

theorem ok_root_9_1 : run_root_9 T4_1 suffix175 = some suffix175 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix175
  | decide +kernel

theorem ok_root_9_2 : run_root_9 T4_2 suffix175 = some suffix215 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_2 ([0, 2002496544956432982, 2453387940731033610, 0, 79309971585587706, 0, 13, 21, 8021846814802534, 7620649641772610, 7735578297047586, 153122084996863634, 8451768430827770, 944115449741570454, 7128820990588058, 1462604871617222274, 764489385910474898, 0, 21, 8099306402826818, 21, 6908003636078570, 7840200466160322, 7602104634538930, 0, 1400213748962040282, 828405735149804354, 5, 0, 180080448058170542, 21, 1273478842933058402, 827692479607217278, 1762692859233834150, 0, 1344459380367563210, 2344811551396993682, 0, 7496035787459614, 630069721760275774] ++ tail) = some tail from by
      intro tail
      rfl) suffix215
  | decide +kernel

theorem ok_root_9_3 : run_root_9 T4_3 suffix215 = some suffix436 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_3 ([0, 2795076392383815686, 0, 0, 1, 8565293708305238, 1152919763367871634, 558443908591486778, 1454659207849379282, 1, 728451179525841166, 1, 1832963754422284846, 990789739957409194, 1, 2049134281952158646, 0, 8204078284891898, 21, 72054547879897450, 8757540487129778, 1089867182983931898, 828658078346684802, 331896144711665042, 9, 1192816725673091918, 836952735007016642, 270124971576416498, 116641441921161986, 1508701622628656826, 1283169660050082026, 8828927649486786, 864687786388964890, 594471370752362554, 3300791089029456014, 923233997213421582, 0, 1715869544251635834, 1283523404918053354, 17, 1868991501867080594, 2336944175263520738, 1886698012399376762, 2841768566792476082, 2373393565990205370, 5, 2688645766892960306, 0, 918731354433944330, 621493388495969242, 1517709327435393466, 1283521854972496530, 1562746289513659406, 1301537150701395046, 1905019169738242810, 1697853295098338146, 1400449389306059546, 909723541992127646, 1986083448624576866, 1679811882213350042, 2084715306059570074, 1787609242904042582, 2373393325194853122, 2112184169160760210, 432342947192437266, 21, 17, 21, 17, 738587791004359170, 468371384083667738, 1373594517962029194, 1152917775590504898, 5, 5, 1823954579004709426, 1625795873479318226, 0, 17, 0, 17, 13, 17, 2481162344409360362, 13, 2697625397181311402, 13, 1724874283891943586, 17, 0, 1938873062046048494, 1, 2777571837700215478, 2209985785447322930, 3084610611079311486, 3862542279168471118, 0, 9, 9, 1642355666754623450, 1299888074222279138, 2372601481188488498, 1931028437423728642, 9, 9, 3155142319201186922, 9, 9, 4087826769264623622, 0, 2913015328245793858, 2525459469569902282, 3772697236989108662, 3155475234817557842, 0, 5, 3120657063496128170, 5, 5, 0, 2201100983520467442, 1867860535916108594, 2715429085747615914, 2309911210319215162, 5, 2877295355592972890, 2643230796646718274, 5, 3236778754705463234, 2966535809391401298, 5, 5, 1273768367387318882, 1877997711135889346, 1544730823524252018, 5, 2093924021732121234, 9, 0, 3665864133423543370, 3692947569455183842, 4611259742264922662, 0, 3030364004780533490, 2669829744011602010, 13, 13, 3228839047313578258, 2859253606933993906, 13, 3836262048024024434, 3236962240096548754, 3646864572584346834, 13, 3827518928511309906, 3408481655613397330, 13, 2472471994198545914, 2184030322819114978, 2706659337514162290, 2454448610277349770, 2787310363308676794, 2985592063451470058, 3111340837176362890, 837666059380571002, 1562656719267564106, 2147378244398094850, 2769208003499931722, 0, 566947785884421098, 2084300219727194450, 0, 21, 1116888454196005674, 1535723493999586218, 585463922472197494, 1544431214567467786, 1905018294512491514, 999795113499507354, 1472673237200108354, 2111585700130736698, 13, 0, 9, 9, 0, 13, 9, 0, 1507664431193005150, 2039396165455919834, 2400106347740871674, 2660290519661386410, 5, 1292528840824093370, 1868893153302420314, 2111233857528552386, 0, 13, 13, 13, 13, 2885514343344122050, 13, 13, 3056980982395230674, 13, 2021672037739849986, 2265059931424832010, 13, 13, 9, 2715226380479789498, 13, 13, 819651360273849322, 1535573548738972394, 1868383255028308802, 2408779295570557418, 2291641724735208002, 1210043340693376070] ++ tail) = some tail from by
      intro tail
      rfl) suffix436
  | decide +kernel

theorem ok_root_9_4 : run_root_9 T4_4 suffix436 = some suffix440 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_4 ([0, 3227761526313780994, 0, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix440
  | decide +kernel

theorem ok_root_9_5 : run_root_9 T4_5 suffix440 = some suffix440 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix440
  | decide +kernel

theorem ok_root_9_6 : run_root_9 T4_6 suffix440 = some suffix440 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix440
  | decide +kernel

theorem ok_root_9_7 : run_root_9 T4_7 suffix440 = some suffix440 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix440
  | decide +kernel

theorem ok_root_9_8 : run_root_9 T4_8 suffix440 = some suffix440 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix440
  | decide +kernel

theorem ok_root_9_9 : run_root_9 T4_9 suffix440 = some suffix440 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix440
  | decide +kernel

theorem ok_root_9_10 : run_root_9 T4_10 suffix440 = some suffix440 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix440
  | decide +kernel

theorem ok_root_9_11 : run_root_9 T4_11 suffix440 = some suffix440 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix440
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix175 = some suffix440 := by
  have h12 : allH [] run_root_9 suffix440 = some suffix440 := rfl
  have h11 := prepend (f := run_root_9) ok_root_9_11 h12
  have h10 := prepend (f := run_root_9) ok_root_9_10 h11
  have h9 := prepend (f := run_root_9) ok_root_9_9 h10
  have h8 := prepend (f := run_root_9) ok_root_9_8 h9
  have h7 := prepend (f := run_root_9) ok_root_9_7 h8
  have h6 := prepend (f := run_root_9) ok_root_9_6 h7
  have h5 := prepend (f := run_root_9) ok_root_9_5 h6
  have h4 := prepend (f := run_root_9) ok_root_9_4 h5
  have h3 := prepend (f := run_root_9) ok_root_9_3 h4
  have h2 := prepend (f := run_root_9) ok_root_9_2 h3
  have h1 := prepend (f := run_root_9) ok_root_9_1 h2
  have h0 := prepend (f := run_root_9) ok_root_9_0 h1
  exact h0

theorem ok_root_10 : run_root T3_10 suffix440 = some suffix479 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([5, 0, 0, 0, 0, 2517104996126825426, 2112184649970130054, 2283118309795552178, 2571551905511931150, 5, 2777741402618993322, 3647216948497881410, 3084328035504429658, 1526681694839512214, 17, 2778285682857089738, 0, 1932040364588547058, 2166007127423818546, 2174979142373640914, 2579784938635139818, 2760033677978761818, 13, 1463666235479931934, 1697852746004986842, 1769910417369111354, 1986083654187023438, 5, 2490081583273671434, 2400044775090076370, 5, 0, 0, 3056783070047135898, 0, 13, 2651700996166904234, 13, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix479
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix479 = some suffix487 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([5, 2471577302002048958, 2742048478078180670, 2976402389994576602, 2760220604622815150, 2391407362432441590, 2985882616307784354, 1634241790642359758] ++ tail) = some tail from by
      intro tail
      rfl) suffix487
  | decide +kernel

theorem ok_root : top3L cfg t2cfg MUB6Joint.HintOwners.hinted ((cfg.W0.add T1_1.v).add T2_0.v) T1_1 T2_0 L3 L4 L5 suffix0 = some suffix487 := by
  have h12 : allH [] run_root suffix487 = some suffix487 := rfl
  have h11 := prepend (f := run_root) ok_root_11 h12
  have h10 := prepend (f := run_root) ok_root_10 h11
  have h9 := prepend (f := run_root) ok_root_9 h10
  have h8 := prepend (f := run_root) ok_root_8 h9
  have h7 := prepend (f := run_root) ok_root_7 h8
  have h6 := prepend (f := run_root) ok_root_6 h7
  have h5 := prepend (f := run_root) ok_root_5 h6
  have h4 := prepend (f := run_root) ok_root_4 h5
  have h3 := prepend (f := run_root) ok_root_3 h4
  have h2 := prepend (f := run_root) ok_root_2 h3
  have h1 := prepend (f := run_root) ok_root_1 h2
  have h0 := prepend (f := run_root) ok_root_0 h1
  exact h0


end MUB6Joint.Seed0Native.Slab01_00
