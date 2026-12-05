import MUB6Joint.FirstArithmetic.Parts.Slab11_08.Part000

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab11_08
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_8_9_1_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_8.r.v).add T4_9.r.v).add T5_1.r.v) T1_11.r T2_8.r T3_8.r T4_9.r T5_1.r suffix1252 = some suffix1253 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_8.r.v).add T4_9.r.v).add T5_1.r.v) T1_11.r T2_8.r T3_8.r T4_9.r T5_1.r ([3799925386160441738] ++ tail) = some tail from by
      intro tail
      rfl) suffix1253
  | decide +kernel

theorem ok_root_8_9_1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_11.v).add T2_8.v).add T3_8.v).add T4_9.v).add T5_1.v) T1_11 T2_8 T3_8 T4_9 T5_1 suffix967 = some suffix1253 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_11 T2_8 T3_8 T4_9 T5_1 suffix968 = some suffix1253
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix1052)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1020)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1019)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1009)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix989)
            · exact ok_root_8_9_1_b0
            · exact ok_root_8_9_1_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1018)
            · exact ok_root_8_9_1_b2
            · exact ok_root_8_9_1_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1020)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1020)
            · exact ok_root_8_9_1_b4
            · exact ok_root_8_9_1_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1020)
            · exact ok_root_8_9_1_b6
            · exact ok_root_8_9_1_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1051)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1046)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1023)
            · exact ok_root_8_9_1_b8
            · exact ok_root_8_9_1_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1047)
            · exact ok_root_8_9_1_b10
            · exact ok_root_8_9_1_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1052)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1051)
            · exact ok_root_8_9_1_b12
            · exact ok_root_8_9_1_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1052)
            · exact ok_root_8_9_1_b14
            · exact ok_root_8_9_1_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1181)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1136)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1115)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1085)
            · exact ok_root_8_9_1_b16
            · exact ok_root_8_9_1_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1135)
            · exact ok_root_8_9_1_b18
            · exact ok_root_8_9_1_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1173)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1158)
            · exact ok_root_8_9_1_b20
            · exact ok_root_8_9_1_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1180)
            · exact ok_root_8_9_1_b22
            · exact ok_root_8_9_1_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1229)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1215)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1182)
            · exact ok_root_8_9_1_b24
            · exact ok_root_8_9_1_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1216)
            · exact ok_root_8_9_1_b26
            · exact ok_root_8_9_1_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1251)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1230)
            · exact ok_root_8_9_1_b28
            · exact ok_root_8_9_1_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1252)
            · exact ok_root_8_9_1_b30
            · exact ok_root_8_9_1_b31

theorem ok_root_8_9_2 : run_root_8_9 T5_2 suffix1253 = some suffix1494 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_9 T5_2 ([0, 4610191196684728002, 0, 4608353071658899346, 5, 0, 3463273164117985570, 3441178516820977562, 4048934226203950262, 5, 13, 3449762743393716570, 13, 3770266263712963750, 3913632611517933626, 3788201841294181882, 4373861661339159410, 3582307799700347010, 13, 1830855751241882258, 13, 5, 13, 2875, 3662530413951323130, 4140286908422953882, 13, 1596474133154782486, 13, 1813588907682438494, 0, 3252547126592386946, 5, 3307430821022930058, 3460244950220805530, 2722719654844831106, 2956897459168614474, 1615264292070758882, 5, 4609294072086289362, 5, 2597090453203868966, 4609592916637054522, 4096861228331177074, 4493388143134775554, 3246686500926003586, 5, 0, 4220475391127332546, 4608199763346752246, 4608880097663355250, 4069268219146278602, 13, 2164649605713631490, 13, 2210183224015985210, 13, 2875, 3861282533230824122, 2875, 13, 1867366679815273574, 13, 2048325603223936214, 4312869552130364554, 4609119022717952438, 4609610447440373650, 4610359777623798938, 13, 2940064345389798938, 3129240885620726738, 2624989215187802378, 13, 2875, 4596437997378087446, 2875, 13, 2875, 13, 2875, 0, 3663707858458907182, 3146409540887516666, 2038822851250755386, 3969873038886834838, 2894261189586457566, 3200566870633617154, 5, 1759797251439335594, 1822909888456562538, 1958140523994683834, 4024523542157905926, 3493617780521964618, 2372471844943959410, 5, 4376567903097683974, 3246021501891121550, 4470818399651369978, 2957914055714542858, 3110972536226137190, 2021384991371433482, 3367370241616123654, 5, 4610696558575672098, 3475782533428287730, 2661033650569501450, 2075971989889096082, 2913825031026957446, 5, 0, 5, 2948906165582435658, 4610076950009158074, 2706659517365852674, 4548332165640869378, 4574505481434830842, 3962838332248954890, 0, 4556996317025359026, 4161323086324437542, 4377494909704345578, 3584563652658730650, 3292127168352016394, 2805739718510245578, 3184041386601339290, 0, 4609188149303616538, 4609761205431443702, 4610120860741690938, 21, 13, 4008199956275343982, 3683509094508145066, 3256099878127875914, 13, 4609707685416821478, 4456865990523332634, 4610724101325546866, 13, 3426671975074571930, 13, 3148012803718855002, 4609742543128503142, 21, 21, 21, 13, 17, 4188237707574085586, 17, 13, 4610200480795689526, 21, 21, 13, 4161198518123447338, 13, 3566847611540547458, 0, 3997809549272592390, 21, 2931454734332072670, 2715229217921963570, 4286285829071101958, 3539063237385777158, 4377400664460890766, 3318650746496357190, 2787726050019505202, 2382095242477179922, 2643584790770489170, 2363992796676757106, 1, 21, 17, 17, 17, 21, 21, 17, 17, 17, 17, 4017206706999941538, 3364186285945337834, 2850695007710669210, 0, 1769648935313348378, 5, 1472674830187976850, 17, 1697855085847001546, 5, 765609637293791954, 1107883448997010242, 17, 17, 5, 17, 17, 17, 17, 17, 17, 17, 5, 2886803596103121570, 2463466335028697482, 3927134878458741858, 21, 3238084238650636074, 17, 3093969471095412906, 17, 3629897062006113890, 3157020445607437474, 3355178102804482170, 17, 2967868011565213834, 17, 2895810906800892314, 17, 3259782414376898802, 4358873117364779266, 3602313825023432642, 0, 2391407732411890130, 5, 2049133902807714506, 1724875833409599962, 2229278334201338658, 5, 2778717205574760666, 2769710349606795690, 2508500978598382042, 17, 2553537378305145426, 17, 13, 13, 2661624478567676042, 3827993719119018378] ++ tail) = some tail from by
      intro tail
      rfl) suffix1494
  | decide +kernel

theorem ok_root_8_9_3 : run_root_8_9 T5_3 suffix1494 = some suffix1495 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_9 T5_3 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1495
  | decide +kernel

theorem ok_root_8_9_4 : run_root_8_9 T5_4 suffix1495 = some suffix1495 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_9 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1495
  | decide +kernel

theorem ok_root_8_9_5 : run_root_8_9 T5_5 suffix1495 = some suffix1495 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_9 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1495
  | decide +kernel

theorem ok_root_8_9_6 : run_root_8_9 T5_6 suffix1495 = some suffix1495 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_9 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1495
  | decide +kernel

theorem ok_root_8_9_7 : run_root_8_9 T5_7 suffix1495 = some suffix1495 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_9 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1495
  | decide +kernel

theorem ok_root_8_9_8 : run_root_8_9 T5_8 suffix1495 = some suffix1495 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_9 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1495
  | decide +kernel

theorem ok_root_8_9_9 : run_root_8_9 T5_9 suffix1495 = some suffix1495 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_9 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1495
  | decide +kernel

theorem ok_root_8_9_10 : run_root_8_9 T5_10 suffix1495 = some suffix1495 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_9 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1495
  | decide +kernel

theorem ok_root_8_9_11 : run_root_8_9 T5_11 suffix1495 = some suffix1495 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_9 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1495
  | decide +kernel

theorem ok_root_8_9 : run_root_8 T4_9 suffix928 = some suffix1495 := by
  have h12 : allH [] run_root_8_9 suffix1495 = some suffix1495 := rfl
  have h11 := prepend (f := run_root_8_9) ok_root_8_9_11 h12
  have h10 := prepend (f := run_root_8_9) ok_root_8_9_10 h11
  have h9 := prepend (f := run_root_8_9) ok_root_8_9_9 h10
  have h8 := prepend (f := run_root_8_9) ok_root_8_9_8 h9
  have h7 := prepend (f := run_root_8_9) ok_root_8_9_7 h8
  have h6 := prepend (f := run_root_8_9) ok_root_8_9_6 h7
  have h5 := prepend (f := run_root_8_9) ok_root_8_9_5 h6
  have h4 := prepend (f := run_root_8_9) ok_root_8_9_4 h5
  have h3 := prepend (f := run_root_8_9) ok_root_8_9_3 h4
  have h2 := prepend (f := run_root_8_9) ok_root_8_9_2 h3
  have h1 := prepend (f := run_root_8_9) ok_root_8_9_1 h2
  have h0 := prepend (f := run_root_8_9) ok_root_8_9_0 h1
  exact h0

theorem ok_root_8_10 : run_root_8 T4_10 suffix1495 = some suffix1501 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_10 ([0, 0, 4609242466687040566, 4609479592586148602, 4610146811310349074, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1501
  | decide +kernel

theorem ok_root_8_11 : run_root_8 T4_11 suffix1501 = some suffix1501 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1501
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix638 = some suffix1501 := by
  have h12 : allH [] run_root_8 suffix1501 = some suffix1501 := rfl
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

theorem ok_root_9 : run_root T3_9 suffix1501 = some suffix1511 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([1142607506841804446, 0, 0, 0, 0, 0, 0, 0, 4429809209492609738, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1511
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix1511 = some suffix1553 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([0, 0, 34695003865264126, 21, 0, 0, 0, 421168951230036786, 0, 0, 0, 0, 5, 7284868232558554, 5, 13, 1588426320071619078, 674038158639232346, 359607803410642522, 2218973805492040494, 2606788143763535170, 5, 0, 0, 5, 13, 6802225795487114, 0, 0, 3887508453719012906, 13, 0, 0, 537505908322726886, 5, 239986952621782226, 1279619082005509762, 0, 5, 3535332117124102434, 0, 7136863514242446] ++ tail) = some tail from by
      intro tail
      rfl) suffix1553
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix1553 = some suffix1672 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([7136228371606242, 21, 21, 21, 0, 0, 0, 2686942541620415250, 13, 0, 13, 3336476835694390098, 3110694322780555642, 0, 13, 13, 3484875720904453018, 13, 3556766189066038234, 13, 3182584790983617378, 3164614372889193066, 13, 13, 0, 0, 5, 1219059428590877154, 5, 2506868925446396162, 2587819369068235650, 13, 1903792804455249714, 2238038347660392698, 2867680648674407690, 0, 5, 13, 5, 5, 13, 3512205181699192450, 3372496836880885842, 5, 13, 5, 3547934911990704466, 5, 13, 3390317720882547330, 13, 3363260938167819098, 3272850297141881298, 2768671439186000186, 0, 13, 13, 0, 0, 5, 13, 13, 13, 0, 2636185717302097898, 3243467417023674862, 13, 0, 6336394003534734, 0, 446461613101282962, 807677768094446454, 5, 0, 195285062931968086, 5, 455231868166468422, 5, 5, 510062013900738838, 986427608327516678, 5, 21, 5, 230917339804071106, 0, 5, 17, 5, 17, 5, 5, 5, 0, 9, 1612462711558140302, 5, 0, 17, 5, 6494027574425298, 789530835014383594, 78489199182870178, 1307329369722583162, 0, 2549044734492342522, 0, 9, 0, 257205348153161114, 1540238385249744722, 977288312773064042, 1999605186824517498, 21, 392682153713858746, 5974715256125370, 860510436276042042, 0, 7285633229712042] ++ tail) = some tail from by
      intro tail
      rfl) suffix1672
  | decide +kernel

theorem ok_root : top3L cfg t2cfg MUB6Joint.HintOwners.hinted ((cfg.W0.add T1_11.v).add T2_8.v) T1_11 T2_8 L3 L4 L5 suffix0 = some suffix1672 := by
  have h12 : allH [] run_root suffix1672 = some suffix1672 := rfl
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


end MUB6Joint.Seed0Native.Slab11_08
