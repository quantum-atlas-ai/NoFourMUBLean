import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell01_10.Part004

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay01_10
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_1_8_7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.r.v).add T3_1.r.v).add T4_8.l.v).add T5_7.r.v) T1_1.r T2_10.r T3_1.r T4_8.l T5_7.r suffix6751 = some suffix6752 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.r.v).add T3_1.r.v).add T4_8.l.v).add T5_7.r.v) T1_1.r T2_10.r T3_1.r T4_8.l T5_7.r ([2098684850854447170] ++ tail) = some tail from by
      intro tail
      rfl) suffix6752
  | decide +kernel

theorem ok_root_1_8_7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.r.v).add T3_1.r.v).add T4_8.r.v).add T5_7.l.v) T1_1.r T2_10.r T3_1.r T4_8.r T5_7.l suffix6752 = some suffix6854 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.r.v).add T3_1.r.v).add T4_8.r.v).add T5_7.l.v) T1_1.r T2_10.r T3_1.r T4_8.r T5_7.l ([0, 2981390683562574374, 2567059290102260858, 0, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 0, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 1603290142099427510, 1324066655889224550, 1270481286124188350, 0, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 2846282526927463422, 17, 4129871224104490410, 0, 187, 187, 187, 187, 187, 187, 187, 187, 1071, 1071, 1071, 187, 187, 187, 187, 1756412194195927766, 1549246370793460954, 1324075880740926470, 1094383143017256458, 2810253730159789202, 1702368947375051622, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix6854
  | decide +kernel

theorem ok_root_1_8_7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.r.v).add T3_1.r.v).add T4_8.r.v).add T5_7.r.v) T1_1.r T2_10.r T3_1.r T4_8.r T5_7.r suffix6854 = some suffix6955 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.r.v).add T3_1.r.v).add T4_8.r.v).add T5_7.r.v) T1_1.r T2_10.r T3_1.r T4_8.r T5_7.r ([0, 2269821525633427002, 17, 0, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 0, 17, 3053447191476487754, 17, 1792440274613388458, 17, 187, 1432152321477850642, 17, 17, 187, 17, 17, 17, 187, 17, 1139418839180023138, 995303470673549010, 0, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 355792624033527802, 17, 0, 187, 17, 187, 187, 187, 187, 187, 17, 17, 950267680155678594, 869202672190077074, 2504008783624521234, 17, 1477188759785174314, 1297044611439646346, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix6955
  | decide +kernel

theorem ok_root_1_8_7 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_10.v).add T3_1.v).add T4_8.v).add T5_7.v) T1_1 T2_10 T3_1 T4_8 T5_7 suffix818 = some suffix6955 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_1 T2_10 T3_1 T4_8 T5_7 suffix819 = some suffix6955
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6494)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4176)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1864)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1048)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix976)
            · exact ok_root_1_8_7_b0
            · exact ok_root_1_8_7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1563)
            · exact ok_root_1_8_7_b2
            · exact ok_root_1_8_7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2312)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2139)
            · exact ok_root_1_8_7_b4
            · exact ok_root_1_8_7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3258)
            · exact ok_root_1_8_7_b6
            · exact ok_root_1_8_7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4806)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4260)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4257)
            · exact ok_root_1_8_7_b8
            · exact ok_root_1_8_7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4688)
            · exact ok_root_1_8_7_b10
            · exact ok_root_1_8_7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4990)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4958)
            · exact ok_root_1_8_7_b12
            · exact ok_root_1_8_7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5908)
            · exact ok_root_1_8_7_b14
            · exact ok_root_1_8_7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6734)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6515)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6496)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6495)
            · exact ok_root_1_8_7_b16
            · exact ok_root_1_8_7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6506)
            · exact ok_root_1_8_7_b18
            · exact ok_root_1_8_7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6519)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6516)
            · exact ok_root_1_8_7_b20
            · exact ok_root_1_8_7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6590)
            · exact ok_root_1_8_7_b22
            · exact ok_root_1_8_7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6750)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6735)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6735)
            · exact ok_root_1_8_7_b24
            · exact ok_root_1_8_7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6745)
            · exact ok_root_1_8_7_b26
            · exact ok_root_1_8_7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6752)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6751)
            · exact ok_root_1_8_7_b28
            · exact ok_root_1_8_7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6854)
            · exact ok_root_1_8_7_b30
            · exact ok_root_1_8_7_b31

theorem ok_root_1_8_8 : run_root_1_8 T5_8 suffix6955 = some suffix7001 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_8 T5_8 ([0, 2044806424653360206, 1477880826163834510, 847342205062408590, 0, 5676042781072106, 6423735794723818, 21, 21, 4994251191917606, 6027808454221102, 5861447216462258, 6318766383307370, 94582940493936978, 5540021351009002, 5650517471877178, 21, 887216216801909162, 4721933265534030, 5188808529688754, 5799981981366682, 2098683167759609254, 1224986093765655290, 0, 5460357291474638, 5496460895787594, 6072510054652682, 1360094048566643162, 689057781175663686, 4590785957427538, 5373448762595906, 4828176894769938, 2008612155000703962, 0, 535935961807866074, 5531950763956202, 1630310249840535530, 1206971979398826306, 355792469750241090, 4969103957088362, 689058842296964842, 0, 1603288583096723842, 256713243294710010, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix7001
  | decide +kernel

theorem ok_root_1_8_9 : run_root_1_8 T5_9 suffix7001 = some suffix7002 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_8 T5_9 ([4579856686865998] ++ tail) = some tail from by
      intro tail
      rfl) suffix7002
  | decide +kernel

theorem ok_root_1_8_10 : run_root_1_8 T5_10 suffix7002 = some suffix7002 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_8 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7002
  | decide +kernel

theorem ok_root_1_8_11 : run_root_1_8 T5_11 suffix7002 = some suffix7002 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_8 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7002
  | decide +kernel

theorem ok_root_1_8 : run_root_1 T4_8 suffix52 = some suffix7002 := by
  have h12 : allH [] run_root_1_8 suffix7002 = some suffix7002 := rfl
  have h11 := prepend (f := run_root_1_8) ok_root_1_8_11 h12
  have h10 := prepend (f := run_root_1_8) ok_root_1_8_10 h11
  have h9 := prepend (f := run_root_1_8) ok_root_1_8_9 h10
  have h8 := prepend (f := run_root_1_8) ok_root_1_8_8 h9
  have h7 := prepend (f := run_root_1_8) ok_root_1_8_7 h8
  have h6 := prepend (f := run_root_1_8) ok_root_1_8_6 h7
  have h5 := prepend (f := run_root_1_8) ok_root_1_8_5 h6
  have h4 := prepend (f := run_root_1_8) ok_root_1_8_4 h5
  have h3 := prepend (f := run_root_1_8) ok_root_1_8_3 h4
  have h2 := prepend (f := run_root_1_8) ok_root_1_8_2 h3
  have h1 := prepend (f := run_root_1_8) ok_root_1_8_1 h2
  have h0 := prepend (f := run_root_1_8) ok_root_1_8_0 h1
  exact h0

noncomputable def run_root_1_9 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_10.v).add T3_1.v).add T4_9.v).add v.v) T1_1 T2_10 T3_1 T4_9 v

theorem ok_root_1_9_0 : run_root_1_9 T5_0 suffix7002 = some suffix7002 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_9 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7002
  | decide +kernel

theorem ok_root_1_9_1 : run_root_1_9 T5_1 suffix7002 = some suffix7002 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_9 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7002
  | decide +kernel

theorem ok_root_1_9_2 : run_root_1_9 T5_2 suffix7002 = some suffix7002 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_9 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7002
  | decide +kernel

theorem ok_root_1_9_3 : run_root_1_9 T5_3 suffix7002 = some suffix7002 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_9 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7002
  | decide +kernel

theorem ok_root_1_9_4 : run_root_1_9 T5_4 suffix7002 = some suffix7002 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_9 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7002
  | decide +kernel

theorem ok_root_1_9_5 : run_root_1_9 T5_5 suffix7002 = some suffix7002 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_9 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7002
  | decide +kernel

theorem ok_root_1_9_6 : run_root_1_9 T5_6 suffix7002 = some suffix7029 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_9 T5_6 ([0, 0, 5, 5, 4151682764099295890, 4195949412423309434, 0, 3247093493235259818, 2958335308410677850, 1291458917446379890, 4007525184251631386, 0, 4512216877958708302, 9, 4574137379903773058, 4609867126407609018, 4079282955002846066, 0, 2759710697517001410, 9, 9, 3619560263957559522, 1272772313605818306, 3236226323892046346, 3218721918388759218, 4527835897529374986, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix7029
  | decide +kernel

theorem ok_root_1_9_7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_1.l.v).add T4_9.l.v).add T5_7.l.v) T1_1.l T2_10.l T3_1.l T4_9.l T5_7.l suffix7030 = some suffix7143 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_1.l.v).add T4_9.l.v).add T5_7.l.v) T1_1.l T2_10.l T3_1.l T4_9.l T5_7.l ([0, 5, 2169546248070110066, 0, 567, 567, 5, 5, 3665926287551184630, 567, 567, 567, 5, 187, 567, 5, 4151176469986417362, 4133091393646107570, 0, 5, 4178676887389740262, 3882099224166293078, 3719969568844816078, 4223800870162144534, 4214837496745303438, 1071, 1071, 3382199759732719350, 187, 187, 187, 5, 4340366893090085770, 187, 187, 187, 3944964841042615918, 0, 4169722318647467358, 4160758936632303062, 3557839904933396294, 1419, 3346170885555273486, 3184041256003608414, 4205874123328462342, 1419, 1071, 1419, 3238084520108965710, 3102976471158407070, 187, 1419, 187, 187, 5, 3773871821053501214, 4340384193260297294, 1419, 5, 187, 187, 3873021415733075782, 3765005238742867966, 3809593755544067174, 3584510264868871678, 5, 0, 567, 187, 187, 187, 5, 4141483240655428154, 0, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 0, 187, 187, 187, 187, 187, 187, 187, 187, 5, 5, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 5, 3682661865097272178] ++ tail) = some tail from by
      intro tail
      rfl) suffix7143
  | decide +kernel

theorem ok_root_1_9_7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_1.l.v).add T4_9.l.v).add T5_7.r.v) T1_1.l T2_10.l T3_1.l T4_9.l T5_7.r suffix7143 = some suffix7204 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_1.l.v).add T4_9.l.v).add T5_7.r.v) T1_1.l T2_10.l T3_1.l T4_9.l T5_7.r ([0, 0, 567, 567, 567, 5, 567, 567, 2471460905817530366, 0, 1419, 1419, 1419, 1419, 1419, 3674915594064388094, 1419, 1419, 1419, 1419, 2597143872124297214, 0, 567, 567, 5, 567, 567, 5, 5, 5, 187, 4330211891012966930, 2992827781596847406, 4132299814832446242, 0, 1419, 4438860759014841210, 187, 1419, 3962222682149231950, 3899224874928840214, 1419, 1419, 187, 1419, 1419, 1419, 5, 5, 187, 4456189389285890674, 187, 5, 4609390915570686450, 4609329214146034242, 187, 1419, 187, 1419, 3325521922678071222, 3461870876608175342] ++ tail) = some tail from by
      intro tail
      rfl) suffix7204
  | decide +kernel

theorem ok_root_1_9_7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_1.l.v).add T4_9.r.v).add T5_7.l.v) T1_1.l T2_10.l T3_1.l T4_9.r T5_7.l suffix7204 = some suffix7205 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_1.l.v).add T4_9.r.v).add T5_7.l.v) T1_1.l T2_10.l T3_1.l T4_9.r T5_7.l ([3290910974390835858] ++ tail) = some tail from by
      intro tail
      rfl) suffix7205
  | decide +kernel

theorem ok_root_1_9_7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_1.l.v).add T4_9.r.v).add T5_7.r.v) T1_1.l T2_10.l T3_1.l T4_9.r T5_7.r suffix7205 = some suffix7205 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_1.l.v).add T4_9.r.v).add T5_7.r.v) T1_1.l T2_10.l T3_1.l T4_9.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7205
  | decide +kernel

theorem ok_root_1_9_7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_1.r.v).add T4_9.l.v).add T5_7.l.v) T1_1.l T2_10.l T3_1.r T4_9.l T5_7.l suffix7205 = some suffix7442 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_1.r.v).add T4_9.l.v).add T5_7.l.v) T1_1.l T2_10.l T3_1.r T4_9.l T5_7.l ([0, 0, 2346346268807134718, 2562431089990679958, 2283146374802484710, 1174786787980274718, 918020096698707030, 187, 187, 187, 187, 187, 0, 567, 567, 567, 567, 567, 567, 567, 567, 567, 187, 567, 567, 567, 187, 187, 5, 567, 187, 187, 764976891385195654, 567, 1634760708590591486, 8074268024531434, 7471358450453058, 0, 2436180835562630526, 187, 2256001623146196430, 1201720407634463782, 990007296222669926, 1210771432735468702, 1071, 1071, 2192845726786497966, 1071, 1071, 1264753038432914590, 187, 187, 187, 187, 187, 187, 187, 187, 2688391133478808966, 187, 187, 187, 187, 0, 2012763314342817310, 567, 2066824059107634694, 1886653694323797566, 791813771196066982, 567, 1035104701938724046, 872948761434148094, 1071, 1071, 2039705738680020454, 1895581754511224358, 1071, 1071, 1116116692903455950, 980991137666174206, 187, 187, 187, 2075963079498411718, 187, 187, 187, 567, 187, 187, 187, 2057807977860468382, 187, 187, 187, 187, 2453931952576818262, 1814359241429282198, 422092923248405138, 7392244767144746, 269097748554017870, 0, 187, 187, 187, 187, 0, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 2057800436810783822, 151640242349893202, 0, 567, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 0, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 0, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 3129718651159059458, 1515966699071872354, 0, 187, 187, 187, 187, 187, 187, 0, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 7524418056882954] ++ tail) = some tail from by
      intro tail
      rfl) suffix7442
  | decide +kernel

theorem ok_root_1_9_7_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_9.l.l.v).add T5_7.r.l.v) T1_1.l.l T2_10.l.l T3_1.r.l T4_9.l.l T5_7.r.l suffix7443 = some suffix7463 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_9.l.l.v).add T5_7.r.l.v) T1_1.l.l T2_10.l.l T3_1.r.l T4_9.l.l T5_7.r.l ([0, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567] ++ tail) = some tail from by
      intro tail
      rfl) suffix7463
  | decide +kernel

theorem ok_root_1_9_7_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_9.l.l.v).add T5_7.r.r.v) T1_1.l.l T2_10.l.l T3_1.r.l T4_9.l.l T5_7.r.r suffix7463 = some suffix7468 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_9.l.l.v).add T5_7.r.r.v) T1_1.l.l T2_10.l.l T3_1.r.l T4_9.l.l T5_7.r.r ([0, 567, 567, 567, 567] ++ tail) = some tail from by
      intro tail
      rfl) suffix7468
  | decide +kernel

theorem ok_root_1_9_7_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_9.l.r.v).add T5_7.r.l.v) T1_1.l.l T2_10.l.l T3_1.r.l T4_9.l.r T5_7.r.l suffix7468 = some suffix7468 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_9.l.r.v).add T5_7.r.l.v) T1_1.l.l T2_10.l.l T3_1.r.l T4_9.l.r T5_7.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7468
  | decide +kernel

theorem ok_root_1_9_7_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_9.l.r.v).add T5_7.r.r.v) T1_1.l.l T2_10.l.l T3_1.r.l T4_9.l.r T5_7.r.r suffix7468 = some suffix7468 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_9.l.r.v).add T5_7.r.r.v) T1_1.l.l T2_10.l.l T3_1.r.l T4_9.l.r T5_7.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7468
  | decide +kernel

theorem ok_root_1_9_7_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_9.l.l.v).add T5_7.r.l.v) T1_1.l.l T2_10.l.l T3_1.r.r T4_9.l.l T5_7.r.l suffix7468 = some suffix7469 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_9.l.l.v).add T5_7.r.l.v) T1_1.l.l T2_10.l.l T3_1.r.r T4_9.l.l T5_7.r.l ([7154506235013746] ++ tail) = some tail from by
      intro tail
      rfl) suffix7469
  | decide +kernel

theorem ok_root_1_9_7_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_9.l.l.v).add T5_7.r.r.v) T1_1.l.l T2_10.l.l T3_1.r.r T4_9.l.l T5_7.r.r suffix7469 = some suffix7470 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_9.l.l.v).add T5_7.r.r.v) T1_1.l.l T2_10.l.l T3_1.r.r T4_9.l.l T5_7.r.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix7470
  | decide +kernel

theorem ok_root_1_9_7_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_9.l.r.v).add T5_7.r.l.v) T1_1.l.l T2_10.l.l T3_1.r.r T4_9.l.r T5_7.r.l suffix7470 = some suffix7470 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_9.l.r.v).add T5_7.r.l.v) T1_1.l.l T2_10.l.l T3_1.r.r T4_9.l.r T5_7.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7470
  | decide +kernel

theorem ok_root_1_9_7_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_9.l.r.v).add T5_7.r.r.v) T1_1.l.l T2_10.l.l T3_1.r.r T4_9.l.r T5_7.r.r suffix7470 = some suffix7470 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_9.l.r.v).add T5_7.r.r.v) T1_1.l.l T2_10.l.l T3_1.r.r T4_9.l.r T5_7.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7470
  | decide +kernel

theorem ok_root_1_9_7_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_9.l.l.v).add T5_7.r.l.v) T1_1.l.l T2_10.l.r T3_1.r.l T4_9.l.l T5_7.r.l suffix7470 = some suffix7501 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_9.l.l.v).add T5_7.r.l.v) T1_1.l.l T2_10.l.r T3_1.r.l T4_9.l.l T5_7.r.l ([0, 567, 567, 1724506532732399214, 567, 567, 567, 567, 1419, 1419, 1760464952417291870, 567, 567, 845874369931971878, 710748814694681942, 567, 567, 567, 567, 567, 567, 567, 567, 1419, 1419, 1419, 1419, 187, 567, 1419, 567] ++ tail) = some tail from by
      intro tail
      rfl) suffix7501
  | decide +kernel

theorem ok_root_1_9_7_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_9.l.l.v).add T5_7.r.r.v) T1_1.l.l T2_10.l.r T3_1.r.l T4_9.l.l T5_7.r.r suffix7501 = some suffix7512 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_9.l.l.v).add T5_7.r.r.v) T1_1.l.l T2_10.l.r T3_1.r.l T4_9.l.l T5_7.r.r ([0, 567, 567, 567, 567, 567, 567, 1419, 567, 567, 567] ++ tail) = some tail from by
      intro tail
      rfl) suffix7512
  | decide +kernel

theorem ok_root_1_9_7_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_9.l.r.v).add T5_7.r.l.v) T1_1.l.l T2_10.l.r T3_1.r.l T4_9.l.r T5_7.r.l suffix7512 = some suffix7513 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_9.l.r.v).add T5_7.r.l.v) T1_1.l.l T2_10.l.r T3_1.r.l T4_9.l.r T5_7.r.l ([1044173353584955190] ++ tail) = some tail from by
      intro tail
      rfl) suffix7513
  | decide +kernel

theorem ok_root_1_9_7_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_9.l.r.v).add T5_7.r.r.v) T1_1.l.l T2_10.l.r T3_1.r.l T4_9.l.r T5_7.r.r suffix7513 = some suffix7513 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_9.l.r.v).add T5_7.r.r.v) T1_1.l.l T2_10.l.r T3_1.r.l T4_9.l.r T5_7.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7513
  | decide +kernel

theorem ok_root_1_9_7_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_9.l.l.v).add T5_7.r.l.v) T1_1.l.l T2_10.l.r T3_1.r.r T4_9.l.l T5_7.r.l suffix7513 = some suffix7514 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_9.l.l.v).add T5_7.r.l.v) T1_1.l.l T2_10.l.r T3_1.r.r T4_9.l.l T5_7.r.l ([7066583678597930] ++ tail) = some tail from by
      intro tail
      rfl) suffix7514
  | decide +kernel

theorem ok_root_1_9_7_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_9.l.l.v).add T5_7.r.r.v) T1_1.l.l T2_10.l.r T3_1.r.r T4_9.l.l T5_7.r.r suffix7514 = some suffix7515 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_9.l.l.v).add T5_7.r.r.v) T1_1.l.l T2_10.l.r T3_1.r.r T4_9.l.l T5_7.r.r ([6864140734827298] ++ tail) = some tail from by
      intro tail
      rfl) suffix7515
  | decide +kernel

theorem ok_root_1_9_7_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_9.l.r.v).add T5_7.r.l.v) T1_1.l.l T2_10.l.r T3_1.r.r T4_9.l.r T5_7.r.l suffix7515 = some suffix7516 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_9.l.r.v).add T5_7.r.l.v) T1_1.l.l T2_10.l.r T3_1.r.r T4_9.l.r T5_7.r.l ([7585436690918486] ++ tail) = some tail from by
      intro tail
      rfl) suffix7516
  | decide +kernel

theorem ok_root_1_9_7_b5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_9.l.r.v).add T5_7.r.r.v) T1_1.l.l T2_10.l.r T3_1.r.r T4_9.l.r T5_7.r.r suffix7516 = some suffix7517 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_9.l.r.v).add T5_7.r.r.v) T1_1.l.l T2_10.l.r T3_1.r.r T4_9.l.r T5_7.r.r ([7295054413425658] ++ tail) = some tail from by
      intro tail
      rfl) suffix7517
  | decide +kernel

theorem ok_root_1_9_7_b5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_9.l.l.v).add T5_7.r.l.v) T1_1.l.r T2_10.l.l T3_1.r.l T4_9.l.l T5_7.r.l suffix7517 = some suffix7542 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_9.l.l.v).add T5_7.r.l.v) T1_1.l.r T2_10.l.l T3_1.r.l T4_9.l.l T5_7.r.l ([0, 567, 567, 567, 567, 187, 567, 567, 567, 187, 567, 567, 567, 567, 567, 567, 567, 187, 567, 187, 567, 187, 567, 187, 567] ++ tail) = some tail from by
      intro tail
      rfl) suffix7542
  | decide +kernel

theorem ok_root_1_9_7_b5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_9.l.l.v).add T5_7.r.r.v) T1_1.l.r T2_10.l.l T3_1.r.l T4_9.l.l T5_7.r.r suffix7542 = some suffix7558 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_9.l.l.v).add T5_7.r.r.v) T1_1.l.r T2_10.l.l T3_1.r.l T4_9.l.l T5_7.r.r ([0, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567] ++ tail) = some tail from by
      intro tail
      rfl) suffix7558
  | decide +kernel

theorem ok_root_1_9_7_b5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_9.l.r.v).add T5_7.r.l.v) T1_1.l.r T2_10.l.l T3_1.r.l T4_9.l.r T5_7.r.l suffix7558 = some suffix7559 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_9.l.r.v).add T5_7.r.l.v) T1_1.l.r T2_10.l.l T3_1.r.l T4_9.l.r T5_7.r.l ([359970014679597054] ++ tail) = some tail from by
      intro tail
      rfl) suffix7559
  | decide +kernel

theorem ok_root_1_9_7_b5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_9.l.r.v).add T5_7.r.r.v) T1_1.l.r T2_10.l.l T3_1.r.l T4_9.l.r T5_7.r.r suffix7559 = some suffix7560 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_9.l.r.v).add T5_7.r.r.v) T1_1.l.r T2_10.l.l T3_1.r.l T4_9.l.r T5_7.r.r ([7611448223608438] ++ tail) = some tail from by
      intro tail
      rfl) suffix7560
  | decide +kernel

theorem ok_root_1_9_7_b5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_9.l.l.v).add T5_7.r.l.v) T1_1.l.r T2_10.l.l T3_1.r.r T4_9.l.l T5_7.r.l suffix7560 = some suffix7584 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_9.l.l.v).add T5_7.r.l.v) T1_1.l.r T2_10.l.l T3_1.r.r T4_9.l.l T5_7.r.l ([0, 567, 567, 567, 567, 187, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 187, 567, 187, 567, 187, 567, 567, 567] ++ tail) = some tail from by
      intro tail
      rfl) suffix7584
  | decide +kernel

theorem ok_root_1_9_7_b5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_9.l.l.v).add T5_7.r.r.v) T1_1.l.r T2_10.l.l T3_1.r.r T4_9.l.l T5_7.r.r suffix7584 = some suffix7597 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_9.l.l.v).add T5_7.r.r.v) T1_1.l.r T2_10.l.l T3_1.r.r T4_9.l.l T5_7.r.r ([0, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567] ++ tail) = some tail from by
      intro tail
      rfl) suffix7597
  | decide +kernel

theorem ok_root_1_9_7_b5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_9.l.r.v).add T5_7.r.l.v) T1_1.l.r T2_10.l.l T3_1.r.r T4_9.l.r T5_7.r.l suffix7597 = some suffix7598 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_9.l.r.v).add T5_7.r.l.v) T1_1.l.r T2_10.l.l T3_1.r.r T4_9.l.r T5_7.r.l ([7224982487345714] ++ tail) = some tail from by
      intro tail
      rfl) suffix7598
  | decide +kernel

theorem ok_root_1_9_7_b5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_9.l.r.v).add T5_7.r.r.v) T1_1.l.r T2_10.l.l T3_1.r.r T4_9.l.r T5_7.r.r suffix7598 = some suffix7599 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_9.l.r.v).add T5_7.r.r.v) T1_1.l.r T2_10.l.l T3_1.r.r T4_9.l.r T5_7.r.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix7599
  | decide +kernel

theorem ok_root_1_9_7_b5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_9.l.l.v).add T5_7.r.l.v) T1_1.l.r T2_10.l.r T3_1.r.l T4_9.l.l T5_7.r.l suffix7599 = some suffix7632 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_9.l.l.v).add T5_7.r.l.v) T1_1.l.r T2_10.l.r T3_1.r.l T4_9.l.l T5_7.r.l ([0, 187, 567, 187, 567, 187, 567, 187, 567, 187, 1419, 187, 1419, 187, 187, 187, 567, 187, 187, 187, 1145720693917290494, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187] ++ tail) = some tail from by
      intro tail
      rfl) suffix7632
  | decide +kernel

theorem ok_root_1_9_7_b5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_9.l.l.v).add T5_7.r.r.v) T1_1.l.r T2_10.l.r T3_1.r.l T4_9.l.l T5_7.r.r suffix7632 = some suffix7662 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_9.l.l.v).add T5_7.r.r.v) T1_1.l.r T2_10.l.r T3_1.r.l T4_9.l.l T5_7.r.r ([0, 567, 567, 567, 567, 567, 567, 567, 1419, 1419, 1419, 567, 567, 567, 567, 567, 1910217967640952830, 1123123024234053630, 567, 567, 567, 567, 1419, 2297245892913311742, 1419, 2137302215114723326, 567, 567, 567, 956265404241793022] ++ tail) = some tail from by
      intro tail
      rfl) suffix7662
  | decide +kernel

theorem ok_root_1_9_7_b5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_9.l.r.v).add T5_7.r.l.v) T1_1.l.r T2_10.l.r T3_1.r.l T4_9.l.r T5_7.r.l suffix7662 = some suffix7678 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_9.l.r.v).add T5_7.r.l.v) T1_1.l.r T2_10.l.r T3_1.r.l T4_9.l.r T5_7.r.l ([0, 2283321910165880766, 530763279533280566, 567, 2256150795950018486, 1419, 701803231040695622, 521641653759921566, 5, 5, 187, 488815860782227454, 187, 1551070803243016190, 187, 997295728693334014] ++ tail) = some tail from by
      intro tail
      rfl) suffix7678
  | decide +kernel

theorem ok_root_1_9_7_b5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_9.l.r.v).add T5_7.r.r.v) T1_1.l.r T2_10.l.r T3_1.r.l T4_9.l.r T5_7.r.r suffix7678 = some suffix7679 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_9.l.r.v).add T5_7.r.r.v) T1_1.l.r T2_10.l.r T3_1.r.l T4_9.l.r T5_7.r.r ([241516981593591806] ++ tail) = some tail from by
      intro tail
      rfl) suffix7679
  | decide +kernel

theorem ok_root_1_9_7_b5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_9.l.l.v).add T5_7.r.l.v) T1_1.l.r T2_10.l.r T3_1.r.r T4_9.l.l T5_7.r.l suffix7679 = some suffix7712 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_9.l.l.v).add T5_7.r.l.v) T1_1.l.r T2_10.l.r T3_1.r.r T4_9.l.l T5_7.r.l ([0, 187, 567, 187, 567, 187, 567, 567, 567, 187, 187, 187, 567, 187, 567, 187, 567, 187, 187, 187, 187, 187, 187, 187, 567, 187, 187, 187, 187, 187, 187, 187, 187] ++ tail) = some tail from by
      intro tail
      rfl) suffix7712
  | decide +kernel

theorem ok_root_1_9_7_b5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_9.l.l.v).add T5_7.r.r.v) T1_1.l.r T2_10.l.r T3_1.r.r T4_9.l.l T5_7.r.r suffix7712 = some suffix7744 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_9.l.l.v).add T5_7.r.r.v) T1_1.l.r T2_10.l.r T3_1.r.r T4_9.l.l T5_7.r.r ([0, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567] ++ tail) = some tail from by
      intro tail
      rfl) suffix7744
  | decide +kernel

theorem ok_root_1_9_7_b5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_9.l.r.v).add T5_7.r.l.v) T1_1.l.r T2_10.l.r T3_1.r.r T4_9.l.r T5_7.r.l suffix7744 = some suffix7745 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_9.l.r.v).add T5_7.r.l.v) T1_1.l.r T2_10.l.r T3_1.r.r T4_9.l.r T5_7.r.l ([16598224412941922] ++ tail) = some tail from by
      intro tail
      rfl) suffix7745
  | decide +kernel

theorem ok_root_1_9_7_b5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_9.l.r.v).add T5_7.r.r.v) T1_1.l.r T2_10.l.r T3_1.r.r T4_9.l.r T5_7.r.r suffix7745 = some suffix7746 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_9.l.r.v).add T5_7.r.r.v) T1_1.l.r T2_10.l.r T3_1.r.r T4_9.l.r T5_7.r.r ([6899385311800098] ++ tail) = some tail from by
      intro tail
      rfl) suffix7746
  | decide +kernel

theorem ok_root_1_9_7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_1.r.v).add T4_9.l.v).add T5_7.r.v) T1_1.l T2_10.l T3_1.r T4_9.l T5_7.r suffix7442 = some suffix7746 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_10.l T3_1.r T4_9.l T5_7.r suffix7443 = some suffix7746
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7517)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7470)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7468)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7468)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7463)
            · exact ok_root_1_9_7_b5_b0
            · exact ok_root_1_9_7_b5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7468)
            · exact ok_root_1_9_7_b5_b2
            · exact ok_root_1_9_7_b5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7470)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7469)
            · exact ok_root_1_9_7_b5_b4
            · exact ok_root_1_9_7_b5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7470)
            · exact ok_root_1_9_7_b5_b6
            · exact ok_root_1_9_7_b5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7513)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7512)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7501)
            · exact ok_root_1_9_7_b5_b8
            · exact ok_root_1_9_7_b5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7513)
            · exact ok_root_1_9_7_b5_b10
            · exact ok_root_1_9_7_b5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7515)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7514)
            · exact ok_root_1_9_7_b5_b12
            · exact ok_root_1_9_7_b5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7516)
            · exact ok_root_1_9_7_b5_b14
            · exact ok_root_1_9_7_b5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7599)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7560)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7558)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7542)
            · exact ok_root_1_9_7_b5_b16
            · exact ok_root_1_9_7_b5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7559)
            · exact ok_root_1_9_7_b5_b18
            · exact ok_root_1_9_7_b5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7597)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7584)
            · exact ok_root_1_9_7_b5_b20
            · exact ok_root_1_9_7_b5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7598)
            · exact ok_root_1_9_7_b5_b22
            · exact ok_root_1_9_7_b5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7679)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7662)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7632)
            · exact ok_root_1_9_7_b5_b24
            · exact ok_root_1_9_7_b5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7678)
            · exact ok_root_1_9_7_b5_b26
            · exact ok_root_1_9_7_b5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7744)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7712)
            · exact ok_root_1_9_7_b5_b28
            · exact ok_root_1_9_7_b5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7745)
            · exact ok_root_1_9_7_b5_b30
            · exact ok_root_1_9_7_b5_b31

theorem ok_root_1_9_7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_1.r.v).add T4_9.r.v).add T5_7.l.v) T1_1.l T2_10.l T3_1.r T4_9.r T5_7.l suffix7746 = some suffix7747 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_1.r.v).add T4_9.r.v).add T5_7.l.v) T1_1.l T2_10.l T3_1.r T4_9.r T5_7.l ([1904432569751969278] ++ tail) = some tail from by
      intro tail
      rfl) suffix7747
  | decide +kernel

theorem ok_root_1_9_7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_1.r.v).add T4_9.r.v).add T5_7.r.v) T1_1.l T2_10.l T3_1.r T4_9.r T5_7.r suffix7747 = some suffix7748 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_1.r.v).add T4_9.r.v).add T5_7.r.v) T1_1.l T2_10.l T3_1.r T4_9.r T5_7.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix7748
  | decide +kernel

theorem ok_root_1_9_7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.r.v).add T3_1.l.v).add T4_9.l.v).add T5_7.l.v) T1_1.l T2_10.r T3_1.l T4_9.l T5_7.l suffix7748 = some suffix7833 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.r.v).add T3_1.l.v).add T4_9.l.v).add T5_7.l.v) T1_1.l T2_10.r T3_1.l T4_9.l T5_7.l ([0, 4430438962644917250, 4430319811871907110, 4350025375124823638, 0, 1071, 1, 1071, 1071, 1071, 1, 1071, 1071, 1071, 1071, 1071, 1419, 187, 1071, 1071, 3593754189492453374, 1071, 1071, 1071, 1071, 1071, 1071, 3881739215326936542, 3620538945269727110, 3836008327705148902, 3628618070937812990, 4429687305501940306, 4438474280560237378, 0, 4538028392397675130, 187, 187, 187, 187, 4610094687913540338, 1071, 1071, 187, 1071, 187, 187, 187, 187, 4609382411250358642, 187, 187, 187, 0, 187, 4582975981249108882, 4403175249512766434, 4403175094927498310, 187, 187, 187, 187, 1071, 4609962308658084866, 187, 187, 1071, 1071, 187, 187, 187, 187, 187, 187, 4609320718424029626, 4609250220914743818, 187, 187, 187, 187, 4115077874732506058, 3961814483751411030, 4607858661623799266, 3972696289796259838, 4601422498452479582, 4267812778045276158] ++ tail) = some tail from by
      intro tail
      rfl) suffix7833
  | decide +kernel

theorem ok_root_1_9_7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.r.v).add T3_1.l.v).add T4_9.l.v).add T5_7.r.v) T1_1.l T2_10.r T3_1.l T4_9.l T5_7.r suffix7833 = some suffix7865 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.r.v).add T3_1.l.v).add T4_9.l.v).add T5_7.r.v) T1_1.l T2_10.r T3_1.l T4_9.l T5_7.r ([0, 0, 1419, 1419, 1419, 1419, 1071, 3101186630150885374, 0, 1419, 187, 1419, 1419, 4609909368975105118, 1071, 1419, 1419, 4609285310906522146, 187, 1419, 187, 1419, 4609170918730889826, 187, 1419, 1419, 1419, 3252804724407992318, 3736414218014957438, 3806593803839586302, 3171225531179282430, 3582790534626500606] ++ tail) = some tail from by
      intro tail
      rfl) suffix7865
  | decide +kernel

theorem ok_root_1_9_7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.r.v).add T3_1.l.v).add T4_9.r.v).add T5_7.l.v) T1_1.l T2_10.r T3_1.l T4_9.r T5_7.l suffix7865 = some suffix7866 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.r.v).add T3_1.l.v).add T4_9.r.v).add T5_7.l.v) T1_1.l T2_10.r T3_1.l T4_9.r T5_7.l ([3790819405152132430] ++ tail) = some tail from by
      intro tail
      rfl) suffix7866
  | decide +kernel

theorem ok_root_1_9_7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.r.v).add T3_1.l.v).add T4_9.r.v).add T5_7.r.v) T1_1.l T2_10.r T3_1.l T4_9.r T5_7.r suffix7866 = some suffix7867 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.r.v).add T3_1.l.v).add T4_9.r.v).add T5_7.r.v) T1_1.l T2_10.r T3_1.l T4_9.r T5_7.r ([3119272707301212158] ++ tail) = some tail from by
      intro tail
      rfl) suffix7867
  | decide +kernel

theorem ok_root_1_9_7_b12_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.l.v).add T3_1.r.l.v).add T4_9.l.l.v).add T5_7.l.l.v) T1_1.l.l T2_10.r.l T3_1.r.l T4_9.l.l T5_7.l.l suffix7868 = some suffix7897 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.l.v).add T3_1.r.l.v).add T4_9.l.l.v).add T5_7.l.l.v) T1_1.l.l T2_10.r.l T3_1.r.l T4_9.l.l T5_7.l.l ([0, 1071, 1071, 1071, 1071, 1071, 1071, 1071, 1071, 1071, 1071, 1071, 1071, 187, 187, 1071, 1071, 187, 187, 1071, 1071, 1071, 1071, 1071, 1071, 1071, 1071, 1071, 1071] ++ tail) = some tail from by
      intro tail
      rfl) suffix7897
  | decide +kernel

theorem ok_root_1_9_7_b12_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.l.v).add T3_1.r.l.v).add T4_9.l.l.v).add T5_7.l.r.v) T1_1.l.l T2_10.r.l T3_1.r.l T4_9.l.l T5_7.l.r suffix7897 = some suffix7930 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.l.v).add T3_1.r.l.v).add T4_9.l.l.v).add T5_7.l.r.v) T1_1.l.l T2_10.r.l T3_1.r.l T4_9.l.l T5_7.l.r ([0, 1071, 1071, 1071, 1071, 1071, 1071, 1071, 1071, 1071, 1071, 1071, 1071, 1071, 1071, 1071, 1071, 187, 187, 1071, 1071, 187, 187, 187, 1071, 1071, 1071, 1071, 1071, 187, 1071, 1071, 1071] ++ tail) = some tail from by
      intro tail
      rfl) suffix7930
  | decide +kernel

theorem ok_root_1_9_7_b12_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.l.v).add T3_1.r.l.v).add T4_9.l.r.v).add T5_7.l.l.v) T1_1.l.l T2_10.r.l T3_1.r.l T4_9.l.r T5_7.l.l suffix7930 = some suffix7931 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.l.v).add T3_1.r.l.v).add T4_9.l.r.v).add T5_7.l.l.v) T1_1.l.l T2_10.r.l T3_1.r.l T4_9.l.r T5_7.l.l ([2408500114937695294] ++ tail) = some tail from by
      intro tail
      rfl) suffix7931
  | decide +kernel

theorem ok_root_1_9_7_b12_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.l.v).add T3_1.r.l.v).add T4_9.l.r.v).add T5_7.l.r.v) T1_1.l.l T2_10.r.l T3_1.r.l T4_9.l.r T5_7.l.r suffix7931 = some suffix7932 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.l.v).add T3_1.r.l.v).add T4_9.l.r.v).add T5_7.l.r.v) T1_1.l.l T2_10.r.l T3_1.r.l T4_9.l.r T5_7.l.r ([1940055376357264726] ++ tail) = some tail from by
      intro tail
      rfl) suffix7932
  | decide +kernel

theorem ok_root_1_9_7_b12_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.l.v).add T3_1.r.r.v).add T4_9.l.l.v).add T5_7.l.l.v) T1_1.l.l T2_10.r.l T3_1.r.r T4_9.l.l T5_7.l.l suffix7932 = some suffix7933 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.l.v).add T3_1.r.r.v).add T4_9.l.l.v).add T5_7.l.l.v) T1_1.l.l T2_10.r.l T3_1.r.r T4_9.l.l T5_7.l.l ([800131185818561266] ++ tail) = some tail from by
      intro tail
      rfl) suffix7933
  | decide +kernel

theorem ok_root_1_9_7_b12_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.l.v).add T3_1.r.r.v).add T4_9.l.l.v).add T5_7.l.r.v) T1_1.l.l T2_10.r.l T3_1.r.r T4_9.l.l T5_7.l.r suffix7933 = some suffix7934 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.l.v).add T3_1.r.r.v).add T4_9.l.l.v).add T5_7.l.r.v) T1_1.l.l T2_10.r.l T3_1.r.r T4_9.l.l T5_7.l.r ([7286768515882030] ++ tail) = some tail from by
      intro tail
      rfl) suffix7934
  | decide +kernel

theorem ok_root_1_9_7_b12_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.l.v).add T3_1.r.r.v).add T4_9.l.r.v).add T5_7.l.l.v) T1_1.l.l T2_10.r.l T3_1.r.r T4_9.l.r T5_7.l.l suffix7934 = some suffix7935 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.l.v).add T3_1.r.r.v).add T4_9.l.r.v).add T5_7.l.l.v) T1_1.l.l T2_10.r.l T3_1.r.r T4_9.l.r T5_7.l.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix7935
  | decide +kernel

theorem ok_root_1_9_7_b12_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.l.v).add T3_1.r.r.v).add T4_9.l.r.v).add T5_7.l.r.v) T1_1.l.l T2_10.r.l T3_1.r.r T4_9.l.r T5_7.l.r suffix7935 = some suffix7936 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.l.v).add T3_1.r.r.v).add T4_9.l.r.v).add T5_7.l.r.v) T1_1.l.l T2_10.r.l T3_1.r.r T4_9.l.r T5_7.l.r ([728240421195164750] ++ tail) = some tail from by
      intro tail
      rfl) suffix7936
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay01_10
