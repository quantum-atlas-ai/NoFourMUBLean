import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell00_04.Part000

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay00_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_8_3_0 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_4.v).add T3_8.v).add T4_3.v).add T5_0.v) T1_0 T2_4 T3_8 T4_3 T5_0 suffix400 = some suffix995 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_0 T2_4 T3_8 T4_3 T5_0 suffix401 = some suffix995
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix416)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix416)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix404)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix403)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix402)
            · exact ok_root_8_3_0_b0
            · exact ok_root_8_3_0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix403)
            · exact ok_root_8_3_0_b2
            · exact ok_root_8_3_0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix406)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix405)
            · exact ok_root_8_3_0_b4
            · exact ok_root_8_3_0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix407)
            · exact ok_root_8_3_0_b6
            · exact ok_root_8_3_0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix416)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix416)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix416)
            · exact ok_root_8_3_0_b8
            · exact ok_root_8_3_0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix416)
            · exact ok_root_8_3_0_b10
            · exact ok_root_8_3_0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix416)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix416)
            · exact ok_root_8_3_0_b12
            · exact ok_root_8_3_0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix416)
            · exact ok_root_8_3_0_b14
            · exact ok_root_8_3_0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix991)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix463)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix446)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix423)
            · exact ok_root_8_3_0_b16
            · exact ok_root_8_3_0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix450)
            · exact ok_root_8_3_0_b18
            · exact ok_root_8_3_0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix629)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix506)
            · exact ok_root_8_3_0_b20
            · exact ok_root_8_3_0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix673)
            · exact ok_root_8_3_0_b22
            · exact ok_root_8_3_0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix991)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix991)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix991)
            · exact ok_root_8_3_0_b24
            · exact ok_root_8_3_0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix991)
            · exact ok_root_8_3_0_b26
            · exact ok_root_8_3_0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix993)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix992)
            · exact ok_root_8_3_0_b28
            · exact ok_root_8_3_0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix994)
            · exact ok_root_8_3_0_b30
            · exact ok_root_8_3_0_b31

theorem ok_root_8_3_1 : run_root_8_3 T5_1 suffix995 = some suffix1203 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_1 ([0, 3787534487460366338, 3260613657608821682, 0, 3535333346463951266, 3805549341143844770, 3395721925560801962, 3526326383256275282, 3841578027088329026, 0, 4607996735838807586, 0, 4481088332496504314, 4607936411862417902, 4608757314166596102, 4159136394522607622, 3907479615205368062, 0, 17, 3490297247672073186, 4418230593943468514, 3508900083112352698, 17, 0, 3949664083087837370, 4571160068195948706, 4526124715057300754, 4608006403466183786, 3598383672896150186, 3886789439040527074, 0, 3643419904949061874, 3850585200497948898, 719, 4057750740298622818, 3440758067712510490, 3607391000932858402, 3526326520544315682, 3733491790356949250, 3724484621007915082, 3868599834694518538, 21, 3535333565465233770, 3679448543439731058, 3625405600778070130, 3805549324290648146, 719, 719, 719, 719, 719, 719, 719, 719, 3985693197775136634, 4282930378618836802, 719, 4598182240798950674, 3697463014821198098, 3931649873824856330, 3832571046382651338, 4120801015099291522, 4589174793097631770, 4499103151795602390, 3679448388913273162, 3922642811598784298, 4418038221704517314, 0, 4607540580028577290, 4473030073083631106, 4607865889148568566, 4608370939217994702, 4418037998642509978, 4292578645639280722, 719, 4562882343694022194, 17, 4607822037440381774, 17, 4607347443620750682, 4607795409204376898, 4392549665926734858, 4005767588676232378, 4608968480838672734, 4195138383294038678, 4140014286230075090, 3825360081567504098, 719, 4005688509738321130, 4608458805659181806, 4608731389802496278, 4492077071926493558, 4518004539656009034, 4140313142939653562, 4608296305454072630, 4338629607110681542, 4122632446209365498, 0, 719, 719, 719, 719, 719, 719, 719, 719, 4608138567722582398, 21, 4518431509700984838, 21, 4607672769937335142, 4608120701203153742, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 4401908888545681414, 4420283326051549190, 719, 4069213918577795078, 719, 4573053964418490686, 719, 719, 4195322963682918958, 0, 3886719147656092330, 3761224687472876066, 719, 4265346207846504674, 3387110040199502786, 3351529345943345970, 3670441181508033378, 3608005817820781226, 4120800757975112002, 4175160115063691570, 4264915928695371714, 4607303240462301074, 3796577001003817690, 3688973931391228538, 3877606661254674890, 4048954047074408890, 3788492129475500450, 3608950195783629066, 719, 719, 3189654597073378122, 3208059940920892074, 275, 3464703315361667554, 4265513136129513458, 3950916033057183706, 4607751368802424274, 4149153375340639786, 3698156769248287250, 3626542914236062138, 275, 3914689555873265810, 3815913468503054690, 0, 719, 719, 719, 719, 719, 719, 719, 719, 719, 4607610940224787842, 719, 719, 4012714675632126042, 4445059639415117866, 719, 719, 719, 719, 719, 719, 275, 719, 275, 719, 719, 719, 719, 719, 275, 719, 275, 719, 4014599106588349898, 4607777662182130670, 4608476710791610406, 4609249758356111374, 4373001907879901090, 4220723155582646202, 4607584723476595622, 4437374908155061230, 4302952344574154450, 4210872484236026930] ++ tail) = some tail from by
      intro tail
      rfl) suffix1203
  | decide +kernel

theorem ok_root_8_3_2 : run_root_8_3 T5_2 suffix1203 = some suffix1203 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1203
  | decide +kernel

theorem ok_root_8_3_3 : run_root_8_3 T5_3 suffix1203 = some suffix1203 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1203
  | decide +kernel

theorem ok_root_8_3_4 : run_root_8_3 T5_4 suffix1203 = some suffix1203 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1203
  | decide +kernel

theorem ok_root_8_3_5 : run_root_8_3 T5_5 suffix1203 = some suffix1203 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1203
  | decide +kernel

theorem ok_root_8_3_6 : run_root_8_3 T5_6 suffix1203 = some suffix1203 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1203
  | decide +kernel

theorem ok_root_8_3_7 : run_root_8_3 T5_7 suffix1203 = some suffix1203 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1203
  | decide +kernel

theorem ok_root_8_3_8 : run_root_8_3 T5_8 suffix1203 = some suffix1203 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1203
  | decide +kernel

theorem ok_root_8_3_9 : run_root_8_3 T5_9 suffix1203 = some suffix1203 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1203
  | decide +kernel

theorem ok_root_8_3_10 : run_root_8_3 T5_10 suffix1203 = some suffix1203 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1203
  | decide +kernel

theorem ok_root_8_3_11 : run_root_8_3 T5_11 suffix1203 = some suffix1207 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_11 ([0, 2855289900061915426, 2531030950392850898, 2513105345135827082] ++ tail) = some tail from by
      intro tail
      rfl) suffix1207
  | decide +kernel

theorem ok_root_8_3 : run_root_8 T4_3 suffix400 = some suffix1207 := by
  have h12 : allH [] run_root_8_3 suffix1207 = some suffix1207 := rfl
  have h11 := prepend (f := run_root_8_3) ok_root_8_3_11 h12
  have h10 := prepend (f := run_root_8_3) ok_root_8_3_10 h11
  have h9 := prepend (f := run_root_8_3) ok_root_8_3_9 h10
  have h8 := prepend (f := run_root_8_3) ok_root_8_3_8 h9
  have h7 := prepend (f := run_root_8_3) ok_root_8_3_7 h8
  have h6 := prepend (f := run_root_8_3) ok_root_8_3_6 h7
  have h5 := prepend (f := run_root_8_3) ok_root_8_3_5 h6
  have h4 := prepend (f := run_root_8_3) ok_root_8_3_4 h5
  have h3 := prepend (f := run_root_8_3) ok_root_8_3_3 h4
  have h2 := prepend (f := run_root_8_3) ok_root_8_3_2 h3
  have h1 := prepend (f := run_root_8_3) ok_root_8_3_1 h2
  have h0 := prepend (f := run_root_8_3) ok_root_8_3_0 h1
  exact h0

noncomputable def run_root_8_4 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_4.v).add T3_8.v).add T4_4.v).add v.v) T1_0 T2_4 T3_8 T4_4 v

theorem ok_root_8_4_0 : run_root_8_4 T5_0 suffix1207 = some suffix1329 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_4 T5_0 ([0, 3814557591236257154, 3726484576213905414, 2892313625189741954, 0, 3841720011575350354, 4589176194715554166, 4014038708871704582, 3179893176683734922, 0, 3553348726932596466, 719, 3688553644114781530, 4012715751544489066, 3278629278494992514, 3449765755579516970, 3287856422656280402, 55, 3706470882674640442, 3868600194809693650, 3449765815549880250, 3589377155301099378, 3580370410504021618, 3751506896153372146, 719, 719, 719, 719, 719, 719, 719, 719, 3904629317659419898, 719, 4183852751722386086, 4553147432207208782, 3544341502054721290, 3760513932517803666, 3670512857451947378, 3994701318838707330, 3090498311173608866, 3959235814343799278, 3643420719522178466, 3940657866148816042, 1, 3680596959032226166, 3924379205625081862, 3492658112319877126, 0, 275, 275, 2775558366631786042, 3054614469301122298, 275, 275, 2514314515541125050, 2694291469357889290, 275, 275, 3752114117334930086, 275, 275, 2982271268527650418, 3270246643948254578, 275, 275, 2559833910384375250, 719, 275, 275, 275, 275, 275, 275, 3554654533499957582, 275, 275, 275, 275, 0, 719, 719, 719, 719, 275, 719, 719, 719, 275, 719, 4382380373439205382, 719, 275, 275, 939, 719, 275, 719, 719, 719, 275, 275, 275, 719, 275, 275, 719, 719, 275, 275, 275, 275, 2748976375950390442, 3465241720084336646, 3977750427356082182, 3924229621099294726, 3994833603215684078, 4436510711080816646, 1, 3708119055202480134, 3092120027637239814, 3482587394269175814] ++ tail) = some tail from by
      intro tail
      rfl) suffix1329
  | decide +kernel

theorem ok_root_8_4_1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_8.l.v).add T4_4.l.v).add T5_1.l.v) T1_0.l T2_4.l T3_8.l T4_4.l T5_1.l suffix1330 = some suffix1330 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_8.l.v).add T4_4.l.v).add T5_1.l.v) T1_0.l T2_4.l T3_8.l T4_4.l T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1330
  | decide +kernel

theorem ok_root_8_4_1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_8.l.v).add T4_4.l.v).add T5_1.r.v) T1_0.l T2_4.l T3_8.l T4_4.l T5_1.r suffix1330 = some suffix1330 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_8.l.v).add T4_4.l.v).add T5_1.r.v) T1_0.l T2_4.l T3_8.l T4_4.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1330
  | decide +kernel

theorem ok_root_8_4_1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_8.l.v).add T4_4.r.v).add T5_1.l.v) T1_0.l T2_4.l T3_8.l T4_4.r T5_1.l suffix1330 = some suffix1330 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_8.l.v).add T4_4.r.v).add T5_1.l.v) T1_0.l T2_4.l T3_8.l T4_4.r T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1330
  | decide +kernel

theorem ok_root_8_4_1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_8.l.v).add T4_4.r.v).add T5_1.r.v) T1_0.l T2_4.l T3_8.l T4_4.r T5_1.r suffix1330 = some suffix1330 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_8.l.v).add T4_4.r.v).add T5_1.r.v) T1_0.l T2_4.l T3_8.l T4_4.r T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1330
  | decide +kernel

theorem ok_root_8_4_1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_8.r.v).add T4_4.l.v).add T5_1.l.v) T1_0.l T2_4.l T3_8.r T4_4.l T5_1.l suffix1330 = some suffix1336 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_8.r.v).add T4_4.l.v).add T5_1.l.v) T1_0.l T2_4.l T3_8.r T4_4.l T5_1.l ([0, 21, 3823564104381761266, 4391017104318580178, 4526126032178782694, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1336
  | decide +kernel

theorem ok_root_8_4_1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_8.r.v).add T4_4.l.v).add T5_1.r.v) T1_0.l T2_4.l T3_8.r T4_4.l T5_1.r suffix1336 = some suffix1337 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_8.r.v).add T4_4.l.v).add T5_1.r.v) T1_0.l T2_4.l T3_8.r T4_4.l T5_1.r ([4429239393409028102] ++ tail) = some tail from by
      intro tail
      rfl) suffix1337
  | decide +kernel

theorem ok_root_8_4_1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_8.r.v).add T4_4.r.v).add T5_1.l.v) T1_0.l T2_4.l T3_8.r T4_4.r T5_1.l suffix1337 = some suffix1338 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_8.r.v).add T4_4.r.v).add T5_1.l.v) T1_0.l T2_4.l T3_8.r T4_4.r T5_1.l ([3308204514643238918] ++ tail) = some tail from by
      intro tail
      rfl) suffix1338
  | decide +kernel

theorem ok_root_8_4_1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_8.r.v).add T4_4.r.v).add T5_1.r.v) T1_0.l T2_4.l T3_8.r T4_4.r T5_1.r suffix1338 = some suffix1338 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_8.r.v).add T4_4.r.v).add T5_1.r.v) T1_0.l T2_4.l T3_8.r T4_4.r T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1338
  | decide +kernel

theorem ok_root_8_4_1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_8.l.v).add T4_4.l.v).add T5_1.l.v) T1_0.l T2_4.r T3_8.l T4_4.l T5_1.l suffix1338 = some suffix1338 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_8.l.v).add T4_4.l.v).add T5_1.l.v) T1_0.l T2_4.r T3_8.l T4_4.l T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1338
  | decide +kernel

theorem ok_root_8_4_1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_8.l.v).add T4_4.l.v).add T5_1.r.v) T1_0.l T2_4.r T3_8.l T4_4.l T5_1.r suffix1338 = some suffix1338 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_8.l.v).add T4_4.l.v).add T5_1.r.v) T1_0.l T2_4.r T3_8.l T4_4.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1338
  | decide +kernel

theorem ok_root_8_4_1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_8.l.v).add T4_4.r.v).add T5_1.l.v) T1_0.l T2_4.r T3_8.l T4_4.r T5_1.l suffix1338 = some suffix1338 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_8.l.v).add T4_4.r.v).add T5_1.l.v) T1_0.l T2_4.r T3_8.l T4_4.r T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1338
  | decide +kernel

theorem ok_root_8_4_1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_8.l.v).add T4_4.r.v).add T5_1.r.v) T1_0.l T2_4.r T3_8.l T4_4.r T5_1.r suffix1338 = some suffix1338 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_8.l.v).add T4_4.r.v).add T5_1.r.v) T1_0.l T2_4.r T3_8.l T4_4.r T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1338
  | decide +kernel

theorem ok_root_8_4_1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_8.r.v).add T4_4.l.v).add T5_1.l.v) T1_0.l T2_4.r T3_8.r T4_4.l T5_1.l suffix1338 = some suffix1338 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_8.r.v).add T4_4.l.v).add T5_1.l.v) T1_0.l T2_4.r T3_8.r T4_4.l T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1338
  | decide +kernel

theorem ok_root_8_4_1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_8.r.v).add T4_4.l.v).add T5_1.r.v) T1_0.l T2_4.r T3_8.r T4_4.l T5_1.r suffix1338 = some suffix1338 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_8.r.v).add T4_4.l.v).add T5_1.r.v) T1_0.l T2_4.r T3_8.r T4_4.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1338
  | decide +kernel

theorem ok_root_8_4_1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_8.r.v).add T4_4.r.v).add T5_1.l.v) T1_0.l T2_4.r T3_8.r T4_4.r T5_1.l suffix1338 = some suffix1338 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_8.r.v).add T4_4.r.v).add T5_1.l.v) T1_0.l T2_4.r T3_8.r T4_4.r T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1338
  | decide +kernel

theorem ok_root_8_4_1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_8.r.v).add T4_4.r.v).add T5_1.r.v) T1_0.l T2_4.r T3_8.r T4_4.r T5_1.r suffix1338 = some suffix1338 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_8.r.v).add T4_4.r.v).add T5_1.r.v) T1_0.l T2_4.r T3_8.r T4_4.r T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1338
  | decide +kernel

theorem ok_root_8_4_1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_8.l.v).add T4_4.l.v).add T5_1.l.v) T1_0.r T2_4.l T3_8.l T4_4.l T5_1.l suffix1338 = some suffix1342 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_8.l.v).add T4_4.l.v).add T5_1.l.v) T1_0.r T2_4.l T3_8.l T4_4.l T5_1.l ([0, 21, 3691140617023119366, 3682528598208159750] ++ tail) = some tail from by
      intro tail
      rfl) suffix1342
  | decide +kernel

theorem ok_root_8_4_1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_8.l.v).add T4_4.l.v).add T5_1.r.v) T1_0.r T2_4.l T3_8.l T4_4.l T5_1.r suffix1342 = some suffix1343 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_8.l.v).add T4_4.l.v).add T5_1.r.v) T1_0.r T2_4.l T3_8.l T4_4.l T5_1.r ([3529806269959905286] ++ tail) = some tail from by
      intro tail
      rfl) suffix1343
  | decide +kernel

theorem ok_root_8_4_1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_8.l.v).add T4_4.r.v).add T5_1.l.v) T1_0.r T2_4.l T3_8.l T4_4.r T5_1.l suffix1343 = some suffix1343 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_8.l.v).add T4_4.r.v).add T5_1.l.v) T1_0.r T2_4.l T3_8.l T4_4.r T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1343
  | decide +kernel

theorem ok_root_8_4_1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_8.l.v).add T4_4.r.v).add T5_1.r.v) T1_0.r T2_4.l T3_8.l T4_4.r T5_1.r suffix1343 = some suffix1343 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_8.l.v).add T4_4.r.v).add T5_1.r.v) T1_0.r T2_4.l T3_8.l T4_4.r T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1343
  | decide +kernel

theorem ok_root_8_4_1_b20_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_0.r.l T2_4.l.l T3_8.r.l T4_4.l.l T5_1.l.l suffix1344 = some suffix1345 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_0.r.l T2_4.l.l T3_8.r.l T4_4.l.l T5_1.l.l ([4608042402629386406] ++ tail) = some tail from by
      intro tail
      rfl) suffix1345
  | decide +kernel

theorem ok_root_8_4_1_b20_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_0.r.l T2_4.l.l T3_8.r.l T4_4.l.l T5_1.l.r suffix1345 = some suffix1346 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_0.r.l T2_4.l.l T3_8.r.l T4_4.l.l T5_1.l.r ([4608889989682569238] ++ tail) = some tail from by
      intro tail
      rfl) suffix1346
  | decide +kernel

theorem ok_root_8_4_1_b20_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_0.r.l T2_4.l.l T3_8.r.l T4_4.l.r T5_1.l.l suffix1346 = some suffix1347 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_0.r.l T2_4.l.l T3_8.r.l T4_4.l.r T5_1.l.l ([3915538978021777414] ++ tail) = some tail from by
      intro tail
      rfl) suffix1347
  | decide +kernel

theorem ok_root_8_4_1_b20_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_0.r.l T2_4.l.l T3_8.r.l T4_4.l.r T5_1.l.r suffix1347 = some suffix1348 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_0.r.l T2_4.l.l T3_8.r.l T4_4.l.r T5_1.l.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1348
  | decide +kernel

theorem ok_root_8_4_1_b20_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_0.r.l T2_4.l.l T3_8.r.r T4_4.l.l T5_1.l.l suffix1348 = some suffix1381 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_0.r.l T2_4.l.l T3_8.r.r T4_4.l.l T5_1.l.l ([0, 719, 719, 719, 21, 719, 3940657373040232306, 55, 55, 4093779850230244690, 21, 21, 21, 3769520857355659042, 3994700508497962706, 3985693733682349410, 4291938092310258858, 719, 719, 719, 719, 719, 719, 55, 55, 719, 719, 719, 719, 719, 719, 719, 719] ++ tail) = some tail from by
      intro tail
      rfl) suffix1381
  | decide +kernel

theorem ok_root_8_4_1_b20_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_0.r.l T2_4.l.l T3_8.r.r T4_4.l.l T5_1.l.r suffix1381 = some suffix1404 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_0.r.l T2_4.l.l T3_8.r.r T4_4.l.l T5_1.l.r ([0, 21, 21, 4318959244227352314, 21, 4607374149211923546, 21, 21, 21, 719, 21, 719, 21, 719, 4473205934814573938, 719, 4608740177539818158, 21, 21, 4607523262435550434, 21, 4607980427085087382, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1404
  | decide +kernel

theorem ok_root_8_4_1_b20_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_0.r.l T2_4.l.l T3_8.r.r T4_4.l.r T5_1.l.l suffix1404 = some suffix1427 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_0.r.l T2_4.l.l T3_8.r.r T4_4.l.r T5_1.l.l ([0, 4607436720771895438, 21, 55, 55, 55, 55, 4309953061086552806, 21, 719, 719, 1, 3942578064792309766, 55, 55, 55, 55, 1, 21, 4607454235832971398, 4607954682032881766, 1, 55] ++ tail) = some tail from by
      intro tail
      rfl) suffix1427
  | decide +kernel

theorem ok_root_8_4_1_b20_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_0.r.l T2_4.l.l T3_8.r.r T4_4.l.r T5_1.l.r suffix1427 = some suffix1447 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_0.r.l T2_4.l.l T3_8.r.r T4_4.l.r T5_1.l.r ([0, 21, 55, 21, 55, 21, 21, 719, 21, 21, 21, 55, 4609206146838814766, 55, 21, 21, 4608424431942213710, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1447
  | decide +kernel

theorem ok_root_8_4_1_b20_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_0.r.l T2_4.l.r T3_8.r.l T4_4.l.l T5_1.l.l suffix1447 = some suffix1447 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_0.r.l T2_4.l.r T3_8.r.l T4_4.l.l T5_1.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1447
  | decide +kernel

theorem ok_root_8_4_1_b20_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_0.r.l T2_4.l.r T3_8.r.l T4_4.l.l T5_1.l.r suffix1447 = some suffix1447 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_0.r.l T2_4.l.r T3_8.r.l T4_4.l.l T5_1.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1447
  | decide +kernel

theorem ok_root_8_4_1_b20_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_0.r.l T2_4.l.r T3_8.r.l T4_4.l.r T5_1.l.l suffix1447 = some suffix1447 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_0.r.l T2_4.l.r T3_8.r.l T4_4.l.r T5_1.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1447
  | decide +kernel

theorem ok_root_8_4_1_b20_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_0.r.l T2_4.l.r T3_8.r.l T4_4.l.r T5_1.l.r suffix1447 = some suffix1447 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_0.r.l T2_4.l.r T3_8.r.l T4_4.l.r T5_1.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1447
  | decide +kernel

theorem ok_root_8_4_1_b20_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_0.r.l T2_4.l.r T3_8.r.r T4_4.l.l T5_1.l.l suffix1447 = some suffix1448 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_0.r.l T2_4.l.r T3_8.r.r T4_4.l.l T5_1.l.l ([4454067653352358694] ++ tail) = some tail from by
      intro tail
      rfl) suffix1448
  | decide +kernel

theorem ok_root_8_4_1_b20_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_0.r.l T2_4.l.r T3_8.r.r T4_4.l.l T5_1.l.r suffix1448 = some suffix1449 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_0.r.l T2_4.l.r T3_8.r.r T4_4.l.l T5_1.l.r ([4607822355259515494] ++ tail) = some tail from by
      intro tail
      rfl) suffix1449
  | decide +kernel

theorem ok_root_8_4_1_b20_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_0.r.l T2_4.l.r T3_8.r.r T4_4.l.r T5_1.l.l suffix1449 = some suffix1450 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_0.r.l T2_4.l.r T3_8.r.r T4_4.l.r T5_1.l.l ([4229890125538754566] ++ tail) = some tail from by
      intro tail
      rfl) suffix1450
  | decide +kernel

theorem ok_root_8_4_1_b20_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_0.r.l T2_4.l.r T3_8.r.r T4_4.l.r T5_1.l.r suffix1450 = some suffix1451 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_0.r.l T2_4.l.r T3_8.r.r T4_4.l.r T5_1.l.r ([4140498851744546822] ++ tail) = some tail from by
      intro tail
      rfl) suffix1451
  | decide +kernel

theorem ok_root_8_4_1_b20_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_0.r.r T2_4.l.l T3_8.r.l T4_4.l.l T5_1.l.l suffix1451 = some suffix1482 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_0.r.r T2_4.l.l T3_8.r.l T4_4.l.l T5_1.l.l ([0, 719, 719, 719, 719, 719, 719, 719, 719, 719, 21, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719] ++ tail) = some tail from by
      intro tail
      rfl) suffix1482
  | decide +kernel

theorem ok_root_8_4_1_b20_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_0.r.r T2_4.l.l T3_8.r.l T4_4.l.l T5_1.l.r suffix1482 = some suffix1483 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_0.r.r T2_4.l.l T3_8.r.l T4_4.l.l T5_1.l.r ([3916583734599925766] ++ tail) = some tail from by
      intro tail
      rfl) suffix1483
  | decide +kernel

theorem ok_root_8_4_1_b20_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_0.r.r T2_4.l.l T3_8.r.l T4_4.l.r T5_1.l.l suffix1483 = some suffix1484 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_0.r.r T2_4.l.l T3_8.r.l T4_4.l.r T5_1.l.l ([3511041045757411334] ++ tail) = some tail from by
      intro tail
      rfl) suffix1484
  | decide +kernel

theorem ok_root_8_4_1_b20_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_0.r.r T2_4.l.l T3_8.r.l T4_4.l.r T5_1.l.r suffix1484 = some suffix1485 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_0.r.r T2_4.l.l T3_8.r.l T4_4.l.r T5_1.l.r ([3538422583893106694] ++ tail) = some tail from by
      intro tail
      rfl) suffix1485
  | decide +kernel

theorem ok_root_8_4_1_b20_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_0.r.r T2_4.l.l T3_8.r.r T4_4.l.l T5_1.l.l suffix1485 = some suffix1518 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_0.r.r T2_4.l.l T3_8.r.r T4_4.l.l T5_1.l.l ([0, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 275, 719, 719, 719] ++ tail) = some tail from by
      intro tail
      rfl) suffix1518
  | decide +kernel

theorem ok_root_8_4_1_b20_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_0.r.r T2_4.l.l T3_8.r.r T4_4.l.l T5_1.l.r suffix1518 = some suffix1551 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_0.r.r T2_4.l.l T3_8.r.r T4_4.l.l T5_1.l.r ([0, 719, 719, 719, 719, 719, 719, 719, 719, 719, 21, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719] ++ tail) = some tail from by
      intro tail
      rfl) suffix1551
  | decide +kernel

theorem ok_root_8_4_1_b20_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_0.r.r T2_4.l.l T3_8.r.r T4_4.l.r T5_1.l.l suffix1551 = some suffix1584 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_0.r.r T2_4.l.l T3_8.r.r T4_4.l.r T5_1.l.l ([0, 719, 719, 719, 719, 55, 55, 55, 55, 719, 719, 1, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719] ++ tail) = some tail from by
      intro tail
      rfl) suffix1584
  | decide +kernel

theorem ok_root_8_4_1_b20_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_0.r.r T2_4.l.l T3_8.r.r T4_4.l.r T5_1.l.r suffix1584 = some suffix1617 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_0.r.r T2_4.l.l T3_8.r.r T4_4.l.r T5_1.l.r ([0, 719, 719, 719, 21, 55, 719, 55, 719, 719, 21, 21, 21, 719, 719, 719, 3916293952804282374, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719] ++ tail) = some tail from by
      intro tail
      rfl) suffix1617
  | decide +kernel

theorem ok_root_8_4_1_b20_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_0.r.r T2_4.l.r T3_8.r.l T4_4.l.l T5_1.l.l suffix1617 = some suffix1618 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_0.r.r T2_4.l.r T3_8.r.l T4_4.l.l T5_1.l.l ([3888710164964646918] ++ tail) = some tail from by
      intro tail
      rfl) suffix1618
  | decide +kernel

theorem ok_root_8_4_1_b20_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_0.r.r T2_4.l.r T3_8.r.l T4_4.l.l T5_1.l.r suffix1618 = some suffix1619 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_0.r.r T2_4.l.r T3_8.r.l T4_4.l.l T5_1.l.r ([3871196435595083782] ++ tail) = some tail from by
      intro tail
      rfl) suffix1619
  | decide +kernel

theorem ok_root_8_4_1_b20_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_0.r.r T2_4.l.r T3_8.r.l T4_4.l.r T5_1.l.l suffix1619 = some suffix1620 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_0.r.r T2_4.l.r T3_8.r.l T4_4.l.r T5_1.l.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1620
  | decide +kernel

theorem ok_root_8_4_1_b20_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_0.r.r T2_4.l.r T3_8.r.l T4_4.l.r T5_1.l.r suffix1620 = some suffix1621 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_0.r.r T2_4.l.r T3_8.r.l T4_4.l.r T5_1.l.r ([3529151836813164550] ++ tail) = some tail from by
      intro tail
      rfl) suffix1621
  | decide +kernel

theorem ok_root_8_4_1_b20_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_0.r.r T2_4.l.r T3_8.r.r T4_4.l.l T5_1.l.l suffix1621 = some suffix1622 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_0.r.r T2_4.l.r T3_8.r.r T4_4.l.l T5_1.l.l ([4392322156045156358] ++ tail) = some tail from by
      intro tail
      rfl) suffix1622
  | decide +kernel

theorem ok_root_8_4_1_b20_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_0.r.r T2_4.l.r T3_8.r.r T4_4.l.l T5_1.l.r suffix1622 = some suffix1623 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_0.r.r T2_4.l.r T3_8.r.r T4_4.l.l T5_1.l.r ([4375080693577752582] ++ tail) = some tail from by
      intro tail
      rfl) suffix1623
  | decide +kernel

theorem ok_root_8_4_1_b20_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_0.r.r T2_4.l.r T3_8.r.r T4_4.l.r T5_1.l.l suffix1623 = some suffix1624 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_0.r.r T2_4.l.r T3_8.r.r T4_4.l.r T5_1.l.l ([3699603458843533318] ++ tail) = some tail from by
      intro tail
      rfl) suffix1624
  | decide +kernel

theorem ok_root_8_4_1_b20_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_0.r.r T2_4.l.r T3_8.r.r T4_4.l.r T5_1.l.r suffix1624 = some suffix1625 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_0.r.r T2_4.l.r T3_8.r.r T4_4.l.r T5_1.l.r ([3700077641066872838] ++ tail) = some tail from by
      intro tail
      rfl) suffix1625
  | decide +kernel

theorem ok_root_8_4_1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_8.r.v).add T4_4.l.v).add T5_1.l.v) T1_0.r T2_4.l T3_8.r T4_4.l T5_1.l suffix1343 = some suffix1625 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_4.l T3_8.r T4_4.l T5_1.l suffix1344 = some suffix1625
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1451)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1447)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1348)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1346)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1345)
            · exact ok_root_8_4_1_b20_b0
            · exact ok_root_8_4_1_b20_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1347)
            · exact ok_root_8_4_1_b20_b2
            · exact ok_root_8_4_1_b20_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1404)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1381)
            · exact ok_root_8_4_1_b20_b4
            · exact ok_root_8_4_1_b20_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1427)
            · exact ok_root_8_4_1_b20_b6
            · exact ok_root_8_4_1_b20_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1447)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1447)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1447)
            · exact ok_root_8_4_1_b20_b8
            · exact ok_root_8_4_1_b20_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1447)
            · exact ok_root_8_4_1_b20_b10
            · exact ok_root_8_4_1_b20_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1449)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1448)
            · exact ok_root_8_4_1_b20_b12
            · exact ok_root_8_4_1_b20_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1450)
            · exact ok_root_8_4_1_b20_b14
            · exact ok_root_8_4_1_b20_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1617)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1485)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1483)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1482)
            · exact ok_root_8_4_1_b20_b16
            · exact ok_root_8_4_1_b20_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1484)
            · exact ok_root_8_4_1_b20_b18
            · exact ok_root_8_4_1_b20_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1551)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1518)
            · exact ok_root_8_4_1_b20_b20
            · exact ok_root_8_4_1_b20_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1584)
            · exact ok_root_8_4_1_b20_b22
            · exact ok_root_8_4_1_b20_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1621)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1619)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1618)
            · exact ok_root_8_4_1_b20_b24
            · exact ok_root_8_4_1_b20_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1620)
            · exact ok_root_8_4_1_b20_b26
            · exact ok_root_8_4_1_b20_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1623)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1622)
            · exact ok_root_8_4_1_b20_b28
            · exact ok_root_8_4_1_b20_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1624)
            · exact ok_root_8_4_1_b20_b30
            · exact ok_root_8_4_1_b20_b31

theorem ok_root_8_4_1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_8.r.v).add T4_4.l.v).add T5_1.r.v) T1_0.r T2_4.l T3_8.r T4_4.l T5_1.r suffix1625 = some suffix1635 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_8.r.v).add T4_4.l.v).add T5_1.r.v) T1_0.r T2_4.l T3_8.r T4_4.l T5_1.r ([0, 4429035859782619958, 4132580972935700486, 3574582678661497294, 3565799796799700998, 3637492336266126110, 3547776585168003278, 3300148974347854486, 4159584497988976862, 3709550342227394566] ++ tail) = some tail from by
      intro tail
      rfl) suffix1635
  | decide +kernel

theorem ok_root_8_4_1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_8.r.v).add T4_4.r.v).add T5_1.l.v) T1_0.r T2_4.l T3_8.r T4_4.r T5_1.l suffix1635 = some suffix1644 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_8.r.v).add T4_4.r.v).add T5_1.l.v) T1_0.r T2_4.l T3_8.r T4_4.r T5_1.l ([0, 3609540982912233478, 3582967067708235782, 3362808921385148422, 3254468340331253766, 3317834574962974726, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1644
  | decide +kernel

theorem ok_root_8_4_1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_8.r.v).add T4_4.r.v).add T5_1.r.v) T1_0.r T2_4.l T3_8.r T4_4.r T5_1.r suffix1644 = some suffix1649 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_8.r.v).add T4_4.r.v).add T5_1.r.v) T1_0.r T2_4.l T3_8.r T4_4.r T5_1.r ([0, 21, 3372206945940889606, 3309349687515250910, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1649
  | decide +kernel

theorem ok_root_8_4_1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_8.l.v).add T4_4.l.v).add T5_1.l.v) T1_0.r T2_4.r T3_8.l T4_4.l T5_1.l suffix1649 = some suffix1649 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_8.l.v).add T4_4.l.v).add T5_1.l.v) T1_0.r T2_4.r T3_8.l T4_4.l T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1649
  | decide +kernel

theorem ok_root_8_4_1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_8.l.v).add T4_4.l.v).add T5_1.r.v) T1_0.r T2_4.r T3_8.l T4_4.l T5_1.r suffix1649 = some suffix1649 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_8.l.v).add T4_4.l.v).add T5_1.r.v) T1_0.r T2_4.r T3_8.l T4_4.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1649
  | decide +kernel

theorem ok_root_8_4_1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_8.l.v).add T4_4.r.v).add T5_1.l.v) T1_0.r T2_4.r T3_8.l T4_4.r T5_1.l suffix1649 = some suffix1649 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_8.l.v).add T4_4.r.v).add T5_1.l.v) T1_0.r T2_4.r T3_8.l T4_4.r T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1649
  | decide +kernel

theorem ok_root_8_4_1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_8.l.v).add T4_4.r.v).add T5_1.r.v) T1_0.r T2_4.r T3_8.l T4_4.r T5_1.r suffix1649 = some suffix1649 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_8.l.v).add T4_4.r.v).add T5_1.r.v) T1_0.r T2_4.r T3_8.l T4_4.r T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1649
  | decide +kernel

theorem ok_root_8_4_1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_8.r.v).add T4_4.l.v).add T5_1.l.v) T1_0.r T2_4.r T3_8.r T4_4.l T5_1.l suffix1649 = some suffix1652 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_8.r.v).add T4_4.l.v).add T5_1.l.v) T1_0.r T2_4.r T3_8.r T4_4.l T5_1.l ([0, 4311068487304224774, 4293647018169032710] ++ tail) = some tail from by
      intro tail
      rfl) suffix1652
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay00_04
