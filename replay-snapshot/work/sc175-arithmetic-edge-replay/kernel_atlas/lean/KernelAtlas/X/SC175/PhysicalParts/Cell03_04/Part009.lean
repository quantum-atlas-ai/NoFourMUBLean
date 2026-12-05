import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell03_04.Part008

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay03_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_3_0_7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_3.r.v).add T4_0.r.v).add T5_7.r.v) T1_3.l T2_4.r T3_3.r T4_0.r T5_7.r suffix9531 = some suffix9591 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_3.r.v).add T4_0.r.v).add T5_7.r.v) T1_3.l T2_4.r T3_3.r T4_0.r T5_7.r ([0, 4068546106846945286, 3951610966179528710, 4401460417011212294, 4122536508578742278, 3870352890777018374, 3834473652924735494, 0, 371, 371, 371, 371, 383, 5, 383, 4284859184327344134, 4158802606827331590, 9, 4131772152941199366, 383, 383, 383, 371, 383, 383, 383, 383, 383, 4374562329017688070, 383, 9, 383, 4293497672992120838, 383, 4455451312152576006, 4005364062478893062, 3996822382301413382, 3897813756484935686, 4293830976274202630, 4068800845752918022, 3834605191066894342, 1, 4104539509468037126, 3969607618139889670, 4491106627497582598, 4176281186486255622, 4607839586878480662, 4437151281196761094, 4310945333412102150, 4086174232728977414, 4607690328024236134, 4320005154664906758, 4293418431277236230, 4050531931524734982, 4608296485751103574, 4284455135111192582, 4158249170251448326, 1, 4518101656963014662, 4194286660284276742] ++ tail) = some tail from by
      intro tail
      rfl) suffix9591
  | decide +kernel

theorem ok_root_3_0_7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_3.l.v).add T4_0.l.v).add T5_7.l.v) T1_3.r T2_4.l T3_3.l T4_0.l T5_7.l suffix9591 = some suffix9687 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_3.l.v).add T4_0.l.v).add T5_7.l.v) T1_3.r T2_4.l T3_3.l T4_0.l T5_7.l ([0, 4255909106740168034, 4607260005951873750, 4021721866230171450, 4318959269838390562, 4084772625373357378, 4553146750514553470, 3895621256742364922, 4219880258123154650, 0, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 4607716982150742390, 4309952053793216042, 4607321269922743174, 0, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 4607585375435981014, 4138815499533608394, 4607189594551419622, 4111793944367015418, 4391016983867335686, 3931649907933554546, 4120800980605920754, 4012714941224920538, 3859592416756975410, 4057750697282381234, 4336973840096183506, 4607303926471926382, 4093779426017404610, 4363995231886525634, 4210873273516074138, 4607198630768730622, 4003707562084402802, 4282930584396481658] ++ tail) = some tail from by
      intro tail
      rfl) suffix9687
  | decide +kernel

theorem ok_root_3_0_7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_3.l.v).add T4_0.l.v).add T5_7.r.v) T1_3.r T2_4.l T3_3.l T4_0.l T5_7.r suffix9687 = some suffix9688 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_3.l.v).add T4_0.l.v).add T5_7.r.v) T1_3.r T2_4.l T3_3.l T4_0.l T5_7.r ([4553313481900081158] ++ tail) = some tail from by
      intro tail
      rfl) suffix9688
  | decide +kernel

theorem ok_root_3_0_7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_3.l.v).add T4_0.r.v).add T5_7.l.v) T1_3.r T2_4.l T3_3.l T4_0.r T5_7.l suffix9688 = some suffix9707 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_3.l.v).add T4_0.r.v).add T5_7.l.v) T1_3.r T2_4.l T3_3.l T4_0.r T5_7.l ([0, 3877606678321731714, 4084772106512066266, 17, 3778527589372610594, 17, 17, 17, 4102786496829388770, 4427045438055605658, 4201865534046459722, 3985693043697039194, 4309952010693010714, 3886613843455613050, 4111793644368897698, 3949664246644398098, 4138815284948690562, 3886613911827449754, 4075764975893128730] ++ tail) = some tail from by
      intro tail
      rfl) suffix9707
  | decide +kernel

theorem ok_root_3_0_7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_3.l.v).add T4_0.r.v).add T5_7.r.v) T1_3.r T2_4.l T3_3.l T4_0.r T5_7.r suffix9707 = some suffix9708 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_3.l.v).add T4_0.r.v).add T5_7.r.v) T1_3.r T2_4.l T3_3.l T4_0.r T5_7.r ([3985692725774091434] ++ tail) = some tail from by
      intro tail
      rfl) suffix9708
  | decide +kernel

theorem ok_root_3_0_7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_3.r.v).add T4_0.l.v).add T5_7.l.v) T1_3.r T2_4.l T3_3.r T4_0.l T5_7.l suffix9708 = some suffix9725 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_3.r.v).add T4_0.l.v).add T5_7.l.v) T1_3.r T2_4.l T3_3.r T4_0.l T5_7.l ([0, 3877607428449404250, 4418039091877782118, 3742499096659470058, 4102786882216232122, 4174844926923940638, 4607462633416343590, 3958671776046261658, 4463074663821574830, 3841579180717024046, 4418329457269436422, 3733492129207395730, 4309952563843056254, 4075765546293986434, 4526125290130686414, 3913635715314468410, 4210873136144393274] ++ tail) = some tail from by
      intro tail
      rfl) suffix9725
  | decide +kernel

theorem ok_root_3_0_7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_3.r.v).add T4_0.l.v).add T5_7.r.v) T1_3.r T2_4.l T3_3.r T4_0.l T5_7.r suffix9725 = some suffix9726 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_3.r.v).add T4_0.l.v).add T5_7.r.v) T1_3.r T2_4.l T3_3.r T4_0.l T5_7.r ([4211154551151697926] ++ tail) = some tail from by
      intro tail
      rfl) suffix9726
  | decide +kernel

theorem ok_root_3_0_7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_3.r.v).add T4_0.r.v).add T5_7.l.v) T1_3.r T2_4.l T3_3.r T4_0.r T5_7.l suffix9726 = some suffix9743 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_3.r.v).add T4_0.r.v).add T5_7.l.v) T1_3.r T2_4.l T3_3.r T4_0.r T5_7.l ([0, 17, 17, 17, 17, 3859592408493942530, 4201865782597690562, 17, 17, 3697462997717346010, 4093779563071317130, 17, 17, 3823563594177759050, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix9743
  | decide +kernel

theorem ok_root_3_0_7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_3.r.v).add T4_0.r.v).add T5_7.r.v) T1_3.r T2_4.l T3_3.r T4_0.r T5_7.r suffix9743 = some suffix9744 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_3.r.v).add T4_0.r.v).add T5_7.r.v) T1_3.r T2_4.l T3_3.r T4_0.r T5_7.r ([3814556111590417390] ++ tail) = some tail from by
      intro tail
      rfl) suffix9744
  | decide +kernel

theorem ok_root_3_0_7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_3.l.v).add T4_0.l.v).add T5_7.l.v) T1_3.r T2_4.r T3_3.l T4_0.l T5_7.l suffix9744 = some suffix9866 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_3.l.v).add T4_0.l.v).add T5_7.l.v) T1_3.r T2_4.r T3_3.l T4_0.l T5_7.l ([0, 0, 259, 259, 259, 707, 259, 259, 259, 259, 259, 1, 707, 707, 259, 259, 259, 707, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 4608191507581804574, 4607312431407699170, 4607787016411259494, 0, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 4446009504867680262, 0, 259, 259, 707, 707, 259, 259, 707, 707, 259, 707, 707, 707, 259, 707, 707, 707, 259, 259, 259, 707, 259, 259, 259, 707, 259, 259, 707, 707, 259, 259, 707, 707, 4607620199655252406, 4608318879768764566, 1, 4580791730253255670, 4608252719966888270, 2799474130877009926, 1, 4607488336205976286, 4608041991473610902, 4607224865002808150, 4607673061919957310, 4300944906078082554, 4607277358235763566, 4454067602156430086, 1, 4183851487301232010, 4571160814808695542, 4607602822393258526, 4607348199216865622, 1, 4382009811090400378, 4607479642588955102] ++ tail) = some tail from by
      intro tail
      rfl) suffix9866
  | decide +kernel

theorem ok_root_3_0_7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_3.l.v).add T4_0.l.v).add T5_7.r.v) T1_3.r T2_4.r T3_3.l T4_0.l T5_7.r suffix9866 = some suffix9867 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_3.l.v).add T4_0.l.v).add T5_7.r.v) T1_3.r T2_4.r T3_3.l T4_0.l T5_7.r ([3843024099847020550] ++ tail) = some tail from by
      intro tail
      rfl) suffix9867
  | decide +kernel

theorem ok_root_3_0_7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_3.l.v).add T4_0.r.v).add T5_7.l.v) T1_3.r T2_4.r T3_3.l T4_0.r T5_7.l suffix9867 = some suffix9883 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_3.l.v).add T4_0.r.v).add T5_7.l.v) T1_3.r T2_4.r T3_3.l T4_0.r T5_7.l ([0, 4436052620649674530, 4607452902541280354, 4246901642123474546, 4607294821790729126, 4120800852674164706, 4463074149443474810, 4535193308011820394, 4607707834662355638, 9, 9, 4030729057167406858, 4300944837258347794, 4129808077254862474, 4201865783146174058, 4580167859855156198] ++ tail) = some tail from by
      intro tail
      rfl) suffix9883
  | decide +kernel

theorem ok_root_3_0_7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_3.l.v).add T4_0.r.v).add T5_7.r.v) T1_3.r T2_4.r T3_3.l T4_0.r T5_7.r suffix9883 = some suffix9884 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_3.l.v).add T4_0.r.v).add T5_7.r.v) T1_3.r T2_4.r T3_3.l T4_0.r T5_7.r ([4607426591639691358] ++ tail) = some tail from by
      intro tail
      rfl) suffix9884
  | decide +kernel

theorem ok_root_3_0_7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_3.r.v).add T4_0.l.v).add T5_7.l.v) T1_3.r T2_4.r T3_3.r T4_0.l T5_7.l suffix9884 = some suffix10020 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_3.r.v).add T4_0.l.v).add T5_7.l.v) T1_3.r T2_4.r T3_3.r T4_0.l T5_7.l ([0, 0, 259, 259, 259, 259, 13, 707, 707, 707, 259, 707, 259, 707, 707, 707, 707, 707, 259, 259, 259, 259, 259, 259, 4535132579286155894, 259, 259, 259, 259, 13, 13, 707, 4256858655139913734, 0, 259, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 259, 259, 707, 707, 13, 707, 3976686135875626682, 707, 259, 259, 707, 707, 707, 707, 707, 707, 4607479771148951814, 4138895844163018758, 1, 0, 13, 707, 3859592807288678082, 707, 13, 13, 13, 4138816001030579354, 707, 707, 707, 707, 13, 4517118472532681142, 13, 4354988603040916374, 13, 13, 13, 13, 13, 4445060535408599846, 13, 707, 13, 13, 4607330598034759742, 0, 707, 707, 707, 1, 707, 707, 707, 707, 1, 707, 707, 13, 1, 707, 1, 1, 1, 2262671350656114694, 4553867189314240518, 1808067606496972806, 1, 1721971547613970638, 4337712308293017606, 4291938320086270670, 1, 4066758068520133946, 4472081811729490606, 13, 3949664671188690178, 4382010016482370158, 4544139925332730022, 1, 4237894837465449490, 4607356754775195974, 1, 1, 4102787067385963462, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix10020
  | decide +kernel

theorem ok_root_3_0_7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_3.r.v).add T4_0.l.v).add T5_7.r.v) T1_3.r T2_4.r T3_3.r T4_0.l T5_7.r suffix10020 = some suffix10021 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_3.r.v).add T4_0.l.v).add T5_7.r.v) T1_3.r T2_4.r T3_3.r T4_0.l T5_7.r ([3626781266657353734] ++ tail) = some tail from by
      intro tail
      rfl) suffix10021
  | decide +kernel

theorem ok_root_3_0_7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_3.r.v).add T4_0.r.v).add T5_7.l.v) T1_3.r T2_4.r T3_3.r T4_0.r T5_7.l suffix10021 = some suffix10054 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_3.r.v).add T4_0.r.v).add T5_7.l.v) T1_3.r T2_4.r T3_3.r T4_0.r T5_7.l ([0, 4084772244223469050, 4571160711955841798, 3994700174550841154, 4345980704934569194, 3913635664261121450, 4427045729774453438, 3877606687125804746, 4237894442525639810, 4363995232661722298, 4607540983605322230, 4246901565174494834, 4607303532286174126, 4147822699346035786, 4607391716152770878, 4093779315048355290, 4580167774148879110, 3958671548848735898, 4237894553964184754, 3895621085500987274, 4084772140976735754, 3877606858450970194, 4174844270665811042, 17, 17, 4102786702803781090, 4472081623199261558, 4030729040188675850, 4291937612418180386, 4012714821737047418, 4391016967152829206, 3967678688221218442, 4237894494065165490] ++ tail) = some tail from by
      intro tail
      rfl) suffix10054
  | decide +kernel

theorem ok_root_3_0_7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_3.r.v).add T4_0.r.v).add T5_7.r.v) T1_3.r T2_4.r T3_3.r T4_0.r T5_7.r suffix10054 = some suffix10055 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_3.r.v).add T4_0.r.v).add T5_7.r.v) T1_3.r T2_4.r T3_3.r T4_0.r T5_7.r ([4220126188903071750] ++ tail) = some tail from by
      intro tail
      rfl) suffix10055
  | decide +kernel

theorem ok_root_3_0_7 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_4.v).add T3_3.v).add T4_0.v).add T5_7.v) T1_3 T2_4 T3_3 T4_0 T5_7 suffix5067 = some suffix10055 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_3 T2_4 T3_3 T4_0 T5_7 suffix5068 = some suffix10055
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9591)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7902)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6617)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6029)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5933)
            · exact ok_root_3_0_7_b0
            · exact ok_root_3_0_7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6460)
            · exact ok_root_3_0_7_b2
            · exact ok_root_3_0_7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7193)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7176)
            · exact ok_root_3_0_7_b4
            · exact ok_root_3_0_7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7709)
            · exact ok_root_3_0_7_b6
            · exact ok_root_3_0_7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8457)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8336)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8317)
            · exact ok_root_3_0_7_b8
            · exact ok_root_3_0_7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8441)
            · exact ok_root_3_0_7_b10
            · exact ok_root_3_0_7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8934)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8917)
            · exact ok_root_3_0_7_b12
            · exact ok_root_3_0_7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9531)
            · exact ok_root_3_0_7_b14
            · exact ok_root_3_0_7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9744)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9708)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9688)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9687)
            · exact ok_root_3_0_7_b16
            · exact ok_root_3_0_7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9707)
            · exact ok_root_3_0_7_b18
            · exact ok_root_3_0_7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9726)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9725)
            · exact ok_root_3_0_7_b20
            · exact ok_root_3_0_7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9743)
            · exact ok_root_3_0_7_b22
            · exact ok_root_3_0_7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9884)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9867)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9866)
            · exact ok_root_3_0_7_b24
            · exact ok_root_3_0_7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9883)
            · exact ok_root_3_0_7_b26
            · exact ok_root_3_0_7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10021)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10020)
            · exact ok_root_3_0_7_b28
            · exact ok_root_3_0_7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10054)
            · exact ok_root_3_0_7_b30
            · exact ok_root_3_0_7_b31

theorem ok_root_3_0_8 : run_root_3_0 T5_8 suffix10055 = some suffix10068 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_0 T5_8 ([0, 4167361690195705862, 4607821367183945742, 3843147055550676998, 4112540504358645766, 3735772272349978630, 4005653633641152518, 3537473692305661958, 3726255260577898502, 4300944399009464854, 4165836684932227414, 4121947745880260614, 3878722974683643910] ++ tail) = some tail from by
      intro tail
      rfl) suffix10068
  | decide +kernel

theorem ok_root_3_0_9 : run_root_3_0 T5_9 suffix10068 = some suffix10068 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_0 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10068
  | decide +kernel

theorem ok_root_3_0_10 : run_root_3_0 T5_10 suffix10068 = some suffix10068 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_0 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10068
  | decide +kernel

theorem ok_root_3_0_11 : run_root_3_0 T5_11 suffix10068 = some suffix10068 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_0 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10068
  | decide +kernel

theorem ok_root_3_0 : run_root_3 T4_0 suffix3101 = some suffix10068 := by
  have h12 : allH [] run_root_3_0 suffix10068 = some suffix10068 := rfl
  have h11 := prepend (f := run_root_3_0) ok_root_3_0_11 h12
  have h10 := prepend (f := run_root_3_0) ok_root_3_0_10 h11
  have h9 := prepend (f := run_root_3_0) ok_root_3_0_9 h10
  have h8 := prepend (f := run_root_3_0) ok_root_3_0_8 h9
  have h7 := prepend (f := run_root_3_0) ok_root_3_0_7 h8
  have h6 := prepend (f := run_root_3_0) ok_root_3_0_6 h7
  have h5 := prepend (f := run_root_3_0) ok_root_3_0_5 h6
  have h4 := prepend (f := run_root_3_0) ok_root_3_0_4 h5
  have h3 := prepend (f := run_root_3_0) ok_root_3_0_3 h4
  have h2 := prepend (f := run_root_3_0) ok_root_3_0_2 h3
  have h1 := prepend (f := run_root_3_0) ok_root_3_0_1 h2
  have h0 := prepend (f := run_root_3_0) ok_root_3_0_0 h1
  exact h0

theorem ok_root_3_1 : run_root_3 T4_1 suffix10068 = some suffix10155 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_1 ([0, 2441362966730251358, 1819461950271822658, 1622442222685755914, 3206570609438234818, 0, 0, 17, 3752322517726582682, 17, 0, 17, 4607856458080076542, 17, 0, 17, 17, 2585864650574797698, 1414483681491716758, 1990985446435535886, 878208438372379106, 17, 17, 17, 17, 0, 17, 17, 17, 17, 2004129236070226202, 4472995145556131846, 1553747931175663622, 4265777163773313030, 17, 17, 17, 17, 17, 0, 9, 4274853302726017846, 0, 9, 9, 9, 1180908026902099998, 9, 9, 4436157735897986354, 3751505614929754058, 4327966040615191674, 9, 9, 9, 0, 4509273966361198854, 4320474805450661894, 1626574810155968126, 4176245641609658374, 9, 9, 4140550739844440070, 4607602109772890734, 4607962568896839790, 4607426445468123574, 4571810884122755078, 17, 9, 4607900953706594566, 4428174696695300102, 3769518578922529766, 3449764593517267226, 17, 17, 17, 3787534523173443650, 4156829134214448394, 3553347385383143058, 3904627821244294070, 17, 0, 4363993608579527350, 4030727974666326398, 3950889618180755462, 17, 4301067355790557190] ++ tail) = some tail from by
      intro tail
      rfl) suffix10155
  | decide +kernel

theorem ok_root_3_2 : run_root_3 T4_2 suffix10155 = some suffix10157 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_2 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix10157
  | decide +kernel

theorem ok_root_3_3 : run_root_3 T4_3 suffix10157 = some suffix10157 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10157
  | decide +kernel

theorem ok_root_3_4 : run_root_3 T4_4 suffix10157 = some suffix10157 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10157
  | decide +kernel

theorem ok_root_3_5 : run_root_3 T4_5 suffix10157 = some suffix10159 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_5 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix10159
  | decide +kernel

theorem ok_root_3_6 : run_root_3 T4_6 suffix10159 = some suffix10159 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10159
  | decide +kernel

theorem ok_root_3_7 : run_root_3 T4_7 suffix10159 = some suffix10159 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10159
  | decide +kernel

theorem ok_root_3_8 : run_root_3 T4_8 suffix10159 = some suffix10159 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10159
  | decide +kernel

theorem ok_root_3_9 : run_root_3 T4_9 suffix10159 = some suffix10159 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10159
  | decide +kernel

theorem ok_root_3_10 : run_root_3 T4_10 suffix10159 = some suffix10163 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_10 ([8725471460083634, 0, 855172720725108602, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix10163
  | decide +kernel

noncomputable def run_root_3_11 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_4.v).add T3_3.v).add T4_11.v).add v.v) T1_3 T2_4 T3_3 T4_11 v

theorem ok_root_3_11_0 : run_root_3_11 T5_0 suffix10163 = some suffix10163 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_11 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10163
  | decide +kernel

theorem ok_root_3_11_1 : run_root_3_11 T5_1 suffix10163 = some suffix10163 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_11 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10163
  | decide +kernel

theorem ok_root_3_11_2 : run_root_3_11 T5_2 suffix10163 = some suffix10163 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_11 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10163
  | decide +kernel

theorem ok_root_3_11_3 : run_root_3_11 T5_3 suffix10163 = some suffix10164 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_11 T5_3 ([880290995828649254] ++ tail) = some tail from by
      intro tail
      rfl) suffix10164
  | decide +kernel

theorem ok_root_3_11_4 : run_root_3_11 T5_4 suffix10164 = some suffix10165 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_11 T5_4 ([7630059104582394] ++ tail) = some tail from by
      intro tail
      rfl) suffix10165
  | decide +kernel

theorem ok_root_3_11_5 : run_root_3_11 T5_5 suffix10165 = some suffix10169 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_11 T5_5 ([0, 8293522723433394, 8082468629720110, 8029675344464810] ++ tail) = some tail from by
      intro tail
      rfl) suffix10169
  | decide +kernel

theorem ok_root_3_11_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_3.l.v).add T4_11.l.v).add T5_6.l.v) T1_3.l T2_4.l T3_3.l T4_11.l T5_6.l suffix10170 = some suffix10181 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_3.l.v).add T4_11.l.v).add T5_6.l.v) T1_3.l T2_4.l T3_3.l T4_11.l T5_6.l ([0, 161495116843829754, 8117428896910350, 8240694047624034, 8091353479875482, 8205175410011058, 8398672012741322, 8170291103116042, 206170932864674594, 8381607713368698, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix10181
  | decide +kernel

theorem ok_root_3_11_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_3.l.v).add T4_11.l.v).add T5_6.r.v) T1_3.l T2_4.l T3_3.l T4_11.l T5_6.r suffix10181 = some suffix10199 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_3.l.v).add T4_11.l.v).add T5_6.r.v) T1_3.l T2_4.l T3_3.l T4_11.l T5_6.r ([0, 971949398285432570, 431640674202450130, 1687942410991915862, 548373757844027818, 1381350465533802082, 8979144905054162, 1508545338510668046, 17494295157365018, 1044253188439209018, 1318115735048869690, 2767861304201605406, 1200898973665052786, 2128350174294455498, 675055201219319194, 2516274726519336966, 809556405650593674, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix10199
  | decide +kernel

theorem ok_root_3_11_6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_3.l.v).add T4_11.r.v).add T5_6.l.v) T1_3.l T2_4.l T3_3.l T4_11.r T5_6.l suffix10199 = some suffix10221 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_3.l.v).add T4_11.r.v).add T5_6.l.v) T1_3.l T2_4.l T3_3.l T4_11.r T5_6.l ([0, 7994249574231230, 8020732078558342, 7866740937002382, 7796457958010318, 7941721541708878, 7796543459421446, 8099596833959014, 8205098259835890, 8020397930245414, 8038238432537554, 7915050553445526, 7849539077246342, 7682893826280822, 97121843353911294, 13, 7322348711177822, 8020784083111150, 8038569274453094, 7620970282655414, 7884834783497238, 7603420459953526] ++ tail) = some tail from by
      intro tail
      rfl) suffix10221
  | decide +kernel

theorem ok_root_3_11_6_b3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.l T3_3.l.l T4_11.r.l T5_6.r.l suffix10222 = some suffix10255 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.l T3_3.l.l T4_11.r.l T5_6.r.l ([0, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259] ++ tail) = some tail from by
      intro tail
      rfl) suffix10255
  | decide +kernel

theorem ok_root_3_11_6_b3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.l T3_3.l.l T4_11.r.l T5_6.r.r suffix10255 = some suffix10288 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.l T3_3.l.l T4_11.r.l T5_6.r.r ([0, 191, 191, 191, 191, 259, 1295, 259, 1295, 259, 191, 259, 191, 259, 1295, 259, 707, 259, 191, 191, 191, 259, 259, 259, 259, 259, 259, 259, 191, 259, 259, 259, 259] ++ tail) = some tail from by
      intro tail
      rfl) suffix10288
  | decide +kernel

theorem ok_root_3_11_6_b3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.l T3_3.l.l T4_11.r.r T5_6.r.l suffix10288 = some suffix10321 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.l T3_3.l.l T4_11.r.r T5_6.r.l ([0, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259] ++ tail) = some tail from by
      intro tail
      rfl) suffix10321
  | decide +kernel

theorem ok_root_3_11_6_b3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.l T3_3.l.l T4_11.r.r T5_6.r.r suffix10321 = some suffix10354 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.l T3_3.l.l T4_11.r.r T5_6.r.r ([0, 191, 191, 259, 191, 259, 707, 259, 707, 259, 191, 259, 259, 259, 259, 259, 707, 259, 191, 259, 191, 259, 259, 259, 259, 259, 191, 259, 259, 259, 259, 259, 259] ++ tail) = some tail from by
      intro tail
      rfl) suffix10354
  | decide +kernel

theorem ok_root_3_11_6_b3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.l T3_3.l.r T4_11.r.l T5_6.r.l suffix10354 = some suffix10355 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.l T3_3.l.r T4_11.r.l T5_6.r.l ([17019533767043954] ++ tail) = some tail from by
      intro tail
      rfl) suffix10355
  | decide +kernel

theorem ok_root_3_11_6_b3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.l T3_3.l.r T4_11.r.l T5_6.r.r suffix10355 = some suffix10356 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.l T3_3.l.r T4_11.r.l T5_6.r.r ([1043519036793878450] ++ tail) = some tail from by
      intro tail
      rfl) suffix10356
  | decide +kernel

theorem ok_root_3_11_6_b3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.l T3_3.l.r T4_11.r.r T5_6.r.l suffix10356 = some suffix10389 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.l T3_3.l.r T4_11.r.r T5_6.r.l ([0, 259, 259, 1295, 707, 13, 1295, 7699880556629326, 1295, 259, 259, 707, 259, 21, 1295, 21, 707, 259, 259, 259, 259, 13, 259, 13, 1295, 259, 259, 259, 259, 259, 259, 13, 259] ++ tail) = some tail from by
      intro tail
      rfl) suffix10389
  | decide +kernel

theorem ok_root_3_11_6_b3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.l T3_3.l.r T4_11.r.r T5_6.r.r suffix10389 = some suffix10422 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.l T3_3.l.r T4_11.r.r T5_6.r.r ([0, 707, 707, 707, 707, 1295, 1295, 1295, 1295, 259, 707, 707, 707, 707, 707, 707, 707, 259, 259, 259, 259, 1295, 1295, 1295, 1295, 259, 259, 259, 259, 259, 707, 259, 707] ++ tail) = some tail from by
      intro tail
      rfl) suffix10422
  | decide +kernel

theorem ok_root_3_11_6_b3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.r T3_3.l.l T4_11.r.l T5_6.r.l suffix10422 = some suffix10455 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.r T3_3.l.l T4_11.r.l T5_6.r.l ([0, 259, 259, 259, 259, 259, 259, 259, 259, 17, 153119691293858002, 259, 259, 8459883962346194, 8811529863559506, 8371837413477266, 707, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259] ++ tail) = some tail from by
      intro tail
      rfl) suffix10455
  | decide +kernel

theorem ok_root_3_11_6_b3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.r T3_3.l.l T4_11.r.l T5_6.r.r suffix10455 = some suffix10488 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.r T3_3.l.l T4_11.r.l T5_6.r.r ([0, 259, 1922690893488320878, 259, 707, 261197998027912850, 1562210104445498126, 259, 707, 900716791510529418, 1, 707, 707, 513407824177051194, 1, 707, 707, 259, 259, 259, 259, 259, 259, 259, 259, 259, 1, 259, 259, 259, 1, 259, 259] ++ tail) = some tail from by
      intro tail
      rfl) suffix10488
  | decide +kernel

theorem ok_root_3_11_6_b3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.r T3_3.l.l T4_11.r.r T5_6.r.l suffix10488 = some suffix10521 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.r T3_3.l.l T4_11.r.r T5_6.r.l ([0, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 707, 259, 707, 259, 707, 707, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259] ++ tail) = some tail from by
      intro tail
      rfl) suffix10521
  | decide +kernel

theorem ok_root_3_11_6_b3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.r T3_3.l.l T4_11.r.r T5_6.r.r suffix10521 = some suffix10554 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.r T3_3.l.l T4_11.r.r T5_6.r.r ([0, 259, 259, 259, 707, 259, 707, 259, 707, 259, 707, 707, 707, 707, 707, 707, 707, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259] ++ tail) = some tail from by
      intro tail
      rfl) suffix10554
  | decide +kernel

theorem ok_root_3_11_6_b3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.r T3_3.l.r T4_11.r.l T5_6.r.l suffix10554 = some suffix10555 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.r T3_3.l.r T4_11.r.l T5_6.r.l ([8231829394639498] ++ tail) = some tail from by
      intro tail
      rfl) suffix10555
  | decide +kernel

theorem ok_root_3_11_6_b3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.r T3_3.l.r T4_11.r.l T5_6.r.r suffix10555 = some suffix10556 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.r T3_3.l.r T4_11.r.l T5_6.r.r ([440990775056840066] ++ tail) = some tail from by
      intro tail
      rfl) suffix10556
  | decide +kernel

theorem ok_root_3_11_6_b3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.r T3_3.l.r T4_11.r.r T5_6.r.l suffix10556 = some suffix10589 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.r T3_3.l.r T4_11.r.r T5_6.r.l ([0, 707, 259, 707, 707, 21, 707, 21, 707, 707, 707, 707, 707, 21, 707, 21, 707, 259, 259, 259, 259, 13, 259, 7726200426335582, 259, 259, 259, 259, 259, 7932728156900462, 707, 7866689028844814, 707] ++ tail) = some tail from by
      intro tail
      rfl) suffix10589
  | decide +kernel

theorem ok_root_3_11_6_b3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.r T3_3.l.r T4_11.r.r T5_6.r.r suffix10589 = some suffix10622 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.r T3_3.l.r T4_11.r.r T5_6.r.r ([0, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 259, 259, 259, 259, 259, 707, 259, 707, 259, 259, 259, 259, 707, 707, 707, 707] ++ tail) = some tail from by
      intro tail
      rfl) suffix10622
  | decide +kernel

theorem ok_root_3_11_6_b3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.l T3_3.l.l T4_11.r.l T5_6.r.l suffix10622 = some suffix10654 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.l T3_3.l.l T4_11.r.l T5_6.r.l ([0, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259] ++ tail) = some tail from by
      intro tail
      rfl) suffix10654
  | decide +kernel

theorem ok_root_3_11_6_b3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.l T3_3.l.l T4_11.r.l T5_6.r.r suffix10654 = some suffix10687 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.l T3_3.l.l T4_11.r.l T5_6.r.r ([0, 259, 259, 259, 191, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259] ++ tail) = some tail from by
      intro tail
      rfl) suffix10687
  | decide +kernel

theorem ok_root_3_11_6_b3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.l T3_3.l.l T4_11.r.r T5_6.r.l suffix10687 = some suffix10720 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.l T3_3.l.l T4_11.r.r T5_6.r.l ([0, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259] ++ tail) = some tail from by
      intro tail
      rfl) suffix10720
  | decide +kernel

theorem ok_root_3_11_6_b3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.l T3_3.l.l T4_11.r.r T5_6.r.r suffix10720 = some suffix10753 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.l T3_3.l.l T4_11.r.r T5_6.r.r ([0, 259, 191, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259] ++ tail) = some tail from by
      intro tail
      rfl) suffix10753
  | decide +kernel

theorem ok_root_3_11_6_b3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.l T3_3.l.r T4_11.r.l T5_6.r.l suffix10753 = some suffix10754 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.l T3_3.l.r T4_11.r.l T5_6.r.l ([889922253144934962] ++ tail) = some tail from by
      intro tail
      rfl) suffix10754
  | decide +kernel

theorem ok_root_3_11_6_b3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.l T3_3.l.r T4_11.r.l T5_6.r.r suffix10754 = some suffix10755 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.l T3_3.l.r T4_11.r.l T5_6.r.r ([2118877142886643130] ++ tail) = some tail from by
      intro tail
      rfl) suffix10755
  | decide +kernel

theorem ok_root_3_11_6_b3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.l T3_3.l.r T4_11.r.r T5_6.r.l suffix10755 = some suffix10776 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.l T3_3.l.r T4_11.r.r T5_6.r.l ([0, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259] ++ tail) = some tail from by
      intro tail
      rfl) suffix10776
  | decide +kernel

theorem ok_root_3_11_6_b3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.l T3_3.l.r T4_11.r.r T5_6.r.r suffix10776 = some suffix10807 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.l T3_3.l.r T4_11.r.r T5_6.r.r ([0, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259] ++ tail) = some tail from by
      intro tail
      rfl) suffix10807
  | decide +kernel

theorem ok_root_3_11_6_b3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.r T3_3.l.l T4_11.r.l T5_6.r.l suffix10807 = some suffix10840 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.r T3_3.l.l T4_11.r.l T5_6.r.l ([0, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259] ++ tail) = some tail from by
      intro tail
      rfl) suffix10840
  | decide +kernel

theorem ok_root_3_11_6_b3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.r T3_3.l.l T4_11.r.l T5_6.r.r suffix10840 = some suffix10873 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.r T3_3.l.l T4_11.r.l T5_6.r.r ([0, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259] ++ tail) = some tail from by
      intro tail
      rfl) suffix10873
  | decide +kernel

theorem ok_root_3_11_6_b3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.r T3_3.l.l T4_11.r.r T5_6.r.l suffix10873 = some suffix10906 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.r T3_3.l.l T4_11.r.r T5_6.r.l ([0, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259] ++ tail) = some tail from by
      intro tail
      rfl) suffix10906
  | decide +kernel

theorem ok_root_3_11_6_b3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.r T3_3.l.l T4_11.r.r T5_6.r.r suffix10906 = some suffix10939 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.r T3_3.l.l T4_11.r.r T5_6.r.r ([0, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259] ++ tail) = some tail from by
      intro tail
      rfl) suffix10939
  | decide +kernel

theorem ok_root_3_11_6_b3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.r T3_3.l.r T4_11.r.l T5_6.r.l suffix10939 = some suffix10960 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.r T3_3.l.r T4_11.r.l T5_6.r.l ([0, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 13, 259, 259, 259, 259, 259, 259, 259, 259, 259] ++ tail) = some tail from by
      intro tail
      rfl) suffix10960
  | decide +kernel

theorem ok_root_3_11_6_b3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.r T3_3.l.r T4_11.r.l T5_6.r.r suffix10960 = some suffix10983 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.r T3_3.l.r T4_11.r.l T5_6.r.r ([0, 259, 259, 259, 259, 259, 259, 259, 1, 259, 259, 259, 1, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259] ++ tail) = some tail from by
      intro tail
      rfl) suffix10983
  | decide +kernel

theorem ok_root_3_11_6_b3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.r T3_3.l.r T4_11.r.r T5_6.r.l suffix10983 = some suffix11014 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.r T3_3.l.r T4_11.r.r T5_6.r.l ([0, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259] ++ tail) = some tail from by
      intro tail
      rfl) suffix11014
  | decide +kernel

theorem ok_root_3_11_6_b3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.r T3_3.l.r T4_11.r.r T5_6.r.r suffix11014 = some suffix11047 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.r T3_3.l.r T4_11.r.r T5_6.r.r ([0, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259] ++ tail) = some tail from by
      intro tail
      rfl) suffix11047
  | decide +kernel

theorem ok_root_3_11_6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_3.l.v).add T4_11.r.v).add T5_6.r.v) T1_3.l T2_4.l T3_3.l T4_11.r T5_6.r suffix10221 = some suffix11047 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_4.l T3_3.l T4_11.r T5_6.r suffix10222 = some suffix11047
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10622)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10422)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10354)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10288)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10255)
            · exact ok_root_3_11_6_b3_b0
            · exact ok_root_3_11_6_b3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10321)
            · exact ok_root_3_11_6_b3_b2
            · exact ok_root_3_11_6_b3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10356)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10355)
            · exact ok_root_3_11_6_b3_b4
            · exact ok_root_3_11_6_b3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10389)
            · exact ok_root_3_11_6_b3_b6
            · exact ok_root_3_11_6_b3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10554)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10488)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10455)
            · exact ok_root_3_11_6_b3_b8
            · exact ok_root_3_11_6_b3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10521)
            · exact ok_root_3_11_6_b3_b10
            · exact ok_root_3_11_6_b3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10556)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10555)
            · exact ok_root_3_11_6_b3_b12
            · exact ok_root_3_11_6_b3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10589)
            · exact ok_root_3_11_6_b3_b14
            · exact ok_root_3_11_6_b3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10807)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10753)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10687)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10654)
            · exact ok_root_3_11_6_b3_b16
            · exact ok_root_3_11_6_b3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10720)
            · exact ok_root_3_11_6_b3_b18
            · exact ok_root_3_11_6_b3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10755)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10754)
            · exact ok_root_3_11_6_b3_b20
            · exact ok_root_3_11_6_b3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10776)
            · exact ok_root_3_11_6_b3_b22
            · exact ok_root_3_11_6_b3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10939)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10873)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10840)
            · exact ok_root_3_11_6_b3_b24
            · exact ok_root_3_11_6_b3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10906)
            · exact ok_root_3_11_6_b3_b26
            · exact ok_root_3_11_6_b3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10983)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10960)
            · exact ok_root_3_11_6_b3_b28
            · exact ok_root_3_11_6_b3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11014)
            · exact ok_root_3_11_6_b3_b30
            · exact ok_root_3_11_6_b3_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay03_04
