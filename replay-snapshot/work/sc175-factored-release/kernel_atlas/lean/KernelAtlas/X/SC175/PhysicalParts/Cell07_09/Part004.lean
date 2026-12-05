import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell07_09.Part003

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay07_09
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_8 : run_root T3_8 suffix3685 = some suffix4191 := by
  have h12 : allH [] run_root_8 suffix4191 = some suffix4191 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_7.v).add T2_9.v).add T3_9.v).add v.v) T1_7 T2_9 T3_9 v L5

theorem ok_root_9_0 : run_root_9 T4_0 suffix4191 = some suffix4191 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4191
  | decide +kernel

theorem ok_root_9_1 : run_root_9 T4_1 suffix4191 = some suffix4199 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_1 ([0, 0, 2278829200265506030, 0, 3170540891272694562, 2630109665071541822, 2928687587255254326, 2224784729023426438] ++ tail) = some tail from by
      intro tail
      rfl) suffix4199
  | decide +kernel

noncomputable def run_root_9_2 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_9.v).add T3_9.v).add T4_2.v).add v.v) T1_7 T2_9 T3_9 T4_2 v

theorem ok_root_9_2_0 : run_root_9_2 T5_0 suffix4199 = some suffix4214 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_2 T5_0 ([0, 3335540051184712806, 0, 3654917393697052826, 3344133835472304482, 3263280148906829850, 3645479185791761218, 2875917803891411946, 0, 13, 13, 13, 13, 13, 3127996238048521230] ++ tail) = some tail from by
      intro tail
      rfl) suffix4214
  | decide +kernel

theorem ok_root_9_2_1 : run_root_9_2 T5_1 suffix4214 = some suffix4214 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_2 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4214
  | decide +kernel

theorem ok_root_9_2_2 : run_root_9_2 T5_2 suffix4214 = some suffix4214 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_2 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4214
  | decide +kernel

theorem ok_root_9_2_3 : run_root_9_2 T5_3 suffix4214 = some suffix4214 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_2 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4214
  | decide +kernel

theorem ok_root_9_2_4 : run_root_9_2 T5_4 suffix4214 = some suffix4214 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_2 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4214
  | decide +kernel

theorem ok_root_9_2_5 : run_root_9_2 T5_5 suffix4214 = some suffix4214 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_2 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4214
  | decide +kernel

theorem ok_root_9_2_6 : run_root_9_2 T5_6 suffix4214 = some suffix4214 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_2 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4214
  | decide +kernel

theorem ok_root_9_2_7 : run_root_9_2 T5_7 suffix4214 = some suffix4214 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_2 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4214
  | decide +kernel

theorem ok_root_9_2_8 : run_root_9_2 T5_8 suffix4214 = some suffix4214 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_2 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4214
  | decide +kernel

theorem ok_root_9_2_9 : run_root_9_2 T5_9 suffix4214 = some suffix4214 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_2 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4214
  | decide +kernel

theorem ok_root_9_2_10 : run_root_9_2 T5_10 suffix4214 = some suffix4245 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_2 T5_10 ([0, 0, 17, 17, 3098483856099093798, 3008411494369078790, 0, 3778526696094911258, 3431750272391617718, 3189756215865383354, 3296641725359046254, 3904678884444061694, 0, 2395923039432871750, 2413937747900276678, 2251807533814673350, 2225014678055337982, 1576936951452909566, 1622548920691334734, 1361313539486129998, 0, 2424153791973563378, 5, 2270978323293150526, 2334714521446259442, 1848379306548403082, 1641195959822064766, 2765728280005844494, 2117200008637341694, 2451613833165282870, 3036616373070470278] ++ tail) = some tail from by
      intro tail
      rfl) suffix4245
  | decide +kernel

theorem ok_root_9_2_11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_9.l.v).add T4_2.l.v).add T5_11.l.v) T1_7.l T2_9.l T3_9.l T4_2.l T5_11.l suffix4246 = some suffix4263 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_9.l.v).add T4_2.l.v).add T5_11.l.v) T1_7.l T2_9.l T3_9.l T4_2.l T5_11.l ([0, 3994698755816516498, 4607398221414558522, 17, 4463370702462651422, 3377706405076372782, 3976684261719567694, 3931648803699530642, 4607222539753385126, 17, 3904626268618706414, 3634410811522076134, 4472175591368093158, 3499303706902203694, 4039734828577779022, 17, 4003705645313699310] ++ tail) = some tail from by
      intro tail
      rfl) suffix4263
  | decide +kernel

theorem ok_root_9_2_11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_9.l.v).add T4_2.l.v).add T5_11.r.v) T1_7.l T2_9.l T3_9.l T4_2.l T5_11.r suffix4263 = some suffix4266 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_9.l.v).add T4_2.l.v).add T5_11.r.v) T1_7.l T2_9.l T3_9.l T4_2.l T5_11.r ([0, 4329019176928893634, 3950914720674810658] ++ tail) = some tail from by
      intro tail
      rfl) suffix4266
  | decide +kernel

theorem ok_root_9_2_11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_9.l.v).add T4_2.r.v).add T5_11.l.v) T1_7.l T2_9.l T3_9.l T4_2.r T5_11.l suffix4266 = some suffix4289 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_9.l.v).add T4_2.r.v).add T5_11.l.v) T1_7.l T2_9.l T3_9.l T4_2.r T5_11.l ([0, 4607231672161471066, 4518064809210087714, 4608058196334315506, 4248548121390589770, 4598179908510534726, 4130961949509167666, 4445058642140474314, 4608092889986427354, 4608146570142259338, 4338734463356618562, 4327964300440251918, 4085961137615743730, 4473090498978143090, 3861484844099692802, 3823562657245687094, 4607205300039142702, 4445059045950446894, 4607961343886699330, 3769519032421846582, 4607187115432775294, 4391015154817679134, 4418950433303252102] ++ tail) = some tail from by
      intro tail
      rfl) suffix4289
  | decide +kernel

theorem ok_root_9_2_11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_9.l.v).add T4_2.r.v).add T5_11.r.v) T1_7.l T2_9.l T3_9.l T4_2.r T5_11.r suffix4289 = some suffix4296 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_9.l.v).add T4_2.r.v).add T5_11.r.v) T1_7.l T2_9.l T3_9.l T4_2.r T5_11.r ([0, 4014431308673239218, 3816739118443407170, 3735304888941930898, 3591585525353826410, 4148936764945992642, 3870307324738726490] ++ tail) = some tail from by
      intro tail
      rfl) suffix4296
  | decide +kernel

theorem ok_root_9_2_11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_9.r.v).add T4_2.l.v).add T5_11.l.v) T1_7.l T2_9.l T3_9.r T4_2.l T5_11.l suffix4296 = some suffix4297 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_9.r.v).add T4_2.l.v).add T5_11.l.v) T1_7.l T2_9.l T3_9.r T4_2.l T5_11.l ([3832567971757117046] ++ tail) = some tail from by
      intro tail
      rfl) suffix4297
  | decide +kernel

theorem ok_root_9_2_11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_9.r.v).add T4_2.l.v).add T5_11.r.v) T1_7.l T2_9.l T3_9.r T4_2.l T5_11.r suffix4297 = some suffix4298 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_9.r.v).add T4_2.l.v).add T5_11.r.v) T1_7.l T2_9.l T3_9.r T4_2.l T5_11.r ([3406322213969046522] ++ tail) = some tail from by
      intro tail
      rfl) suffix4298
  | decide +kernel

theorem ok_root_9_2_11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_9.r.v).add T4_2.r.v).add T5_11.l.v) T1_7.l T2_9.l T3_9.r T4_2.r T5_11.l suffix4298 = some suffix4305 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_9.r.v).add T4_2.r.v).add T5_11.l.v) T1_7.l T2_9.l T3_9.r T4_2.r T5_11.l ([0, 4237900451335385078, 3761869090271120282, 3914912313916464310, 3591321642940082714, 4364212346082528998, 4004887548439162054] ++ tail) = some tail from by
      intro tail
      rfl) suffix4305
  | decide +kernel

theorem ok_root_9_2_11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_9.r.v).add T4_2.r.v).add T5_11.r.v) T1_7.l T2_9.l T3_9.r T4_2.r T5_11.r suffix4305 = some suffix4306 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_9.r.v).add T4_2.r.v).add T5_11.r.v) T1_7.l T2_9.l T3_9.r T4_2.r T5_11.r ([3271724398702234482] ++ tail) = some tail from by
      intro tail
      rfl) suffix4306
  | decide +kernel

theorem ok_root_9_2_11_b8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_7.l.l T2_9.r.l T3_9.l.l T4_2.l.l T5_11.l.l suffix4307 = some suffix4308 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_7.l.l T2_9.r.l T3_9.l.l T4_2.l.l T5_11.l.l ([2891318349375811358] ++ tail) = some tail from by
      intro tail
      rfl) suffix4308
  | decide +kernel

theorem ok_root_9_2_11_b8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_7.l.l T2_9.r.l T3_9.l.l T4_2.l.l T5_11.l.r suffix4308 = some suffix4309 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_7.l.l T2_9.r.l T3_9.l.l T4_2.l.l T5_11.l.r ([3544339401308548934] ++ tail) = some tail from by
      intro tail
      rfl) suffix4309
  | decide +kernel

theorem ok_root_9_2_11_b8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_7.l.l T2_9.r.l T3_9.l.l T4_2.l.r T5_11.l.l suffix4309 = some suffix4342 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_7.l.l T2_9.r.l T3_9.l.l T4_2.l.r T5_11.l.l ([0, 843, 843, 843, 599, 843, 843, 843, 843, 843, 843, 843, 599, 843, 843, 843, 843, 843, 843, 2630206864907022334, 3179548562054549398, 843, 843, 843, 843, 843, 843, 2144179183168610302, 843, 843, 843, 843, 843] ++ tail) = some tail from by
      intro tail
      rfl) suffix4342
  | decide +kernel

theorem ok_root_9_2_11_b8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_7.l.l T2_9.r.l T3_9.l.l T4_2.l.r T5_11.l.r suffix4342 = some suffix4375 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_7.l.l T2_9.r.l T3_9.l.l T4_2.l.r T5_11.l.r ([0, 843, 923, 599, 599, 843, 843, 843, 843, 843, 599, 599, 599, 843, 843, 843, 599, 923, 4066756339357122190, 599, 599, 843, 843, 843, 843, 843, 923, 599, 599, 843, 843, 843, 843] ++ tail) = some tail from by
      intro tail
      rfl) suffix4375
  | decide +kernel

theorem ok_root_9_2_11_b8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_7.l.l T2_9.r.l T3_9.l.r T4_2.l.l T5_11.l.l suffix4375 = some suffix4376 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_7.l.l T2_9.r.l T3_9.l.r T4_2.l.l T5_11.l.l ([2747202775113592766] ++ tail) = some tail from by
      intro tail
      rfl) suffix4376
  | decide +kernel

theorem ok_root_9_2_11_b8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_7.l.l T2_9.r.l T3_9.l.r T4_2.l.l T5_11.l.r suffix4376 = some suffix4377 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_7.l.l T2_9.r.l T3_9.l.r T4_2.l.l T5_11.l.r ([3395737690881773566] ++ tail) = some tail from by
      intro tail
      rfl) suffix4377
  | decide +kernel

theorem ok_root_9_2_11_b8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_7.l.l T2_9.r.l T3_9.l.r T4_2.l.r T5_11.l.l suffix4377 = some suffix4408 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_7.l.l T2_9.r.l T3_9.l.r T4_2.l.r T5_11.l.l ([0, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843] ++ tail) = some tail from by
      intro tail
      rfl) suffix4408
  | decide +kernel

theorem ok_root_9_2_11_b8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_7.l.l T2_9.r.l T3_9.l.r T4_2.l.r T5_11.l.r suffix4408 = some suffix4441 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_7.l.l T2_9.r.l T3_9.l.r T4_2.l.r T5_11.l.r ([0, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843] ++ tail) = some tail from by
      intro tail
      rfl) suffix4441
  | decide +kernel

theorem ok_root_9_2_11_b8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_7.l.l T2_9.r.r T3_9.l.l T4_2.l.l T5_11.l.l suffix4441 = some suffix4442 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_7.l.l T2_9.r.r T3_9.l.l T4_2.l.l T5_11.l.l ([2027243655950290942] ++ tail) = some tail from by
      intro tail
      rfl) suffix4442
  | decide +kernel

theorem ok_root_9_2_11_b8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_7.l.l T2_9.r.r T3_9.l.l T4_2.l.l T5_11.l.r suffix4442 = some suffix4443 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_7.l.l T2_9.r.r T3_9.l.l T4_2.l.l T5_11.l.r ([2594731692533092350] ++ tail) = some tail from by
      intro tail
      rfl) suffix4443
  | decide +kernel

theorem ok_root_9_2_11_b8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_7.l.l T2_9.r.r T3_9.l.l T4_2.l.r T5_11.l.l suffix4443 = some suffix4476 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_7.l.l T2_9.r.r T3_9.l.l T4_2.l.r T5_11.l.l ([0, 843, 843, 843, 599, 843, 843, 843, 843, 1158810486218178302, 843, 1051102327588732342, 1190494013409803918, 843, 843, 843, 843, 1856160024734154750, 843, 1658160263171874814, 2081331055374041086, 843, 843, 843, 843, 1460160217639174142, 1784295927382577150, 1343396498389679862, 1559283372734832638, 843, 843, 843, 843] ++ tail) = some tail from by
      intro tail
      rfl) suffix4476
  | decide +kernel

theorem ok_root_9_2_11_b8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_7.l.l T2_9.r.r T3_9.l.l T4_2.l.r T5_11.l.r suffix4476 = some suffix4509 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_7.l.l T2_9.r.r T3_9.l.l T4_2.l.r T5_11.l.r ([0, 843, 143, 599, 143, 843, 843, 843, 143, 923, 143, 599, 143, 843, 143, 843, 143, 923, 3179794662875942910, 599, 599, 843, 843, 843, 843, 2171464353786097662, 2612684698763153406, 2018482927550140414, 599, 843, 843, 843, 843] ++ tail) = some tail from by
      intro tail
      rfl) suffix4509
  | decide +kernel

theorem ok_root_9_2_11_b8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_7.l.l T2_9.r.r T3_9.l.r T4_2.l.l T5_11.l.l suffix4509 = some suffix4510 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_7.l.l T2_9.r.r T3_9.l.r T4_2.l.l T5_11.l.l ([1829216780385882110] ++ tail) = some tail from by
      intro tail
      rfl) suffix4510
  | decide +kernel

theorem ok_root_9_2_11_b8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_7.l.l T2_9.r.r T3_9.l.r T4_2.l.l T5_11.l.r suffix4510 = some suffix4511 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_7.l.l T2_9.r.r T3_9.l.r T4_2.l.l T5_11.l.r ([2351677561121116158] ++ tail) = some tail from by
      intro tail
      rfl) suffix4511
  | decide +kernel

theorem ok_root_9_2_11_b8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_7.l.l T2_9.r.r T3_9.l.r T4_2.l.r T5_11.l.l suffix4511 = some suffix4542 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_7.l.l T2_9.r.r T3_9.l.r T4_2.l.r T5_11.l.l ([0, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843] ++ tail) = some tail from by
      intro tail
      rfl) suffix4542
  | decide +kernel

theorem ok_root_9_2_11_b8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_7.l.l T2_9.r.r T3_9.l.r T4_2.l.r T5_11.l.r suffix4542 = some suffix4575 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_7.l.l T2_9.r.r T3_9.l.r T4_2.l.r T5_11.l.r ([0, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 143, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843] ++ tail) = some tail from by
      intro tail
      rfl) suffix4575
  | decide +kernel

theorem ok_root_9_2_11_b8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_7.l.r T2_9.r.l T3_9.l.l T4_2.l.l T5_11.l.l suffix4575 = some suffix4575 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_7.l.r T2_9.r.l T3_9.l.l T4_2.l.l T5_11.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4575
  | decide +kernel

theorem ok_root_9_2_11_b8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_7.l.r T2_9.r.l T3_9.l.l T4_2.l.l T5_11.l.r suffix4575 = some suffix4576 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_7.l.r T2_9.r.l T3_9.l.l T4_2.l.l T5_11.l.r ([3472282193909714606] ++ tail) = some tail from by
      intro tail
      rfl) suffix4576
  | decide +kernel

theorem ok_root_9_2_11_b8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_7.l.r T2_9.r.l T3_9.l.l T4_2.l.r T5_11.l.l suffix4576 = some suffix4577 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_7.l.r T2_9.r.l T3_9.l.l T4_2.l.r T5_11.l.l ([3206570332225072846] ++ tail) = some tail from by
      intro tail
      rfl) suffix4577
  | decide +kernel

theorem ok_root_9_2_11_b8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_7.l.r T2_9.r.l T3_9.l.l T4_2.l.r T5_11.l.r suffix4577 = some suffix4578 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_7.l.r T2_9.r.l T3_9.l.l T4_2.l.r T5_11.l.r ([3778526651112042214] ++ tail) = some tail from by
      intro tail
      rfl) suffix4578
  | decide +kernel

theorem ok_root_9_2_11_b8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_7.l.r T2_9.r.l T3_9.l.r T4_2.l.l T5_11.l.l suffix4578 = some suffix4578 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_7.l.r T2_9.r.l T3_9.l.r T4_2.l.l T5_11.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4578
  | decide +kernel

theorem ok_root_9_2_11_b8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_7.l.r T2_9.r.l T3_9.l.r T4_2.l.l T5_11.l.r suffix4578 = some suffix4578 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_7.l.r T2_9.r.l T3_9.l.r T4_2.l.l T5_11.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4578
  | decide +kernel

theorem ok_root_9_2_11_b8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_7.l.r T2_9.r.l T3_9.l.r T4_2.l.r T5_11.l.l suffix4578 = some suffix4579 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_7.l.r T2_9.r.l T3_9.l.r T4_2.l.r T5_11.l.l ([3089476390011342694] ++ tail) = some tail from by
      intro tail
      rfl) suffix4579
  | decide +kernel

theorem ok_root_9_2_11_b8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_7.l.r T2_9.r.l T3_9.l.r T4_2.l.r T5_11.l.r suffix4579 = some suffix4580 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_7.l.r T2_9.r.l T3_9.l.r T4_2.l.r T5_11.l.r ([3679446987228376990] ++ tail) = some tail from by
      intro tail
      rfl) suffix4580
  | decide +kernel

theorem ok_root_9_2_11_b8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_7.l.r T2_9.r.r T3_9.l.l T4_2.l.l T5_11.l.l suffix4580 = some suffix4580 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_7.l.r T2_9.r.r T3_9.l.l T4_2.l.l T5_11.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4580
  | decide +kernel

theorem ok_root_9_2_11_b8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_7.l.r T2_9.r.r T3_9.l.l T4_2.l.l T5_11.l.r suffix4580 = some suffix4581 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_7.l.r T2_9.r.r T3_9.l.l T4_2.l.l T5_11.l.r ([2981645565066063870] ++ tail) = some tail from by
      intro tail
      rfl) suffix4581
  | decide +kernel

theorem ok_root_9_2_11_b8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_7.l.r T2_9.r.r T3_9.l.l T4_2.l.r T5_11.l.l suffix4581 = some suffix4582 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_7.l.r T2_9.r.r T3_9.l.l T4_2.l.r T5_11.l.l ([2576480492120104958] ++ tail) = some tail from by
      intro tail
      rfl) suffix4582
  | decide +kernel

theorem ok_root_9_2_11_b8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_7.l.r T2_9.r.r T3_9.l.l T4_2.l.r T5_11.l.r suffix4582 = some suffix4583 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_7.l.r T2_9.r.r T3_9.l.l T4_2.l.r T5_11.l.r ([3107913334873665534] ++ tail) = some tail from by
      intro tail
      rfl) suffix4583
  | decide +kernel

theorem ok_root_9_2_11_b8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_7.l.r T2_9.r.r T3_9.l.r T4_2.l.l T5_11.l.l suffix4583 = some suffix4583 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_7.l.r T2_9.r.r T3_9.l.r T4_2.l.l T5_11.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4583
  | decide +kernel

theorem ok_root_9_2_11_b8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_7.l.r T2_9.r.r T3_9.l.r T4_2.l.l T5_11.l.r suffix4583 = some suffix4584 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_7.l.r T2_9.r.r T3_9.l.r T4_2.l.l T5_11.l.r ([2792573176681410558] ++ tail) = some tail from by
      intro tail
      rfl) suffix4584
  | decide +kernel

theorem ok_root_9_2_11_b8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_7.l.r T2_9.r.r T3_9.l.r T4_2.l.r T5_11.l.l suffix4584 = some suffix4585 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_7.l.r T2_9.r.r T3_9.l.r T4_2.l.r T5_11.l.l ([2369455230481645566] ++ tail) = some tail from by
      intro tail
      rfl) suffix4585
  | decide +kernel

theorem ok_root_9_2_11_b8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_7.l.r T2_9.r.r T3_9.l.r T4_2.l.r T5_11.l.r suffix4585 = some suffix4586 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_7.l.r T2_9.r.r T3_9.l.r T4_2.l.r T5_11.l.r ([2864876804116115454] ++ tail) = some tail from by
      intro tail
      rfl) suffix4586
  | decide +kernel

theorem ok_root_9_2_11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.r.v).add T3_9.l.v).add T4_2.l.v).add T5_11.l.v) T1_7.l T2_9.r T3_9.l T4_2.l T5_11.l suffix4306 = some suffix4586 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_9.r T3_9.l T4_2.l T5_11.l suffix4307 = some suffix4586
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4575)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4441)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4375)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4309)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4308)
            · exact ok_root_9_2_11_b8_b0
            · exact ok_root_9_2_11_b8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4342)
            · exact ok_root_9_2_11_b8_b2
            · exact ok_root_9_2_11_b8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4377)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4376)
            · exact ok_root_9_2_11_b8_b4
            · exact ok_root_9_2_11_b8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4408)
            · exact ok_root_9_2_11_b8_b6
            · exact ok_root_9_2_11_b8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4509)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4443)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4442)
            · exact ok_root_9_2_11_b8_b8
            · exact ok_root_9_2_11_b8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4476)
            · exact ok_root_9_2_11_b8_b10
            · exact ok_root_9_2_11_b8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4511)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4510)
            · exact ok_root_9_2_11_b8_b12
            · exact ok_root_9_2_11_b8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4542)
            · exact ok_root_9_2_11_b8_b14
            · exact ok_root_9_2_11_b8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4580)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4578)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4576)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4575)
            · exact ok_root_9_2_11_b8_b16
            · exact ok_root_9_2_11_b8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4577)
            · exact ok_root_9_2_11_b8_b18
            · exact ok_root_9_2_11_b8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4578)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4578)
            · exact ok_root_9_2_11_b8_b20
            · exact ok_root_9_2_11_b8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4579)
            · exact ok_root_9_2_11_b8_b22
            · exact ok_root_9_2_11_b8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4583)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4581)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4580)
            · exact ok_root_9_2_11_b8_b24
            · exact ok_root_9_2_11_b8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4582)
            · exact ok_root_9_2_11_b8_b26
            · exact ok_root_9_2_11_b8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4584)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4583)
            · exact ok_root_9_2_11_b8_b28
            · exact ok_root_9_2_11_b8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4585)
            · exact ok_root_9_2_11_b8_b30
            · exact ok_root_9_2_11_b8_b31

theorem ok_root_9_2_11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.r.v).add T3_9.l.v).add T4_2.l.v).add T5_11.r.v) T1_7.l T2_9.r T3_9.l T4_2.l T5_11.r suffix4586 = some suffix4757 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.r.v).add T3_9.l.v).add T4_2.l.v).add T5_11.r.v) T1_7.l T2_9.r T3_9.l T4_2.l T5_11.r ([0, 4121142114043584182, 0, 4607644493326179382, 4580974464572816130, 599, 599, 4607644338824772702, 4445972029069146858, 4365100750187633162, 4185277822639085842, 923, 4562731616333462622, 599, 143, 843, 4580763409603099766, 599, 4275182689146558962, 4580165945015418390, 599, 4580165816300592694, 4607609249000529038, 4490972840979094282, 4138919331573972670, 599, 599, 4219878382805425966, 4526333658075635222, 4607275289078824566, 4607776245709413486, 4041364944304192170, 4121018247639777278, 0, 843, 4337964803025484506, 843, 4095249810665740594, 843, 13, 843, 13, 843, 4454768121856523342, 843, 4149161064589220346, 843, 843, 843, 843, 843, 843, 4382965614927051522, 843, 843, 13, 843, 4607336646881238614, 843, 4526790531555834982, 843, 843, 843, 843, 3672201716770700002, 3063527381138271854, 3262129383325031622, 0, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 3607697538518347574, 3869099298376752670, 599, 143, 3670624633380454350, 3968072722314370702, 4066861728945872870, 143, 143, 143, 143, 143, 143, 143, 143, 143, 3879341339384020102, 2973305288350699518, 3388035881456139950, 0, 843, 143, 143, 143, 843, 843, 843, 843, 143, 143, 143, 143, 843, 143, 143, 143, 843, 4085042922510663446, 843, 4607450875772673734, 843, 843, 843, 843, 843, 143, 143, 143, 843, 843, 843, 143, 0, 143, 4239017552191069050, 143, 143, 4220818435778362446, 13, 3969184205278558738, 13, 143, 143, 143, 143, 143, 143, 143, 143, 4337437508884102678, 4454873674788273286, 4490445220621581942, 4283877626721590318, 13, 143, 143, 143, 3869133980237872910, 143, 143, 4598180549833613166, 4445145548469575678, 3689061441922920374, 3725744826318167414, 3252080362585337854, 3463986481690267646, 3995718013754392470] ++ tail) = some tail from by
      intro tail
      rfl) suffix4757
  | decide +kernel

theorem ok_root_9_2_11_b10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.l.l.v) T1_7.l.l T2_9.r.l T3_9.l.l T4_2.r.l T5_11.l.l suffix4758 = some suffix4791 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.l.l.v) T1_7.l.l T2_9.r.l T3_9.l.l T4_2.r.l T5_11.l.l ([0, 2396169759994421150, 599, 2244185952043932474, 599, 843, 843, 2163120978454911962, 4094437647626279858, 1640581126068116910, 599, 599, 599, 843, 843, 1560184346789288762, 599, 2567209487577038846, 599, 2459422361837903638, 599, 843, 843, 2387320641381474230, 3458771551049727942, 1955160292803665918, 599, 5, 599, 843, 843, 1793641717451202046, 2387566785873321894] ++ tail) = some tail from by
      intro tail
      rfl) suffix4791
  | decide +kernel

theorem ok_root_9_2_11_b10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.l.r.v) T1_7.l.l T2_9.r.l T3_9.l.l T4_2.r.l T5_11.l.r suffix4791 = some suffix4824 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.l.r.v) T1_7.l.l T2_9.r.l T3_9.l.l T4_2.r.l T5_11.l.r ([0, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 843, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599] ++ tail) = some tail from by
      intro tail
      rfl) suffix4824
  | decide +kernel

theorem ok_root_9_2_11_b10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.l.l.v) T1_7.l.l T2_9.r.l T3_9.l.l T4_2.r.r T5_11.l.l suffix4824 = some suffix4825 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.l.l.v) T1_7.l.l T2_9.r.l T3_9.l.l T4_2.r.r T5_11.l.l ([3127347600840202490] ++ tail) = some tail from by
      intro tail
      rfl) suffix4825
  | decide +kernel

theorem ok_root_9_2_11_b10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.l.r.v) T1_7.l.l T2_9.r.l T3_9.l.l T4_2.r.r T5_11.l.r suffix4825 = some suffix4856 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.l.r.v) T1_7.l.l T2_9.r.l T3_9.l.l T4_2.r.r T5_11.l.r ([0, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 4276079893124040154, 599, 599, 599, 599, 599, 599, 599, 599, 599] ++ tail) = some tail from by
      intro tail
      rfl) suffix4856
  | decide +kernel

theorem ok_root_9_2_11_b10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.l.l.v) T1_7.l.l T2_9.r.l T3_9.l.r T4_2.r.l T5_11.l.l suffix4856 = some suffix4889 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.l.l.v) T1_7.l.l T2_9.r.l T3_9.l.r T4_2.r.l T5_11.l.l ([0, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 2342302014039482366, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843] ++ tail) = some tail from by
      intro tail
      rfl) suffix4889
  | decide +kernel

theorem ok_root_9_2_11_b10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.l.r.v) T1_7.l.l T2_9.r.l T3_9.l.r T4_2.r.l T5_11.l.r suffix4889 = some suffix4922 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.l.r.v) T1_7.l.l T2_9.r.l T3_9.l.r T4_2.r.l T5_11.l.r ([0, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 599, 843, 843, 843, 843, 843, 843, 843, 4302151511102679578, 843, 843, 843, 843, 843, 843, 843, 599, 843, 843, 843, 843] ++ tail) = some tail from by
      intro tail
      rfl) suffix4922
  | decide +kernel

theorem ok_root_9_2_11_b10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.l.l.v) T1_7.l.l T2_9.r.l T3_9.l.r T4_2.r.r T5_11.l.l suffix4922 = some suffix4923 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.l.l.v) T1_7.l.l T2_9.r.l T3_9.l.r T4_2.r.r T5_11.l.l ([3001246227309271794] ++ tail) = some tail from by
      intro tail
      rfl) suffix4923
  | decide +kernel

theorem ok_root_9_2_11_b10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.l.r.v) T1_7.l.l T2_9.r.l T3_9.l.r T4_2.r.r T5_11.l.r suffix4923 = some suffix4924 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.l.r.v) T1_7.l.l T2_9.r.l T3_9.l.r T4_2.r.r T5_11.l.r ([4379262647724669158] ++ tail) = some tail from by
      intro tail
      rfl) suffix4924
  | decide +kernel

theorem ok_root_9_2_11_b10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.l.l.v) T1_7.l.l T2_9.r.r T3_9.l.l T4_2.r.l T5_11.l.l suffix4924 = some suffix4953 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.l.l.v) T1_7.l.l T2_9.r.r T3_9.l.l T4_2.r.l T5_11.l.l ([0, 1253808162805390510, 599, 5, 599, 843, 843, 5, 599, 5, 599, 599, 843, 843, 5, 1078888688043170418, 5, 599, 599, 843, 843, 5, 1676829567706209718, 5, 1406578834710576790, 599, 5, 843, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix4953
  | decide +kernel

theorem ok_root_9_2_11_b10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.l.r.v) T1_7.l.l T2_9.r.r T3_9.l.l T4_2.r.l T5_11.l.r suffix4953 = some suffix4986 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.l.r.v) T1_7.l.l T2_9.r.r T3_9.l.l T4_2.r.l T5_11.l.r ([0, 599, 143, 599, 599, 599, 599, 599, 599, 599, 143, 599, 143, 599, 143, 599, 143, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 843, 599, 599, 599] ++ tail) = some tail from by
      intro tail
      rfl) suffix4986
  | decide +kernel

theorem ok_root_9_2_11_b10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.l.l.v) T1_7.l.l T2_9.r.r T3_9.l.l T4_2.r.r T5_11.l.l suffix4986 = some suffix4987 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.l.l.v) T1_7.l.l T2_9.r.r T3_9.l.l T4_2.r.r T5_11.l.l ([2281181679546538322] ++ tail) = some tail from by
      intro tail
      rfl) suffix4987
  | decide +kernel

theorem ok_root_9_2_11_b10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.l.r.v) T1_7.l.l T2_9.r.r T3_9.l.l T4_2.r.r T5_11.l.r suffix4987 = some suffix5016 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.l.r.v) T1_7.l.l T2_9.r.r T3_9.l.l T4_2.r.r T5_11.l.r ([0, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599] ++ tail) = some tail from by
      intro tail
      rfl) suffix5016
  | decide +kernel

theorem ok_root_9_2_11_b10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.l.l.v) T1_7.l.l T2_9.r.r T3_9.l.r T4_2.r.l T5_11.l.l suffix5016 = some suffix5049 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.l.l.v) T1_7.l.l T2_9.r.r T3_9.l.r T4_2.r.l T5_11.l.l ([0, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 5, 843, 843, 843, 843, 843] ++ tail) = some tail from by
      intro tail
      rfl) suffix5049
  | decide +kernel

theorem ok_root_9_2_11_b10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.l.r.v) T1_7.l.l T2_9.r.r T3_9.l.r T4_2.r.l T5_11.l.r suffix5049 = some suffix5082 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.l.r.v) T1_7.l.l T2_9.r.r T3_9.l.r T4_2.r.l T5_11.l.r ([0, 843, 843, 843, 599, 843, 843, 843, 843, 843, 143, 843, 599, 843, 843, 843, 843, 843, 843, 843, 599, 843, 843, 843, 843, 843, 843, 843, 599, 843, 843, 843, 843] ++ tail) = some tail from by
      intro tail
      rfl) suffix5082
  | decide +kernel

theorem ok_root_9_2_11_b10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.l.l.v) T1_7.l.l T2_9.r.r T3_9.l.r T4_2.r.r T5_11.l.l suffix5082 = some suffix5083 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.l.l.v) T1_7.l.l T2_9.r.r T3_9.l.r T4_2.r.r T5_11.l.l ([2092038973575666338] ++ tail) = some tail from by
      intro tail
      rfl) suffix5083
  | decide +kernel

theorem ok_root_9_2_11_b10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.l.r.v) T1_7.l.l T2_9.r.r T3_9.l.r T4_2.r.r T5_11.l.r suffix5083 = some suffix5116 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.l.r.v) T1_7.l.l T2_9.r.r T3_9.l.r T4_2.r.r T5_11.l.r ([0, 599, 599, 1895168651661947910, 599, 843, 843, 1877180392323544186, 2814156185443729910, 2542983039030401498, 599, 5, 599, 843, 843, 5, 1805430463973143406, 3469857932215065354, 599, 5, 599, 843, 843, 2020376903512234226, 3272806319665403426, 5, 599, 5, 599, 843, 843, 5, 1894847533834835858] ++ tail) = some tail from by
      intro tail
      rfl) suffix5116
  | decide +kernel

theorem ok_root_9_2_11_b10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.l.l.v) T1_7.l.r T2_9.r.l T3_9.l.l T4_2.r.l T5_11.l.l suffix5116 = some suffix5117 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.l.l.v) T1_7.l.r T2_9.r.l T3_9.l.l T4_2.r.l T5_11.l.l ([3499304300084272958] ++ tail) = some tail from by
      intro tail
      rfl) suffix5117
  | decide +kernel

theorem ok_root_9_2_11_b10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.l.r.v) T1_7.l.r T2_9.r.l T3_9.l.l T4_2.r.l T5_11.l.r suffix5117 = some suffix5118 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.l.r.v) T1_7.l.r T2_9.r.l T3_9.l.l T4_2.r.l T5_11.l.r ([4363994070735269662] ++ tail) = some tail from by
      intro tail
      rfl) suffix5118
  | decide +kernel

theorem ok_root_9_2_11_b10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.l.l.v) T1_7.l.r T2_9.r.l T3_9.l.l T4_2.r.r T5_11.l.l suffix5118 = some suffix5119 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.l.l.v) T1_7.l.r T2_9.r.l T3_9.l.l T4_2.r.r T5_11.l.l ([3306695908241972294] ++ tail) = some tail from by
      intro tail
      rfl) suffix5119
  | decide +kernel

theorem ok_root_9_2_11_b10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.l.r.v) T1_7.l.r T2_9.r.l T3_9.l.l T4_2.r.r T5_11.l.r suffix5119 = some suffix5120 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.l.r.v) T1_7.l.r T2_9.r.l T3_9.l.l T4_2.r.r T5_11.l.r ([4607944361677167862] ++ tail) = some tail from by
      intro tail
      rfl) suffix5120
  | decide +kernel

theorem ok_root_9_2_11_b10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.l.l.v) T1_7.l.r T2_9.r.l T3_9.l.r T4_2.r.l T5_11.l.l suffix5120 = some suffix5121 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.l.l.v) T1_7.l.r T2_9.r.l T3_9.l.r T4_2.r.l T5_11.l.l ([3296764929822384126] ++ tail) = some tail from by
      intro tail
      rfl) suffix5121
  | decide +kernel

theorem ok_root_9_2_11_b10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.l.r.v) T1_7.l.r T2_9.r.l T3_9.l.r T4_2.r.l T5_11.l.r suffix5121 = some suffix5122 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.l.r.v) T1_7.l.r T2_9.r.l T3_9.l.r T4_2.r.l T5_11.l.r ([4111967799660187646] ++ tail) = some tail from by
      intro tail
      rfl) suffix5122
  | decide +kernel

theorem ok_root_9_2_11_b10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.l.l.v) T1_7.l.r T2_9.r.l T3_9.l.r T4_2.r.r T5_11.l.l suffix5122 = some suffix5123 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.l.l.v) T1_7.l.r T2_9.r.l T3_9.l.r T4_2.r.r T5_11.l.l ([3225595458298584518] ++ tail) = some tail from by
      intro tail
      rfl) suffix5123
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay07_09
