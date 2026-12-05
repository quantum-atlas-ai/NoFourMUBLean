import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell08_09
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay08_09
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_8.v).add T2_9.v).add v.v) T1_8 T2_9 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix19 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([863879148681033290, 7672119738693578, 7250285997238562, 124193708120099514, 5, 7974957958649626, 7540075666450562, 0, 87952434775084198, 3826643519478474962, 3710047724456908970, 3917590723737908986, 2651738220059957570, 2714946541033888018, 17, 873696380110076698, 945753647873096586, 0, 8116880386337594] ++ tail) = some tail from by
      intro tail
      rfl) suffix19
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix19 = some suffix205 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([9, 9, 2237148048159052922, 197593528459588022, 0, 0, 21, 7460911679932546, 7941148950694098, 7804585878725746, 8028629398824418, 21, 21, 21, 7136495079032890, 7848213842060874, 0, 0, 21, 0, 1173655085562714890, 5, 1381476282294020362, 6670079552064338, 169380899446594582, 0, 393988615758002514, 2758263116805446338, 21, 1032488675977469046, 2235819798556580698, 1175004267933875162, 0, 7804181785611302, 2326840411668094350, 21, 6977993637789654, 1795011731550903510, 0, 2974902672311145986, 2471445025670558006, 1237775337060560902, 8195900009763598, 0, 7407439857805034, 62071893245906950, 0, 1434512690245992998, 21, 0, 6389016827016142, 21, 7688334645102690, 8045748326527958, 292730436673393894, 1016797575614214782, 21, 21, 0, 21, 6581766487323462, 21, 21, 21, 7196968660235650, 0, 1578652939455154618, 0, 9, 168209898769459938, 0, 1433721565859292610, 9, 5575898038699698, 1685127536659499210, 2415136573830994882, 1506981849004755434, 0, 2588206399722080154, 9, 2524980082508916530, 2858044144869272186, 2344633787325228850, 6844755864767194, 0, 21, 187226364689074274, 2677478471974107930, 1397964545781663026, 9, 21, 555396424499596294, 5825860773893698, 1496204286225197090, 8053758141868842, 2174033562776370390, 448688988529645402, 2515550671082228098, 21, 7302332221697582, 21, 474691064136239826, 1938633209596804254, 0, 1542307586168091874, 9, 5992187845752250, 1487473313497851770, 2343437545148115658, 0, 0, 0, 2841196623898351642, 666485881241317382, 1984964407209236922, 1876987778437224970, 0, 8724059576716318, 2470843070594161314, 2074922518044482186, 0, 0, 0, 0, 225178203635256974, 2065923301386865822, 0, 2776876584060066846, 3037979714380635558, 5, 5, 3501358436350696034, 3298370895017417490, 0, 2516965709276257026, 2823078344353274850, 2462931025753737418, 5, 3591984852712298866, 3763962154026276858, 2083973391945047742, 3280902072806939218, 3272669332630411570, 3547019079153883610, 0, 3461186077119750022, 3654691215360040958, 3563810576809335746, 3672372128142859034, 3870407421922909178, 3460263004103252962, 3653645151911288038, 0, 3002742641731324818, 2696722184622762266, 3083525822608698210, 3862174536048843314, 3628603072785791114, 4087336976208993026, 9, 2624141309040214014, 2273454239933557442, 2957020421352840902, 3519443370646706986, 3646477043094264338, 3816522710368918582, 3574190355451083338, 3799247114786052754, 3592486357945031322, 1804434067484056678, 2856622525939457758, 2524500211204628206, 2642358370782157786, 3173563275028102318, 0, 2147363367445625618, 2741120953778342530, 1062224822576094422, 2236841297297013798, 0, 3851997116558303086, 3145908195358542786, 3082374363351141822, 0, 2776797803997408066, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix205
  | decide +kernel

noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_8.v).add T2_9.v).add T3_2.v).add v.v) T1_8 T2_9 T3_2 v L5

theorem ok_root_2_0 : run_root_2 T4_0 suffix205 = some suffix278 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_0 ([3535553680061238670, 0, 197549884116684806, 0, 738509786773655574, 7550332139038938, 0, 7040326416377114, 21, 359680849908826118, 0, 621494002442274602, 0, 81063142608672462, 8056080729188066, 21, 7242549474052082, 21, 0, 0, 2142976779181102534, 1425911467038743266, 0, 1182338873779402562, 5, 2263334832488584546, 5, 6337102935214130, 1820961640661654178, 348672728336025210, 2397659912860604714, 2587285467401558634, 0, 5, 5, 0, 2832241629870430818, 2777663491434092586, 0, 8609333391146158, 1057577975827930006, 1337145255639652946, 5, 7936986602957426, 835860407351516862, 8557982787184658, 1732120816339917966, 270213264482741846, 2373032762119561094, 1125897536940297542, 2769077455833537966, 21, 548636503913168894, 135106440360467018, 1089288627370246142, 0, 5, 5, 2759353753206267382, 0, 2399625520510670906, 5, 97860930269047066, 1422177813040994338, 5, 1877999018039639102, 5, 8575267603442902, 1751370840890416950, 2408606261504384318, 0, 5, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix278
  | decide +kernel

noncomputable def run_root_2_1 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_9.v).add T3_2.v).add T4_1.v).add v.v) T1_8 T2_9 T3_2 T4_1 v

theorem ok_root_2_1_0 : run_root_2_1 T5_0 suffix278 = some suffix278 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_1 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix278
  | decide +kernel

theorem ok_root_2_1_1 : run_root_2_1 T5_1 suffix278 = some suffix278 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_1 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix278
  | decide +kernel

theorem ok_root_2_1_2 : run_root_2_1 T5_2 suffix278 = some suffix278 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_1 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix278
  | decide +kernel

theorem ok_root_2_1_3 : run_root_2_1 T5_3 suffix278 = some suffix278 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_1 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix278
  | decide +kernel

theorem ok_root_2_1_4 : run_root_2_1 T5_4 suffix278 = some suffix278 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_1 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix278
  | decide +kernel

theorem ok_root_2_1_5 : run_root_2_1 T5_5 suffix278 = some suffix279 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_1 T5_5 ([2227973802295447558] ++ tail) = some tail from by
      intro tail
      rfl) suffix279
  | decide +kernel

theorem ok_root_2_1_6 : run_root_2_1 T5_6 suffix279 = some suffix280 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_1 T5_6 ([1534643769346760710] ++ tail) = some tail from by
      intro tail
      rfl) suffix280
  | decide +kernel

theorem ok_root_2_1_7 : run_root_2_1 T5_7 suffix280 = some suffix357 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_1 T5_7 ([0, 1687805770740224006, 0, 177587800880730118, 1388756444843581446, 1362245436700131334, 21, 6266914723778950, 1831367203277234182, 854934048096800774, 0, 1174890812080103462, 2164438361919119366, 2291432452513497094, 2632813229434544134, 918730465562183226, 1589106571843104998, 1814947379416220810, 2390589902915452934, 2056950190399340550, 0, 2867743438842028038, 1, 7875160358220558, 0, 21, 8618358078956618, 6925397694189758, 376017914089230342, 490891215849578950, 1443511891500425222, 21, 6397975453905962, 6925967997072706, 6451125829628190, 21, 180141526936704710, 7338358191289370, 7513756514481118, 7848874328028514, 0, 1523, 1523, 1523, 1523, 1523, 7690451037376686, 296171009465823238, 21, 21, 7400539779241906, 21, 7083855315375306, 620276594349920262, 0, 1497026935378972678, 2055675753486245894, 1014940349471608838, 673456854818271238, 1614806337033859078, 6503013321266102, 87673634734207110, 0, 1372220140995166214, 2083111067888214022, 7102353688933022, 871318090031575046, 450358460994544494, 1534498470838075398, 2254977817133973510, 7673514713740930, 7348128872804830, 827144092847009798, 0, 2182312923964989446, 1051619867913326598, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix357
  | decide +kernel

theorem ok_root_2_1_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_2.l.v).add T4_1.l.v).add T5_8.l.v) T1_8.l T2_9.l T3_2.l T4_1.l T5_8.l suffix358 = some suffix361 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_2.l.v).add T4_1.l.v).add T5_8.l.v) T1_8.l T2_9.l T3_2.l T4_1.l T5_8.l ([0, 3407071356889355110, 3952156857699012886] ++ tail) = some tail from by
      intro tail
      rfl) suffix361
  | decide +kernel

theorem ok_root_2_1_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_2.l.v).add T4_1.l.v).add T5_8.r.v) T1_8.l T2_9.l T3_2.l T4_1.l T5_8.r suffix361 = some suffix362 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_2.l.v).add T4_1.l.v).add T5_8.r.v) T1_8.l T2_9.l T3_2.l T4_1.l T5_8.r ([3236031687976556714] ++ tail) = some tail from by
      intro tail
      rfl) suffix362
  | decide +kernel

theorem ok_root_2_1_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_2.l.v).add T4_1.r.v).add T5_8.l.v) T1_8.l T2_9.l T3_2.l T4_1.r T5_8.l suffix362 = some suffix362 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_2.l.v).add T4_1.r.v).add T5_8.l.v) T1_8.l T2_9.l T3_2.l T4_1.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix362
  | decide +kernel

theorem ok_root_2_1_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_2.l.v).add T4_1.r.v).add T5_8.r.v) T1_8.l T2_9.l T3_2.l T4_1.r T5_8.r suffix362 = some suffix362 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_2.l.v).add T4_1.r.v).add T5_8.r.v) T1_8.l T2_9.l T3_2.l T4_1.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix362
  | decide +kernel

theorem ok_root_2_1_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_2.r.v).add T4_1.l.v).add T5_8.l.v) T1_8.l T2_9.l T3_2.r T4_1.l T5_8.l suffix362 = some suffix363 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_2.r.v).add T4_1.l.v).add T5_8.l.v) T1_8.l T2_9.l T3_2.r T4_1.l T5_8.l ([3475514950083162118] ++ tail) = some tail from by
      intro tail
      rfl) suffix363
  | decide +kernel

theorem ok_root_2_1_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_2.r.v).add T4_1.l.v).add T5_8.r.v) T1_8.l T2_9.l T3_2.r T4_1.l T5_8.r suffix363 = some suffix363 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_2.r.v).add T4_1.l.v).add T5_8.r.v) T1_8.l T2_9.l T3_2.r T4_1.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix363
  | decide +kernel

theorem ok_root_2_1_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_2.r.v).add T4_1.r.v).add T5_8.l.v) T1_8.l T2_9.l T3_2.r T4_1.r T5_8.l suffix363 = some suffix363 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_2.r.v).add T4_1.r.v).add T5_8.l.v) T1_8.l T2_9.l T3_2.r T4_1.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix363
  | decide +kernel

theorem ok_root_2_1_8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_2.r.v).add T4_1.r.v).add T5_8.r.v) T1_8.l T2_9.l T3_2.r T4_1.r T5_8.r suffix363 = some suffix363 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_2.r.v).add T4_1.r.v).add T5_8.r.v) T1_8.l T2_9.l T3_2.r T4_1.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix363
  | decide +kernel

theorem ok_root_2_1_8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_2.l.v).add T4_1.l.v).add T5_8.l.v) T1_8.l T2_9.r T3_2.l T4_1.l T5_8.l suffix363 = some suffix380 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_2.l.v).add T4_1.l.v).add T5_8.l.v) T1_8.l T2_9.r T3_2.l T4_1.l T5_8.l ([0, 1110654473745659186, 3442352889727702778, 2397289593157263838, 9, 1354276164214374998, 3744270321377613202, 2811788116461780998, 3689839994929582838, 131562811144062026, 2144565264963663714, 1162649004235465318, 9, 771179820584329606, 2676069473593030026, 1658177085021667334, 2810965991110419270] ++ tail) = some tail from by
      intro tail
      rfl) suffix380
  | decide +kernel

theorem ok_root_2_1_8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_2.l.v).add T4_1.l.v).add T5_8.r.v) T1_8.l T2_9.r T3_2.l T4_1.l T5_8.r suffix380 = some suffix385 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_2.l.v).add T4_1.l.v).add T5_8.r.v) T1_8.l T2_9.r T3_2.l T4_1.l T5_8.r ([0, 3369737095709989242, 9, 3527596376416327778, 3689140954642028042] ++ tail) = some tail from by
      intro tail
      rfl) suffix385
  | decide +kernel

theorem ok_root_2_1_8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_2.l.v).add T4_1.r.v).add T5_8.l.v) T1_8.l T2_9.r T3_2.l T4_1.r T5_8.l suffix385 = some suffix386 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_2.l.v).add T4_1.r.v).add T5_8.l.v) T1_8.l T2_9.r T3_2.l T4_1.r T5_8.l ([2334230642799247638] ++ tail) = some tail from by
      intro tail
      rfl) suffix386
  | decide +kernel

theorem ok_root_2_1_8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_2.l.v).add T4_1.r.v).add T5_8.r.v) T1_8.l T2_9.r T3_2.l T4_1.r T5_8.r suffix386 = some suffix387 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_2.l.v).add T4_1.r.v).add T5_8.r.v) T1_8.l T2_9.r T3_2.l T4_1.r T5_8.r ([3306308434828031706] ++ tail) = some tail from by
      intro tail
      rfl) suffix387
  | decide +kernel

theorem ok_root_2_1_8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_2.r.v).add T4_1.l.v).add T5_8.l.v) T1_8.l T2_9.r T3_2.r T4_1.l T5_8.l suffix387 = some suffix394 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_2.r.v).add T4_1.l.v).add T5_8.l.v) T1_8.l T2_9.r T3_2.r T4_1.l T5_8.l ([0, 3154572376655474694, 3906576121570792570, 1685740286390345734, 3288664928218592094, 2226092234865172486, 3225411746555789622] ++ tail) = some tail from by
      intro tail
      rfl) suffix394
  | decide +kernel

theorem ok_root_2_1_8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_2.r.v).add T4_1.l.v).add T5_8.r.v) T1_8.l T2_9.r T3_2.r T4_1.l T5_8.r suffix394 = some suffix397 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_2.r.v).add T4_1.l.v).add T5_8.r.v) T1_8.l T2_9.r T3_2.r T4_1.l T5_8.r ([0, 5, 4013488355030676602] ++ tail) = some tail from by
      intro tail
      rfl) suffix397
  | decide +kernel

theorem ok_root_2_1_8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_2.r.v).add T4_1.r.v).add T5_8.l.v) T1_8.l T2_9.r T3_2.r T4_1.r T5_8.l suffix397 = some suffix398 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_2.r.v).add T4_1.r.v).add T5_8.l.v) T1_8.l T2_9.r T3_2.r T4_1.r T5_8.l ([2875384039980646406] ++ tail) = some tail from by
      intro tail
      rfl) suffix398
  | decide +kernel

theorem ok_root_2_1_8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_2.r.v).add T4_1.r.v).add T5_8.r.v) T1_8.l T2_9.r T3_2.r T4_1.r T5_8.r suffix398 = some suffix399 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_2.r.v).add T4_1.r.v).add T5_8.r.v) T1_8.l T2_9.r T3_2.r T4_1.r T5_8.r ([4004674944700461654] ++ tail) = some tail from by
      intro tail
      rfl) suffix399
  | decide +kernel

theorem ok_root_2_1_8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_2.l.v).add T4_1.l.v).add T5_8.l.v) T1_8.r T2_9.l T3_2.l T4_1.l T5_8.l suffix399 = some suffix416 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_2.l.v).add T4_1.l.v).add T5_8.l.v) T1_8.r T2_9.l T3_2.l T4_1.l T5_8.l ([0, 3390273795628979562, 4033686249817512178, 3335276722224988886, 4222388542011725330, 4043437208911221542, 4024662136629237722, 3835335031443980350, 4609830463660618826, 2697115224214055186, 3565782186748082818, 2975603928061502914, 3565294004051535898, 3382199066477254610, 3998391831200012818, 3638050887828898606, 4078959448344418050] ++ tail) = some tail from by
      intro tail
      rfl) suffix416
  | decide +kernel

theorem ok_root_2_1_8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_2.l.v).add T4_1.l.v).add T5_8.r.v) T1_8.r T2_9.l T3_2.l T4_1.l T5_8.r suffix416 = some suffix417 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_2.l.v).add T4_1.l.v).add T5_8.r.v) T1_8.r T2_9.l T3_2.l T4_1.l T5_8.r ([3380813992116099538] ++ tail) = some tail from by
      intro tail
      rfl) suffix417
  | decide +kernel

theorem ok_root_2_1_8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_2.l.v).add T4_1.r.v).add T5_8.l.v) T1_8.r T2_9.l T3_2.l T4_1.r T5_8.l suffix417 = some suffix418 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_2.l.v).add T4_1.r.v).add T5_8.l.v) T1_8.r T2_9.l T3_2.l T4_1.r T5_8.l ([2966684690299355678] ++ tail) = some tail from by
      intro tail
      rfl) suffix418
  | decide +kernel

theorem ok_root_2_1_8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_2.l.v).add T4_1.r.v).add T5_8.r.v) T1_8.r T2_9.l T3_2.l T4_1.r T5_8.r suffix418 = some suffix419 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_2.l.v).add T4_1.r.v).add T5_8.r.v) T1_8.r T2_9.l T3_2.l T4_1.r T5_8.r ([3326418506141288330] ++ tail) = some tail from by
      intro tail
      rfl) suffix419
  | decide +kernel

theorem ok_root_2_1_8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_2.r.v).add T4_1.l.v).add T5_8.l.v) T1_8.r T2_9.l T3_2.r T4_1.l T5_8.l suffix419 = some suffix420 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_2.r.v).add T4_1.l.v).add T5_8.l.v) T1_8.r T2_9.l T3_2.r T4_1.l T5_8.l ([3494649888304533694] ++ tail) = some tail from by
      intro tail
      rfl) suffix420
  | decide +kernel

theorem ok_root_2_1_8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_2.r.v).add T4_1.l.v).add T5_8.r.v) T1_8.r T2_9.l T3_2.r T4_1.l T5_8.r suffix420 = some suffix421 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_2.r.v).add T4_1.l.v).add T5_8.r.v) T1_8.r T2_9.l T3_2.r T4_1.l T5_8.r ([3353723283374610458] ++ tail) = some tail from by
      intro tail
      rfl) suffix421
  | decide +kernel

theorem ok_root_2_1_8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_2.r.v).add T4_1.r.v).add T5_8.l.v) T1_8.r T2_9.l T3_2.r T4_1.r T5_8.l suffix421 = some suffix422 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_2.r.v).add T4_1.r.v).add T5_8.l.v) T1_8.r T2_9.l T3_2.r T4_1.r T5_8.l ([3182762290845687814] ++ tail) = some tail from by
      intro tail
      rfl) suffix422
  | decide +kernel

theorem ok_root_2_1_8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_2.r.v).add T4_1.r.v).add T5_8.r.v) T1_8.r T2_9.l T3_2.r T4_1.r T5_8.r suffix422 = some suffix423 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_2.r.v).add T4_1.r.v).add T5_8.r.v) T1_8.r T2_9.l T3_2.r T4_1.r T5_8.r ([4421413624271327918] ++ tail) = some tail from by
      intro tail
      rfl) suffix423
  | decide +kernel

theorem ok_root_2_1_8_b24_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_2.l.l.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_8.r.l T2_9.r.l T3_2.l.l T4_1.l.l T5_8.l.l suffix424 = some suffix425 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_2.l.l.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_8.r.l T2_9.r.l T3_2.l.l T4_1.l.l T5_8.l.l ([382157080369034926] ++ tail) = some tail from by
      intro tail
      rfl) suffix425
  | decide +kernel

theorem ok_root_2_1_8_b24_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_2.l.l.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_8.r.l T2_9.r.l T3_2.l.l T4_1.l.l T5_8.l.r suffix425 = some suffix426 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_2.l.l.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_8.r.l T2_9.r.l T3_2.l.l T4_1.l.l T5_8.l.r ([1277691197905037662] ++ tail) = some tail from by
      intro tail
      rfl) suffix426
  | decide +kernel

theorem ok_root_2_1_8_b24_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_2.l.l.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_8.r.l T2_9.r.l T3_2.l.l T4_1.l.r T5_8.l.l suffix426 = some suffix446 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_2.l.l.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_8.r.l T2_9.r.l T3_2.l.l T4_1.l.r T5_8.l.l ([0, 9, 9, 9, 9, 347, 9, 9, 904438048594666494, 9, 9, 9, 381400474636211726, 9, 9, 9, 453757380649858174, 347, 9, 347] ++ tail) = some tail from by
      intro tail
      rfl) suffix446
  | decide +kernel

theorem ok_root_2_1_8_b24_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_2.l.l.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_8.r.l T2_9.r.l T3_2.l.l T4_1.l.r T5_8.l.r suffix446 = some suffix454 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_2.l.l.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_8.r.l T2_9.r.l T3_2.l.l T4_1.l.r T5_8.l.r ([0, 347, 347, 347, 9, 347, 347, 347] ++ tail) = some tail from by
      intro tail
      rfl) suffix454
  | decide +kernel

theorem ok_root_2_1_8_b24_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_2.l.r.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_8.r.l T2_9.r.l T3_2.l.r T4_1.l.l T5_8.l.l suffix454 = some suffix478 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_2.l.r.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_8.r.l T2_9.r.l T3_2.l.r T4_1.l.l T5_8.l.l ([0, 985868691495854642, 1431342093846397934, 8962222189716326, 571476292373845334, 494620575676580510, 347, 1021876172075570206, 562636979150704670, 347, 963768249026839886, 1148415550578533966, 896214130657891202, 1112386569597379706, 1283524024639136422, 1535725312057553774, 315250353753523598, 454861637640455906, 76559514124235618, 347, 734085423701861498, 918732751035889034, 616991833990103626, 347] ++ tail) = some tail from by
      intro tail
      rfl) suffix478
  | decide +kernel

theorem ok_root_2_1_8_b24_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_2.l.r.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_8.r.l T2_9.r.l T3_2.l.r T4_1.l.l T5_8.l.r suffix478 = some suffix497 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_2.l.r.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_8.r.l T2_9.r.l T3_2.l.r T4_1.l.l T5_8.l.r ([0, 4609144909268809146, 5, 5, 347, 347, 5, 347, 347, 347, 4609769190751033194, 347, 5, 347, 347, 95, 5, 347, 347] ++ tail) = some tail from by
      intro tail
      rfl) suffix497
  | decide +kernel

theorem ok_root_2_1_8_b24_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_2.l.r.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_8.r.l T2_9.r.l T3_2.l.r T4_1.l.r T5_8.l.l suffix497 = some suffix521 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_2.l.r.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_8.r.l T2_9.r.l T3_2.l.r T4_1.l.r T5_8.l.l ([0, 9, 2099634778749517830, 347, 347, 2342969853015040006, 347, 347, 1039942127889494554, 347, 3144904242450604142, 9, 1274516701560234014, 4356873172189909550, 3289081089001365510, 3978228082281005406, 347, 347, 2162781629933510662, 347, 639250227803463686, 347, 2397105141249130502, 347] ++ tail) = some tail from by
      intro tail
      rfl) suffix521
  | decide +kernel

theorem ok_root_2_1_8_b24_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_2.l.r.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_8.r.l T2_9.r.l T3_2.l.r T4_1.l.r T5_8.l.r suffix521 = some suffix542 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_2.l.r.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_8.r.l T2_9.r.l T3_2.l.r T4_1.l.r T5_8.l.r ([0, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347] ++ tail) = some tail from by
      intro tail
      rfl) suffix542
  | decide +kernel

theorem ok_root_2_1_8_b24_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_2.l.l.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_8.r.l T2_9.r.r T3_2.l.l T4_1.l.l T5_8.l.l suffix542 = some suffix543 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_2.l.l.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_8.r.l T2_9.r.r T3_2.l.l T4_1.l.l T5_8.l.l ([7391492147873866] ++ tail) = some tail from by
      intro tail
      rfl) suffix543
  | decide +kernel

theorem ok_root_2_1_8_b24_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_2.l.l.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_8.r.l T2_9.r.r T3_2.l.l T4_1.l.l T5_8.l.r suffix543 = some suffix572 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_2.l.l.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_8.r.l T2_9.r.r T3_2.l.l T4_1.l.l T5_8.l.r ([0, 2298078356879243274, 9, 9, 498301233799694702, 4041506994522167546, 347, 347, 21, 1094681739481564218, 9, 6991541021641318, 3117430066800449690, 347, 347, 944464487887831038, 347, 822088798086896618, 347, 638123185300053174, 347, 347, 21, 21, 2405948925829593426, 7404514433493954, 2299282964858543670, 347, 347] ++ tail) = some tail from by
      intro tail
      rfl) suffix572
  | decide +kernel

theorem ok_root_2_1_8_b24_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_2.l.l.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_8.r.l T2_9.r.r T3_2.l.l T4_1.l.r T5_8.l.l suffix572 = some suffix596 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_2.l.l.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_8.r.l T2_9.r.r T3_2.l.l T4_1.l.r T5_8.l.l ([0, 9, 9, 581465256618512390, 347, 347, 9, 21, 347, 347, 21, 347, 9, 9, 347, 347, 617555342871252998, 347, 21, 9, 21, 347, 21, 347] ++ tail) = some tail from by
      intro tail
      rfl) suffix596
  | decide +kernel

theorem ok_root_2_1_8_b24_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_2.l.l.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_8.r.l T2_9.r.r T3_2.l.l T4_1.l.r T5_8.l.r suffix596 = some suffix618 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_2.l.l.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_8.r.l T2_9.r.r T3_2.l.l T4_1.l.r T5_8.l.r ([0, 347, 347, 347, 9, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347] ++ tail) = some tail from by
      intro tail
      rfl) suffix618
  | decide +kernel

theorem ok_root_2_1_8_b24_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_2.l.r.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_8.r.l T2_9.r.r T3_2.l.r T4_1.l.l T5_8.l.l suffix618 = some suffix651 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_2.l.r.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_8.r.l T2_9.r.r T3_2.l.r T4_1.l.l T5_8.l.l ([0, 8140057610077418, 8104710578021914, 5347972447195246, 347, 8540958346375898, 386601035356968050, 518863719824347142, 347, 21, 7440862779488046, 21, 347, 6231626236704010, 66265366107915630, 5651376826421846, 347, 21, 347, 347, 347, 8944981075760282, 67553151745566182, 8654654712812206, 347, 21, 21, 21, 347, 21, 8171015163725582, 6328219975759186, 347] ++ tail) = some tail from by
      intro tail
      rfl) suffix651
  | decide +kernel

theorem ok_root_2_1_8_b24_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_2.l.r.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_8.r.l T2_9.r.r T3_2.l.r T4_1.l.l T5_8.l.r suffix651 = some suffix684 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_2.l.r.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_8.r.l T2_9.r.r T3_2.l.r T4_1.l.l T5_8.l.r ([0, 347, 5, 347, 347, 1075154141891794550, 5, 347, 347, 29782776400103642, 772533065871268430, 347, 347, 498333406971565850, 1155506464534567086, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347] ++ tail) = some tail from by
      intro tail
      rfl) suffix684
  | decide +kernel

theorem ok_root_2_1_8_b24_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_2.l.r.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_8.r.l T2_9.r.r T3_2.l.r T4_1.l.r T5_8.l.l suffix684 = some suffix714 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_2.l.r.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_8.r.l T2_9.r.r T3_2.l.r T4_1.l.r T5_8.l.l ([0, 347, 347, 1594932961201025030, 347, 1369955513117372422, 347, 347, 41104142055174278, 347, 347, 356417594132852742, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347] ++ tail) = some tail from by
      intro tail
      rfl) suffix714
  | decide +kernel

theorem ok_root_2_1_8_b24_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_2.l.r.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_8.r.l T2_9.r.r T3_2.l.r T4_1.l.r T5_8.l.r suffix714 = some suffix746 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_2.l.r.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_8.r.l T2_9.r.r T3_2.l.r T4_1.l.r T5_8.l.r ([0, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347] ++ tail) = some tail from by
      intro tail
      rfl) suffix746
  | decide +kernel

theorem ok_root_2_1_8_b24_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_2.l.l.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_8.r.r T2_9.r.l T3_2.l.l T4_1.l.l T5_8.l.l suffix746 = some suffix757 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_2.l.l.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_8.r.r T2_9.r.l T3_2.l.l T4_1.l.l T5_8.l.l ([0, 1661824129014909178, 783623160779728774, 21, 54039053487345182, 21, 207162910484089310, 8877151261873902, 347, 21, 256702016742578630] ++ tail) = some tail from by
      intro tail
      rfl) suffix757
  | decide +kernel

theorem ok_root_2_1_8_b24_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_2.l.l.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_8.r.r T2_9.r.l T3_2.l.l T4_1.l.l T5_8.l.r suffix757 = some suffix758 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_2.l.l.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_8.r.r T2_9.r.l T3_2.l.l T4_1.l.l T5_8.l.r ([558442427967380766] ++ tail) = some tail from by
      intro tail
      rfl) suffix758
  | decide +kernel

theorem ok_root_2_1_8_b24_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_2.l.l.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_8.r.r T2_9.r.l T3_2.l.l T4_1.l.r T5_8.l.l suffix758 = some suffix759 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_2.l.l.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_8.r.r T2_9.r.l T3_2.l.l T4_1.l.r T5_8.l.l ([449723281077556878] ++ tail) = some tail from by
      intro tail
      rfl) suffix759
  | decide +kernel

theorem ok_root_2_1_8_b24_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_2.l.l.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_8.r.r T2_9.r.l T3_2.l.l T4_1.l.r T5_8.l.r suffix759 = some suffix760 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_2.l.l.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_8.r.r T2_9.r.l T3_2.l.l T4_1.l.r T5_8.l.r ([1291249580730550598] ++ tail) = some tail from by
      intro tail
      rfl) suffix760
  | decide +kernel

theorem ok_root_2_1_8_b24_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_2.l.r.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_8.r.r T2_9.r.l T3_2.l.r T4_1.l.l T5_8.l.l suffix760 = some suffix782 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_2.l.r.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_8.r.r T2_9.r.l T3_2.l.r T4_1.l.l T5_8.l.l ([0, 1523, 1206961890430494278, 1523, 1558242983152366910, 540429905092974350, 666530411438549074, 391810997629941134, 347, 887207351026693638, 95, 1523, 347, 1523, 3512715356102130958, 1523, 1535724518093786998, 1523, 725076742717360190, 1823954902818459462, 1523, 1523] ++ tail) = some tail from by
      intro tail
      rfl) suffix782
  | decide +kernel

theorem ok_root_2_1_8_b24_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_2.l.r.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_8.r.r T2_9.r.l T3_2.l.r T4_1.l.l T5_8.l.r suffix782 = some suffix802 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_2.l.r.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_8.r.r T2_9.r.l T3_2.l.r T4_1.l.l T5_8.l.r ([0, 4484362673433090642, 4466304552089426394, 5, 837666845388581350, 5, 347, 347, 95, 95, 95, 95, 4097585173837823070, 4241762020396899390, 2886803552075202550, 347, 347, 95, 95, 95] ++ tail) = some tail from by
      intro tail
      rfl) suffix802
  | decide +kernel

theorem ok_root_2_1_8_b24_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_2.l.r.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_8.r.r T2_9.r.l T3_2.l.r T4_1.l.r T5_8.l.l suffix802 = some suffix835 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_2.l.r.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_8.r.r T2_9.r.l T3_2.l.r T4_1.l.r T5_8.l.l ([0, 959264001447142258, 1175436406005974126, 3181328374029271246, 4122747139016450758, 1523, 1603278769564132202, 3433582824192499718, 4320940827251794430, 162127228414878554, 347, 593742549649011322, 347, 1523, 347, 1523, 347, 1523, 1251997435733046830, 3290231809599742286, 4249577265149633738, 1523, 1523, 1523, 1523, 1523, 347, 1523, 347, 1523, 347, 1523, 347] ++ tail) = some tail from by
      intro tail
      rfl) suffix835
  | decide +kernel

theorem ok_root_2_1_8_b24_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_2.l.r.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_8.r.r T2_9.r.l T3_2.l.r T4_1.l.r T5_8.l.r suffix835 = some suffix868 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_2.l.r.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_8.r.r T2_9.r.l T3_2.l.r T4_1.l.r T5_8.l.r ([0, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 4304183409502509474, 4475179457895987746, 4501787640005859074, 4591859632368490554, 4538476143216646514, 4610349062284212738, 4609918140326442650, 347, 347, 347, 347, 347, 347, 347, 347, 347] ++ tail) = some tail from by
      intro tail
      rfl) suffix868
  | decide +kernel

theorem ok_root_2_1_8_b24_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_2.l.l.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_8.r.r T2_9.r.r T3_2.l.l T4_1.l.l T5_8.l.l suffix868 = some suffix881 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_2.l.l.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_8.r.r T2_9.r.r T3_2.l.l T4_1.l.l T5_8.l.l ([0, 21, 21, 21, 21, 347, 21, 347, 21, 21, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix881
  | decide +kernel

theorem ok_root_2_1_8_b24_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_2.l.l.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_8.r.r T2_9.r.r T3_2.l.l T4_1.l.l T5_8.l.r suffix881 = some suffix901 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_2.l.l.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_8.r.r T2_9.r.r T3_2.l.l T4_1.l.l T5_8.l.r ([0, 512544808214106110, 340673726423617106, 8419629798452414, 341430529221992118, 347, 347, 21, 1308807156380409854, 21, 7641244323098514, 347, 347, 21, 1265332721771057150, 347, 347, 21, 347, 347] ++ tail) = some tail from by
      intro tail
      rfl) suffix901
  | decide +kernel

theorem ok_root_2_1_8_b24_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_2.l.l.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_8.r.r T2_9.r.r T3_2.l.l T4_1.l.r T5_8.l.l suffix901 = some suffix902 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_2.l.l.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_8.r.r T2_9.r.r T3_2.l.l T4_1.l.r T5_8.l.l ([7421346470615102] ++ tail) = some tail from by
      intro tail
      rfl) suffix902
  | decide +kernel

theorem ok_root_2_1_8_b24_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_2.l.l.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_8.r.r T2_9.r.r T3_2.l.l T4_1.l.r T5_8.l.r suffix902 = some suffix935 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_2.l.l.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_8.r.r T2_9.r.r T3_2.l.l T4_1.l.r T5_8.l.r ([0, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 359597484044889830, 322680837110816326, 1893228035115943562, 3762546390804199570, 347, 347, 347, 347, 21, 908250006708105214, 21, 347, 347, 347, 347, 347] ++ tail) = some tail from by
      intro tail
      rfl) suffix935
  | decide +kernel

theorem ok_root_2_1_8_b24_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_2.l.r.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_8.r.r T2_9.r.r T3_2.l.r T4_1.l.l T5_8.l.l suffix935 = some suffix967 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_2.l.r.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_8.r.r T2_9.r.r T3_2.l.r T4_1.l.l T5_8.l.l ([0, 21, 8882141446998346, 8570039168357974, 347, 270214683058804322, 391811615559346106, 58545509649056906, 347, 21, 21, 21, 347, 21, 8544307465005194, 21, 347, 21, 269774231672540774, 21, 347, 8073361987791950, 576001371197845046, 1523, 347, 21, 21, 347, 21, 21, 21, 347] ++ tail) = some tail from by
      intro tail
      rfl) suffix967
  | decide +kernel

theorem ok_root_2_1_8_b24_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_2.l.r.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_8.r.r T2_9.r.r T3_2.l.r T4_1.l.l T5_8.l.r suffix967 = some suffix1000 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_2.l.r.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_8.r.r T2_9.r.r T3_2.l.r T4_1.l.l T5_8.l.r ([0, 347, 347, 347, 347, 95, 95, 95, 95, 347, 347, 347, 347, 347, 347, 347, 347, 1508571064867024894, 2886531010798198782, 347, 347, 95, 95, 95, 95, 242673554970357470, 1616402446728499198, 347, 347, 503855919308836518, 347, 347, 95] ++ tail) = some tail from by
      intro tail
      rfl) suffix1000
  | decide +kernel

theorem ok_root_2_1_8_b24_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_2.l.r.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_8.r.r T2_9.r.r T3_2.l.r T4_1.l.r T5_8.l.l suffix1000 = some suffix1033 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_2.l.r.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_8.r.r T2_9.r.r T3_2.l.r T4_1.l.r T5_8.l.l ([0, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 1523, 347, 8292206882649238, 347, 1523, 347, 1523, 347, 21, 347, 21, 347, 1523, 347, 347, 347] ++ tail) = some tail from by
      intro tail
      rfl) suffix1033
  | decide +kernel

theorem ok_root_2_1_8_b24_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_2.l.r.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_8.r.r T2_9.r.r T3_2.l.r T4_1.l.r T5_8.l.r suffix1033 = some suffix1066 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_2.l.r.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_8.r.r T2_9.r.r T3_2.l.r T4_1.l.r T5_8.l.r ([0, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 95, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347] ++ tail) = some tail from by
      intro tail
      rfl) suffix1066
  | decide +kernel

theorem ok_root_2_1_8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_2.l.v).add T4_1.l.v).add T5_8.l.v) T1_8.r T2_9.r T3_2.l T4_1.l T5_8.l suffix423 = some suffix1066 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_9.r T3_2.l T4_1.l T5_8.l suffix424 = some suffix1066
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix746)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix542)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix454)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix426)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix425)
            · exact ok_root_2_1_8_b24_b0
            · exact ok_root_2_1_8_b24_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix446)
            · exact ok_root_2_1_8_b24_b2
            · exact ok_root_2_1_8_b24_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix497)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix478)
            · exact ok_root_2_1_8_b24_b4
            · exact ok_root_2_1_8_b24_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix521)
            · exact ok_root_2_1_8_b24_b6
            · exact ok_root_2_1_8_b24_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix618)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix572)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix543)
            · exact ok_root_2_1_8_b24_b8
            · exact ok_root_2_1_8_b24_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix596)
            · exact ok_root_2_1_8_b24_b10
            · exact ok_root_2_1_8_b24_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix684)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix651)
            · exact ok_root_2_1_8_b24_b12
            · exact ok_root_2_1_8_b24_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix714)
            · exact ok_root_2_1_8_b24_b14
            · exact ok_root_2_1_8_b24_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix868)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix760)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix758)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix757)
            · exact ok_root_2_1_8_b24_b16
            · exact ok_root_2_1_8_b24_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix759)
            · exact ok_root_2_1_8_b24_b18
            · exact ok_root_2_1_8_b24_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix802)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix782)
            · exact ok_root_2_1_8_b24_b20
            · exact ok_root_2_1_8_b24_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix835)
            · exact ok_root_2_1_8_b24_b22
            · exact ok_root_2_1_8_b24_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix935)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix901)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix881)
            · exact ok_root_2_1_8_b24_b24
            · exact ok_root_2_1_8_b24_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix902)
            · exact ok_root_2_1_8_b24_b26
            · exact ok_root_2_1_8_b24_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1000)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix967)
            · exact ok_root_2_1_8_b24_b28
            · exact ok_root_2_1_8_b24_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1033)
            · exact ok_root_2_1_8_b24_b30
            · exact ok_root_2_1_8_b24_b31

theorem ok_root_2_1_8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_2.l.v).add T4_1.l.v).add T5_8.r.v) T1_8.r T2_9.r T3_2.l T4_1.l T5_8.r suffix1066 = some suffix1180 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_2.l.v).add T4_1.l.v).add T5_8.r.v) T1_8.r T2_9.r T3_2.l T4_1.l T5_8.r ([0, 3726835248860764810, 4221729255966505154, 5, 4329956882459400074, 3100237432285567866, 1748999154959444534, 0, 347, 347, 5, 347, 5, 347, 5, 5, 347, 5, 347, 5, 347, 347, 5, 347, 347, 5, 0, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 4041190421148211594, 3682528529037139070, 3763091748034296362, 3700525936354007930, 4312742008872524186, 1070014985629302782, 1281068210431389090, 3996654586726194238, 0, 5, 347, 5, 347, 347, 3443996790334955062, 347, 347, 347, 5, 347, 347, 347, 5, 95, 347, 2958324808154415102, 347, 347, 3111473618073337854, 347, 347, 3555892186853678102, 0, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 3996822227512204082] ++ tail) = some tail from by
      intro tail
      rfl) suffix1180
  | decide +kernel

theorem ok_root_2_1_8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_2.l.v).add T4_1.r.v).add T5_8.l.v) T1_8.r T2_9.r T3_2.l T4_1.r T5_8.l suffix1180 = some suffix1326 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_2.l.v).add T4_1.r.v).add T5_8.l.v) T1_8.r T2_9.r T3_2.l T4_1.r T5_8.l ([0, 2388519175450100102, 9, 2757990584364212230, 3590997593265103438, 1140359038797804022, 9, 1649481472617238534, 2694100472152818318, 2010858015303803566, 3208718046195467666, 0, 3208051102199357582, 9, 3361226360535334918, 3969308586258628942, 2279954067313557510, 347, 9, 2496263205881102342, 347, 9, 3271470413198426358, 4095778051522634406, 3510214043021508638, 4284982124099363302, 3978385918034493782, 1956006829053079582, 1115794312649446466, 2433177266141708342, 9, 1523, 347, 2631441254275899398, 3298026286183899350, 0, 9, 9, 347, 347, 347, 347, 347, 347, 347, 4609355139504936098, 9, 4609399343190864962, 4609504861636761122, 9, 347, 347, 9, 347, 347, 347, 347, 347, 2803219459029630982, 3555205564908855806, 457064200526317050, 0, 347, 347, 9, 347, 347, 9, 347, 347, 9, 347, 842769559541134246, 9, 347, 347, 347, 347, 1271222174001697254, 9, 0, 1158250729882324998, 347, 1748160433605619718, 347, 1505194940906688518, 347, 1982505892229279750, 347, 221405915666968838, 347, 347, 347, 347, 1180610668743208966, 347, 401945059462738070, 347, 1333952335914291206, 2180690080273776870, 825384527898374150, 347, 1667385782399504390, 347, 21, 347, 374563186814218518, 347, 14754783483130430, 347, 563705609522769926, 347, 0, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 1757813458469244934, 2676353632926573094] ++ tail) = some tail from by
      intro tail
      rfl) suffix1326
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay08_09
