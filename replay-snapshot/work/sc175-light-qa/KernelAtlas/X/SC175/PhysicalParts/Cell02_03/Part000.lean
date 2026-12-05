import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell02_03
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay02_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_2.v).add T2_3.v).add v.v) T1_2 T2_3 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix24 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([6827747140061898, 6722460353604218, 7390602264774970, 891268530101876930, 13, 8027751771813850, 21, 17, 2120742431928149978, 5, 7913114364008714, 17, 17, 1175436592769981402, 17, 3247091171147680178, 3557162014530701290, 1355580388777421674, 2615744658801695130, 3435671305888733754, 3700863786770557458, 3466153238747408762, 4060901068627000242, 3601058917621443314] ++ tail) = some tail from by
      intro tail
      rfl) suffix24
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix24 = some suffix240 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([0, 2272576922494386174, 3019251888987053558, 0, 2677680282157469694, 3707773943101349886, 3199860318727564026, 18010410493196762, 1724135393884580306, 1265508030140700874, 1896011136515344610, 3012501889761395214, 1968070520760347402, 0, 3900096695826310070, 1850775334367009570, 0, 17, 2490486356816887182, 1706861286738127754, 1265508438068678102, 17, 17, 2841407389939276770, 2166228852381043186, 1859984035523968214, 17, 1526717200135777074, 0, 3264489611218397370, 3075083340732517106, 3443837550590781714, 2769613444698777890, 0, 648514967173704726, 2291940790778759866, 189148505059642926, 1125896660441336802, 17, 1301536389957331322, 0, 2778716800051017546, 2472181532621317586, 2021918326822906394, 2930880191803074330, 3936141793465804570, 3890648289691081394, 4304051467797735338, 3174674279990470370, 4547999083728396918, 0, 3548014078424070698, 9, 549436835547918134, 2246932696622361410, 2670049645985007674, 17, 17, 774616002135346154, 3413725284259694726, 4033415633199393026, 3314646981380720974, 4197352052886165374, 0, 4609953358182810946, 4610437939819676730, 4609497124075061870, 4282919389299779326, 4466304319795245062, 4610306818945914786, 4611075953355130394, 21, 3030513537766222082, 17, 0, 17, 17, 17, 17, 3918127743268271030, 0, 4609760427229324378, 4151052225846321734, 0, 1044753029762719742, 2039248738886622526, 5, 0, 3065952996644289846, 3290574426048097066, 0, 153118905632395054, 314712193131261950, 1976468915290980022, 224711178693242878, 3238084245423882238, 1016689138596429822, 198155005630623374, 936744648902790310, 666431871907291134, 0, 981780506941312334, 675175333595828222, 13, 2975621519663811242, 2660237604909227654, 1985871937097436574, 4353828556214598530, 3448504177390309374, 2894363211846511958, 2093676854276811026, 13, 1796289745766239294, 13, 1867961333333508094, 0, 1, 13, 1633136767047843838, 2263481719628054526, 1, 1516987404546891702, 13, 1895632819772066902, 2723525493178493274, 2588303155348908914, 3380770560437918626, 4267670827610487546, 0, 2984189739050999054, 989707775490187262, 4061645663140585098, 2002054331330731934, 2588720970491992914, 441349527342440382, 3449753793829567374, 1687790866183233262, 4353716363076836330, 5, 5, 4034721072371735078, 5, 0, 4456426188289858074, 21, 3424795006748073038, 4608818775138032282, 4609821690582285422, 4609932083351661018, 4573969115437404158, 4609522910792621202, 3362807942713878530, 3281540839767243530, 4575652892941933058, 4132765148804998086, 4223672769021222274, 3817222904367744962, 21, 4609954984116414918, 21, 4148560745782582278, 4609220236041779830, 4447586115163551506, 4610719656184555602, 4610125808421709630, 3888516269263035050, 4608740219801228954, 2722700623299484886, 0, 2622935285079481950, 3464641801770507742, 2847807386163355190, 2524629226536050046, 3564748698460101646, 2893493439079390502, 3378735626751843494, 4283290460018973626, 5, 4257151865143171642, 3464650812968410042, 0, 17, 1580688709598489194, 1517418413080018286, 5, 2175084695841954354, 5, 17, 0, 2633844927215093474, 3399012661254710298, 2525565022517766522, 13, 3399184185252455826, 4258830754447999494, 3425796765356833050, 4168424510834607418, 2813980116409787842, 2849753827103639554, 3434847944675362122, 2534252482415041622, 3434856740494334922, 0, 3844354451349711434, 3038073779467701494, 4294235028446251290, 0, 4608502977850304282, 4501409407864439938, 21, 21, 4608669103057231094, 4608493095113935514, 3862452414072333722, 3691042949566040258, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix240
  | decide +kernel

noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_2.v).add T2_3.v).add T3_2.v).add v.v) T1_2 T2_3 T3_2 v L5

noncomputable def run_root_2_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_3.v).add T3_2.v).add T4_0.v).add v.v) T1_2 T2_3 T3_2 T4_0 v

theorem ok_root_2_0_0 : run_root_2_0 T5_0 suffix240 = some suffix240 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix240
  | decide +kernel

theorem ok_root_2_0_1 : run_root_2_0 T5_1 suffix240 = some suffix240 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix240
  | decide +kernel

theorem ok_root_2_0_2 : run_root_2_0 T5_2 suffix240 = some suffix240 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix240
  | decide +kernel

theorem ok_root_2_0_3 : run_root_2_0 T5_3 suffix240 = some suffix240 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix240
  | decide +kernel

theorem ok_root_2_0_4 : run_root_2_0 T5_4 suffix240 = some suffix240 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix240
  | decide +kernel

theorem ok_root_2_0_5 : run_root_2_0 T5_5 suffix240 = some suffix241 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_5 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix241
  | decide +kernel

theorem ok_root_2_0_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_2.l.v).add T4_0.l.v).add T5_6.l.v) T1_2.l T2_3.l T3_2.l T4_0.l T5_6.l suffix242 = some suffix243 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_2.l.v).add T4_0.l.v).add T5_6.l.v) T1_2.l T2_3.l T3_2.l T4_0.l T5_6.l ([674292979833896958] ++ tail) = some tail from by
      intro tail
      rfl) suffix243
  | decide +kernel

theorem ok_root_2_0_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_2.l.v).add T4_0.l.v).add T5_6.r.v) T1_2.l T2_3.l T3_2.l T4_0.l T5_6.r suffix243 = some suffix251 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_2.l.v).add T4_0.l.v).add T5_6.r.v) T1_2.l T2_3.l T3_2.l T4_0.l T5_6.r ([0, 1, 1, 1, 1, 1, 1, 719179064686886910] ++ tail) = some tail from by
      intro tail
      rfl) suffix251
  | decide +kernel

theorem ok_root_2_0_6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_2.l.v).add T4_0.r.v).add T5_6.l.v) T1_2.l T2_3.l T3_2.l T4_0.r T5_6.l suffix251 = some suffix251 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_2.l.v).add T4_0.r.v).add T5_6.l.v) T1_2.l T2_3.l T3_2.l T4_0.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix251
  | decide +kernel

theorem ok_root_2_0_6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_2.l.v).add T4_0.r.v).add T5_6.r.v) T1_2.l T2_3.l T3_2.l T4_0.r T5_6.r suffix251 = some suffix251 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_2.l.v).add T4_0.r.v).add T5_6.r.v) T1_2.l T2_3.l T3_2.l T4_0.r T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix251
  | decide +kernel

theorem ok_root_2_0_6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_2.r.v).add T4_0.l.v).add T5_6.l.v) T1_2.l T2_3.l T3_2.r T4_0.l T5_6.l suffix251 = some suffix252 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_2.r.v).add T4_0.l.v).add T5_6.l.v) T1_2.l T2_3.l T3_2.r T4_0.l T5_6.l ([7888250032844422] ++ tail) = some tail from by
      intro tail
      rfl) suffix252
  | decide +kernel

theorem ok_root_2_0_6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_2.r.v).add T4_0.l.v).add T5_6.r.v) T1_2.l T2_3.l T3_2.r T4_0.l T5_6.r suffix252 = some suffix269 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_2.r.v).add T4_0.l.v).add T5_6.r.v) T1_2.l T2_3.l T3_2.r T4_0.l T5_6.r ([0, 1, 1, 1, 8063536355823310, 21, 7967139724316134, 1, 1, 1, 7470941426929622, 1, 124862749583437822, 1, 7795993900731974, 7787120259403462, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix269
  | decide +kernel

theorem ok_root_2_0_6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_2.r.v).add T4_0.r.v).add T5_6.l.v) T1_2.l T2_3.l T3_2.r T4_0.r T5_6.l suffix269 = some suffix269 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_2.r.v).add T4_0.r.v).add T5_6.l.v) T1_2.l T2_3.l T3_2.r T4_0.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix269
  | decide +kernel

theorem ok_root_2_0_6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_2.r.v).add T4_0.r.v).add T5_6.r.v) T1_2.l T2_3.l T3_2.r T4_0.r T5_6.r suffix269 = some suffix270 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_2.r.v).add T4_0.r.v).add T5_6.r.v) T1_2.l T2_3.l T3_2.r T4_0.r T5_6.r ([313609193713659902] ++ tail) = some tail from by
      intro tail
      rfl) suffix270
  | decide +kernel

theorem ok_root_2_0_6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_2.l.v).add T4_0.l.v).add T5_6.l.v) T1_2.l T2_3.r T3_2.l T4_0.l T5_6.l suffix270 = some suffix270 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_2.l.v).add T4_0.l.v).add T5_6.l.v) T1_2.l T2_3.r T3_2.l T4_0.l T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix270
  | decide +kernel

theorem ok_root_2_0_6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_2.l.v).add T4_0.l.v).add T5_6.r.v) T1_2.l T2_3.r T3_2.l T4_0.l T5_6.r suffix270 = some suffix273 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_2.l.v).add T4_0.l.v).add T5_6.r.v) T1_2.l T2_3.r T3_2.l T4_0.l T5_6.r ([0, 269421273988956158, 530805205630836734] ++ tail) = some tail from by
      intro tail
      rfl) suffix273
  | decide +kernel

theorem ok_root_2_0_6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_2.l.v).add T4_0.r.v).add T5_6.l.v) T1_2.l T2_3.r T3_2.l T4_0.r T5_6.l suffix273 = some suffix273 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_2.l.v).add T4_0.r.v).add T5_6.l.v) T1_2.l T2_3.r T3_2.l T4_0.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix273
  | decide +kernel

theorem ok_root_2_0_6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_2.l.v).add T4_0.r.v).add T5_6.r.v) T1_2.l T2_3.r T3_2.l T4_0.r T5_6.r suffix273 = some suffix273 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_2.l.v).add T4_0.r.v).add T5_6.r.v) T1_2.l T2_3.r T3_2.l T4_0.r T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix273
  | decide +kernel

theorem ok_root_2_0_6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_2.r.v).add T4_0.l.v).add T5_6.l.v) T1_2.l T2_3.r T3_2.r T4_0.l T5_6.l suffix273 = some suffix274 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_2.r.v).add T4_0.l.v).add T5_6.l.v) T1_2.l T2_3.r T3_2.r T4_0.l T5_6.l ([8037406202293646] ++ tail) = some tail from by
      intro tail
      rfl) suffix274
  | decide +kernel

theorem ok_root_2_0_6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_2.r.v).add T4_0.l.v).add T5_6.r.v) T1_2.l T2_3.r T3_2.r T4_0.l T5_6.r suffix274 = some suffix290 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_2.r.v).add T4_0.l.v).add T5_6.r.v) T1_2.l T2_3.r T3_2.r T4_0.l T5_6.r ([0, 8379603393441326, 8160267559284070, 8388485293862134, 8116321998253798, 8326912834883422, 143188714474033150, 7984766647201222, 8090079119674870, 7914363844931150, 7984483405647550, 8432406198931046, 8915233780936318, 8177903063690590, 8423721230536006, 8309355151339054] ++ tail) = some tail from by
      intro tail
      rfl) suffix290
  | decide +kernel

theorem ok_root_2_0_6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_2.r.v).add T4_0.r.v).add T5_6.l.v) T1_2.l T2_3.r T3_2.r T4_0.r T5_6.l suffix290 = some suffix290 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_2.r.v).add T4_0.r.v).add T5_6.l.v) T1_2.l T2_3.r T3_2.r T4_0.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix290
  | decide +kernel

theorem ok_root_2_0_6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_2.r.v).add T4_0.r.v).add T5_6.r.v) T1_2.l T2_3.r T3_2.r T4_0.r T5_6.r suffix290 = some suffix291 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_2.r.v).add T4_0.r.v).add T5_6.r.v) T1_2.l T2_3.r T3_2.r T4_0.r T5_6.r ([7992481288859638] ++ tail) = some tail from by
      intro tail
      rfl) suffix291
  | decide +kernel

theorem ok_root_2_0_6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_2.l.v).add T4_0.l.v).add T5_6.l.v) T1_2.r T2_3.l T3_2.l T4_0.l T5_6.l suffix291 = some suffix292 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_2.l.v).add T4_0.l.v).add T5_6.l.v) T1_2.r T2_3.l T3_2.l T4_0.l T5_6.l ([2019761528034565678] ++ tail) = some tail from by
      intro tail
      rfl) suffix292
  | decide +kernel

theorem ok_root_2_0_6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_2.l.v).add T4_0.l.v).add T5_6.r.v) T1_2.r T2_3.l T3_2.l T4_0.l T5_6.r suffix292 = some suffix305 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_2.l.v).add T4_0.l.v).add T5_6.r.v) T1_2.r T2_3.l T3_2.l T4_0.l T5_6.r ([0, 1, 1, 1, 2235836694710460086, 1, 1632389949385121790, 1, 2909473911789854654, 2991615114811022590, 2271224415985344102, 2793136120194408006, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix305
  | decide +kernel

theorem ok_root_2_0_6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_2.l.v).add T4_0.r.v).add T5_6.l.v) T1_2.r T2_3.l T3_2.l T4_0.r T5_6.l suffix305 = some suffix305 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_2.l.v).add T4_0.r.v).add T5_6.l.v) T1_2.r T2_3.l T3_2.l T4_0.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix305
  | decide +kernel

theorem ok_root_2_0_6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_2.l.v).add T4_0.r.v).add T5_6.r.v) T1_2.r T2_3.l T3_2.l T4_0.r T5_6.r suffix305 = some suffix306 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_2.l.v).add T4_0.r.v).add T5_6.r.v) T1_2.r T2_3.l T3_2.l T4_0.r T5_6.r ([2352139246250237934] ++ tail) = some tail from by
      intro tail
      rfl) suffix306
  | decide +kernel

theorem ok_root_2_0_6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_2.r.v).add T4_0.l.v).add T5_6.l.v) T1_2.r T2_3.l T3_2.r T4_0.l T5_6.l suffix306 = some suffix307 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_2.r.v).add T4_0.l.v).add T5_6.l.v) T1_2.r T2_3.l T3_2.r T4_0.l T5_6.l ([709584004072546302] ++ tail) = some tail from by
      intro tail
      rfl) suffix307
  | decide +kernel

theorem ok_root_2_0_6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_2.r.v).add T4_0.l.v).add T5_6.r.v) T1_2.r T2_3.l T3_2.r T4_0.l T5_6.r suffix307 = some suffix422 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_2.r.v).add T4_0.l.v).add T5_6.r.v) T1_2.r T2_3.l T3_2.r T4_0.l T5_6.r ([0, 1, 1253727970323075070, 1, 1, 700146142865747966, 1, 610583625063104510, 0, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 1, 1, 7418242781532150, 0, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 371, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 1, 574361468231028734, 1, 2432189528338554878, 1811106495779614718, 1640729766137176062, 0, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 2216623063468875742, 952075138488160254, 1496320423146844158, 1, 1658379358320689150] ++ tail) = some tail from by
      intro tail
      rfl) suffix422
  | decide +kernel

theorem ok_root_2_0_6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_2.r.v).add T4_0.r.v).add T5_6.l.v) T1_2.r T2_3.l T3_2.r T4_0.r T5_6.l suffix422 = some suffix422 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_2.r.v).add T4_0.r.v).add T5_6.l.v) T1_2.r T2_3.l T3_2.r T4_0.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix422
  | decide +kernel

theorem ok_root_2_0_6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_2.r.v).add T4_0.r.v).add T5_6.r.v) T1_2.r T2_3.l T3_2.r T4_0.r T5_6.r suffix422 = some suffix423 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_2.r.v).add T4_0.r.v).add T5_6.r.v) T1_2.r T2_3.l T3_2.r T4_0.r T5_6.r ([1514130910924578814] ++ tail) = some tail from by
      intro tail
      rfl) suffix423
  | decide +kernel

theorem ok_root_2_0_6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_2.l.v).add T4_0.l.v).add T5_6.l.v) T1_2.r T2_3.r T3_2.l T4_0.l T5_6.l suffix423 = some suffix424 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_2.l.v).add T4_0.l.v).add T5_6.l.v) T1_2.r T2_3.r T3_2.l T4_0.l T5_6.l ([1795232002518031718] ++ tail) = some tail from by
      intro tail
      rfl) suffix424
  | decide +kernel

theorem ok_root_2_0_6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_2.l.v).add T4_0.l.v).add T5_6.r.v) T1_2.r T2_3.r T3_2.l T4_0.l T5_6.r suffix424 = some suffix437 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_2.l.v).add T4_0.l.v).add T5_6.r.v) T1_2.r T2_3.r T3_2.l T4_0.l T5_6.r ([0, 2299501918830992846, 1043288790921150462, 1525102899737141230, 1650887515168579390, 962852064029843334, 1687939472786005430, 2992151049726336046, 2145650885462597054, 2748781065656081686, 2550666877156203838, 2047107680081812798, 2758499834104126478] ++ tail) = some tail from by
      intro tail
      rfl) suffix437
  | decide +kernel

theorem ok_root_2_0_6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_2.l.v).add T4_0.r.v).add T5_6.l.v) T1_2.r T2_3.r T3_2.l T4_0.r T5_6.l suffix437 = some suffix437 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_2.l.v).add T4_0.r.v).add T5_6.l.v) T1_2.r T2_3.r T3_2.l T4_0.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix437
  | decide +kernel

theorem ok_root_2_0_6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_2.l.v).add T4_0.r.v).add T5_6.r.v) T1_2.r T2_3.r T3_2.l T4_0.r T5_6.r suffix437 = some suffix437 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_2.l.v).add T4_0.r.v).add T5_6.r.v) T1_2.r T2_3.r T3_2.l T4_0.r T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix437
  | decide +kernel

theorem ok_root_2_0_6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_2.r.v).add T4_0.l.v).add T5_6.l.v) T1_2.r T2_3.r T3_2.r T4_0.l T5_6.l suffix437 = some suffix438 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_2.r.v).add T4_0.l.v).add T5_6.l.v) T1_2.r T2_3.r T3_2.r T4_0.l T5_6.l ([70872949858803710] ++ tail) = some tail from by
      intro tail
      rfl) suffix438
  | decide +kernel

theorem ok_root_2_0_6_b29_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.l T3_2.r.l T4_0.l.l T5_6.r.l suffix439 = some suffix440 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.l T3_2.r.l T4_0.l.l T5_6.r.l ([349919655106445310] ++ tail) = some tail from by
      intro tail
      rfl) suffix440
  | decide +kernel

theorem ok_root_2_0_6_b29_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.l T3_2.r.l T4_0.l.l T5_6.r.r suffix440 = some suffix473 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.l T3_2.r.l T4_0.l.l T5_6.r.r ([0, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 1, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619] ++ tail) = some tail from by
      intro tail
      rfl) suffix473
  | decide +kernel

theorem ok_root_2_0_6_b29_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.l T3_2.r.l T4_0.l.r T5_6.r.l suffix473 = some suffix474 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.l T3_2.r.l T4_0.l.r T5_6.r.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix474
  | decide +kernel

theorem ok_root_2_0_6_b29_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.l T3_2.r.l T4_0.l.r T5_6.r.r suffix474 = some suffix475 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.l T3_2.r.l T4_0.l.r T5_6.r.r ([952979501095518206] ++ tail) = some tail from by
      intro tail
      rfl) suffix475
  | decide +kernel

theorem ok_root_2_0_6_b29_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.l T3_2.r.r T4_0.l.l T5_6.r.l suffix475 = some suffix476 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.l T3_2.r.r T4_0.l.l T5_6.r.l ([7760801257008902] ++ tail) = some tail from by
      intro tail
      rfl) suffix476
  | decide +kernel

theorem ok_root_2_0_6_b29_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.l T3_2.r.r T4_0.l.l T5_6.r.r suffix476 = some suffix509 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.l T3_2.r.r T4_0.l.l T5_6.r.r ([0, 619, 619, 619, 619, 619, 371, 371, 371, 619, 619, 619, 619, 619, 371, 371, 371, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 371] ++ tail) = some tail from by
      intro tail
      rfl) suffix509
  | decide +kernel

theorem ok_root_2_0_6_b29_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.l T3_2.r.r T4_0.l.r T5_6.r.l suffix509 = some suffix510 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.l T3_2.r.r T4_0.l.r T5_6.r.l ([34624078389182462] ++ tail) = some tail from by
      intro tail
      rfl) suffix510
  | decide +kernel

theorem ok_root_2_0_6_b29_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.l T3_2.r.r T4_0.l.r T5_6.r.r suffix510 = some suffix511 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.l T3_2.r.r T4_0.l.r T5_6.r.r ([295665516210704382] ++ tail) = some tail from by
      intro tail
      rfl) suffix511
  | decide +kernel

theorem ok_root_2_0_6_b29_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.r T3_2.r.l T4_0.l.l T5_6.r.l suffix511 = some suffix512 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.r T3_2.r.l T4_0.l.l T5_6.r.l ([89339041958985726] ++ tail) = some tail from by
      intro tail
      rfl) suffix512
  | decide +kernel

theorem ok_root_2_0_6_b29_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.r T3_2.r.l T4_0.l.l T5_6.r.r suffix512 = some suffix543 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.r T3_2.r.l T4_0.l.l T5_6.r.r ([0, 8757179591589806, 387252401214438950, 251608761058549758, 297048570635468798, 619, 619, 8344497160036238, 619, 252197257670884958, 13, 8810050249592342, 360283734179073158, 8704540334194470, 198154096376503878, 530620840513994750, 619, 908488167613538182, 1237320781227105966, 619, 619, 619, 619, 513203657727106918, 1508024186135460722, 917912515944390398, 1390877819608939878, 8783576477384550, 648364422612368622, 260607164320833534, 504161274058440526] ++ tail) = some tail from by
      intro tail
      rfl) suffix543
  | decide +kernel

theorem ok_root_2_0_6_b29_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.r T3_2.r.l T4_0.l.r T5_6.r.l suffix543 = some suffix543 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.r T3_2.r.l T4_0.l.r T5_6.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix543
  | decide +kernel

theorem ok_root_2_0_6_b29_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.r T3_2.r.l T4_0.l.r T5_6.r.r suffix543 = some suffix544 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.r T3_2.r.l T4_0.l.r T5_6.r.r ([809597760973283326] ++ tail) = some tail from by
      intro tail
      rfl) suffix544
  | decide +kernel

theorem ok_root_2_0_6_b29_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.r T3_2.r.r T4_0.l.l T5_6.r.l suffix544 = some suffix545 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.r T3_2.r.r T4_0.l.l T5_6.r.l ([8063777267773006] ++ tail) = some tail from by
      intro tail
      rfl) suffix545
  | decide +kernel

theorem ok_root_2_0_6_b29_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.r T3_2.r.r T4_0.l.l T5_6.r.r suffix545 = some suffix578 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.r T3_2.r.r T4_0.l.l T5_6.r.r ([0, 619, 619, 619, 619, 619, 619, 619, 371, 8529188858039662, 8898062292233414, 8441236743876166, 8757368013139430, 8336103872376070, 619, 8274514250763694, 8485285543103830, 619, 619, 619, 619, 619, 619, 619, 619, 8458880402427454, 619, 8326965086756718, 619, 619, 619, 8160302564003438, 619] ++ tail) = some tail from by
      intro tail
      rfl) suffix578
  | decide +kernel

theorem ok_root_2_0_6_b29_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.r T3_2.r.r T4_0.l.r T5_6.r.l suffix578 = some suffix579 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.r T3_2.r.r T4_0.l.r T5_6.r.l ([7940632375926630] ++ tail) = some tail from by
      intro tail
      rfl) suffix579
  | decide +kernel

theorem ok_root_2_0_6_b29_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.r T3_2.r.r T4_0.l.r T5_6.r.r suffix579 = some suffix580 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.r T3_2.r.r T4_0.l.r T5_6.r.r ([26104032058654718] ++ tail) = some tail from by
      intro tail
      rfl) suffix580
  | decide +kernel

theorem ok_root_2_0_6_b29_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.l T3_2.r.l T4_0.l.l T5_6.r.l suffix580 = some suffix581 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.l T3_2.r.l T4_0.l.l T5_6.r.l ([1371111412172070902] ++ tail) = some tail from by
      intro tail
      rfl) suffix581
  | decide +kernel

theorem ok_root_2_0_6_b29_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.l T3_2.r.l T4_0.l.l T5_6.r.r suffix581 = some suffix614 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.l T3_2.r.l T4_0.l.l T5_6.r.r ([0, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 2343378458194746734, 619, 619, 619, 619, 619] ++ tail) = some tail from by
      intro tail
      rfl) suffix614
  | decide +kernel

theorem ok_root_2_0_6_b29_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.l T3_2.r.l T4_0.l.r T5_6.r.l suffix614 = some suffix615 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.l T3_2.r.l T4_0.l.r T5_6.r.l ([1722260156038782646] ++ tail) = some tail from by
      intro tail
      rfl) suffix615
  | decide +kernel

theorem ok_root_2_0_6_b29_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.l T3_2.r.l T4_0.l.r T5_6.r.r suffix615 = some suffix616 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.l T3_2.r.l T4_0.l.r T5_6.r.r ([2172224140105227926] ++ tail) = some tail from by
      intro tail
      rfl) suffix616
  | decide +kernel

theorem ok_root_2_0_6_b29_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.l T3_2.r.r T4_0.l.l T5_6.r.l suffix616 = some suffix617 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.l T3_2.r.r T4_0.l.l T5_6.r.l ([610346534144172030] ++ tail) = some tail from by
      intro tail
      rfl) suffix617
  | decide +kernel

theorem ok_root_2_0_6_b29_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.l T3_2.r.r T4_0.l.l T5_6.r.r suffix617 = some suffix650 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.l T3_2.r.r T4_0.l.l T5_6.r.r ([0, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619] ++ tail) = some tail from by
      intro tail
      rfl) suffix650
  | decide +kernel

theorem ok_root_2_0_6_b29_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.l T3_2.r.r T4_0.l.r T5_6.r.l suffix650 = some suffix651 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.l T3_2.r.r T4_0.l.r T5_6.r.l ([979342533966774270] ++ tail) = some tail from by
      intro tail
      rfl) suffix651
  | decide +kernel

theorem ok_root_2_0_6_b29_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.l T3_2.r.r T4_0.l.r T5_6.r.r suffix651 = some suffix680 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.l T3_2.r.r T4_0.l.r T5_6.r.r ([0, 619, 619, 619, 619, 619, 619, 619, 619, 1, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 1, 619, 619, 619, 619, 619] ++ tail) = some tail from by
      intro tail
      rfl) suffix680
  | decide +kernel

theorem ok_root_2_0_6_b29_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.r T3_2.r.l T4_0.l.l T5_6.r.l suffix680 = some suffix681 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.r T3_2.r.l T4_0.l.l T5_6.r.l ([1236662426372415262] ++ tail) = some tail from by
      intro tail
      rfl) suffix681
  | decide +kernel

theorem ok_root_2_0_6_b29_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.r T3_2.r.l T4_0.l.l T5_6.r.r suffix681 = some suffix714 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.r T3_2.r.l T4_0.l.l T5_6.r.r ([0, 1533925789244857950, 619, 1695835722512080398, 2101071384733031710, 619, 619, 619, 619, 1507404843336080838, 2200914638886157146, 1696204617546734998, 2155580047753223270, 647608920767995846, 619, 1142455557622341350, 1642354545482800534, 2325724175810960638, 2973987109406251898, 2307674721694522622, 2748842544128334862, 619, 619, 619, 619, 2290134608227867774, 2992554893396449946, 2289994136859712670, 2767260996299922290, 1830855656056298926, 2704324706114214762, 1974768757230280046, 2542037231917341710] ++ tail) = some tail from by
      intro tail
      rfl) suffix714
  | decide +kernel

theorem ok_root_2_0_6_b29_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.r T3_2.r.l T4_0.l.r T5_6.r.l suffix714 = some suffix715 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.r T3_2.r.l T4_0.l.r T5_6.r.l ([1641652278806978078] ++ tail) = some tail from by
      intro tail
      rfl) suffix715
  | decide +kernel

theorem ok_root_2_0_6_b29_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.r T3_2.r.l T4_0.l.r T5_6.r.r suffix715 = some suffix716 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.r T3_2.r.l T4_0.l.r T5_6.r.r ([2154815942293462414] ++ tail) = some tail from by
      intro tail
      rfl) suffix716
  | decide +kernel

theorem ok_root_2_0_6_b29_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.r T3_2.r.r T4_0.l.l T5_6.r.l suffix716 = some suffix717 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.r T3_2.r.r T4_0.l.l T5_6.r.l ([268705723310571518] ++ tail) = some tail from by
      intro tail
      rfl) suffix717
  | decide +kernel

theorem ok_root_2_0_6_b29_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.r T3_2.r.r T4_0.l.l T5_6.r.r suffix717 = some suffix750 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.r T3_2.r.r T4_0.l.l T5_6.r.r ([0, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 467135858949242878, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 1295, 619, 1452457053950844630, 619, 619, 619, 619, 619] ++ tail) = some tail from by
      intro tail
      rfl) suffix750
  | decide +kernel

theorem ok_root_2_0_6_b29_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.r T3_2.r.r T4_0.l.r T5_6.r.l suffix750 = some suffix751 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.r T3_2.r.r T4_0.l.r T5_6.r.l ([745665054719975422] ++ tail) = some tail from by
      intro tail
      rfl) suffix751
  | decide +kernel

theorem ok_root_2_0_6_b29_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.r T3_2.r.r T4_0.l.r T5_6.r.r suffix751 = some suffix784 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.r T3_2.r.r T4_0.l.r T5_6.r.r ([0, 619, 619, 1, 619, 619, 619, 682649826927935486, 619, 773099287646052334, 619, 1088131470905581358, 1389801993953877654, 349884393818931198, 619, 583886891066286078, 772993820332744702, 619, 619, 1803280874536443470, 619, 619, 619, 1388976388895154062, 619, 1677496357977333310, 619, 1794546010765139430, 2136652276482186550, 1096655477451792342, 619, 1380276658010857214, 619] ++ tail) = some tail from by
      intro tail
      rfl) suffix784
  | decide +kernel

theorem ok_root_2_0_6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_2.r.v).add T4_0.l.v).add T5_6.r.v) T1_2.r T2_3.r T3_2.r T4_0.l T5_6.r suffix438 = some suffix784 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_3.r T3_2.r T4_0.l T5_6.r suffix439 = some suffix784
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix580)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix511)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix475)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix473)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix440)
            · exact ok_root_2_0_6_b29_b0
            · exact ok_root_2_0_6_b29_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix474)
            · exact ok_root_2_0_6_b29_b2
            · exact ok_root_2_0_6_b29_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix509)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix476)
            · exact ok_root_2_0_6_b29_b4
            · exact ok_root_2_0_6_b29_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix510)
            · exact ok_root_2_0_6_b29_b6
            · exact ok_root_2_0_6_b29_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix544)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix543)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix512)
            · exact ok_root_2_0_6_b29_b8
            · exact ok_root_2_0_6_b29_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix543)
            · exact ok_root_2_0_6_b29_b10
            · exact ok_root_2_0_6_b29_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix578)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix545)
            · exact ok_root_2_0_6_b29_b12
            · exact ok_root_2_0_6_b29_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix579)
            · exact ok_root_2_0_6_b29_b14
            · exact ok_root_2_0_6_b29_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix680)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix616)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix614)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix581)
            · exact ok_root_2_0_6_b29_b16
            · exact ok_root_2_0_6_b29_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix615)
            · exact ok_root_2_0_6_b29_b18
            · exact ok_root_2_0_6_b29_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix650)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix617)
            · exact ok_root_2_0_6_b29_b20
            · exact ok_root_2_0_6_b29_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix651)
            · exact ok_root_2_0_6_b29_b22
            · exact ok_root_2_0_6_b29_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix716)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix714)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix681)
            · exact ok_root_2_0_6_b29_b24
            · exact ok_root_2_0_6_b29_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix715)
            · exact ok_root_2_0_6_b29_b26
            · exact ok_root_2_0_6_b29_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix750)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix717)
            · exact ok_root_2_0_6_b29_b28
            · exact ok_root_2_0_6_b29_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix751)
            · exact ok_root_2_0_6_b29_b30
            · exact ok_root_2_0_6_b29_b31

theorem ok_root_2_0_6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_2.r.v).add T4_0.r.v).add T5_6.l.v) T1_2.r T2_3.r T3_2.r T4_0.r T5_6.l suffix784 = some suffix784 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_2.r.v).add T4_0.r.v).add T5_6.l.v) T1_2.r T2_3.r T3_2.r T4_0.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix784
  | decide +kernel

theorem ok_root_2_0_6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_2.r.v).add T4_0.r.v).add T5_6.r.v) T1_2.r T2_3.r T3_2.r T4_0.r T5_6.r suffix784 = some suffix789 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_2.r.v).add T4_0.r.v).add T5_6.r.v) T1_2.r T2_3.r T3_2.r T4_0.r T5_6.r ([0, 1, 368047870811135998, 1586756609185439742, 1596308530971811550] ++ tail) = some tail from by
      intro tail
      rfl) suffix789
  | decide +kernel

theorem ok_root_2_0_6 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_3.v).add T3_2.v).add T4_0.v).add T5_6.v) T1_2 T2_3 T3_2 T4_0 T5_6 suffix241 = some suffix789 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_2 T2_3 T3_2 T4_0 T5_6 suffix242 = some suffix789
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix291)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix270)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix251)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix251)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix243)
            · exact ok_root_2_0_6_b0
            · exact ok_root_2_0_6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix251)
            · exact ok_root_2_0_6_b2
            · exact ok_root_2_0_6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix269)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix252)
            · exact ok_root_2_0_6_b4
            · exact ok_root_2_0_6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix269)
            · exact ok_root_2_0_6_b6
            · exact ok_root_2_0_6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix273)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix273)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix270)
            · exact ok_root_2_0_6_b8
            · exact ok_root_2_0_6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix273)
            · exact ok_root_2_0_6_b10
            · exact ok_root_2_0_6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix290)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix274)
            · exact ok_root_2_0_6_b12
            · exact ok_root_2_0_6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix290)
            · exact ok_root_2_0_6_b14
            · exact ok_root_2_0_6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix423)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix306)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix305)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix292)
            · exact ok_root_2_0_6_b16
            · exact ok_root_2_0_6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix305)
            · exact ok_root_2_0_6_b18
            · exact ok_root_2_0_6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix422)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix307)
            · exact ok_root_2_0_6_b20
            · exact ok_root_2_0_6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix422)
            · exact ok_root_2_0_6_b22
            · exact ok_root_2_0_6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix437)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix437)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix424)
            · exact ok_root_2_0_6_b24
            · exact ok_root_2_0_6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix437)
            · exact ok_root_2_0_6_b26
            · exact ok_root_2_0_6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix784)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix438)
            · exact ok_root_2_0_6_b28
            · exact ok_root_2_0_6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix784)
            · exact ok_root_2_0_6_b30
            · exact ok_root_2_0_6_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay02_03
