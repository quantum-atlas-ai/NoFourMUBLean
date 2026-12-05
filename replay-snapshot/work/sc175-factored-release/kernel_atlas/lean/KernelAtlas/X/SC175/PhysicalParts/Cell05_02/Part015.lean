import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell05_02.Part014

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay05_02
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_4_3_11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_4.r.v).add T4_3.r.v).add T5_11.l.v) T1_5.l T2_2.l T3_4.r T4_3.r T5_11.l suffix16635 = some suffix16851 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_4.r.v).add T4_3.r.v).add T5_11.l.v) T1_5.l T2_2.l T3_4.r T4_3.r T5_11.l ([0, 0, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 3503797147426710970, 0, 67, 67, 763, 763, 67, 67, 763, 763, 67, 763, 763, 67, 67, 763, 763, 67, 67, 763, 763, 67, 67, 67, 763, 67, 67, 763, 763, 67, 67, 763, 763, 2994889702826231250, 3229078424621032254, 3346171808748897362, 2832761202540581678, 2985883349327668298, 0, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 2850776124792529710, 3584861845995374090, 3003896961976014074, 3148012004031071770, 3255941658300810222, 9, 2985883529531954054, 3102976905069888674, 0, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 763, 67, 67, 67, 67, 3999193711985255538, 0, 67, 67, 763, 763, 67, 67, 175, 439, 67, 763, 763, 763, 67, 67, 763, 763, 175, 763, 175, 763, 67, 67, 175, 175, 763, 763, 763, 763, 67, 67, 175, 763, 4178570801657415782, 3611884796699189758, 3683942167381861190, 3193049567866872270, 3310142917626594078, 0, 67, 67, 67, 763, 67, 67, 67, 67, 763, 763, 763, 763, 67, 67, 67, 763, 4008200799344575690, 0, 763, 763, 763, 763, 67, 67, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 3503796967231268018, 3575732776993104574, 3611743784257381358, 3283121500091867702, 3373193269267252094] ++ tail) = some tail from by
      intro tail
      rfl) suffix16851
  | decide +kernel

theorem ok_root_4_3_11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_4.r.v).add T4_3.r.v).add T5_11.r.v) T1_5.l T2_2.l T3_4.r T4_3.r T5_11.r suffix16851 = some suffix16852 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_4.r.v).add T4_3.r.v).add T5_11.r.v) T1_5.l T2_2.l T3_4.r T4_3.r T5_11.r ([3972170933398980194] ++ tail) = some tail from by
      intro tail
      rfl) suffix16852
  | decide +kernel

theorem ok_root_4_3_11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_4.l.v).add T4_3.l.v).add T5_11.l.v) T1_5.l T2_2.r T3_4.l T4_3.l T5_11.l suffix16852 = some suffix16852 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_4.l.v).add T4_3.l.v).add T5_11.l.v) T1_5.l T2_2.r T3_4.l T4_3.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix16852
  | decide +kernel

theorem ok_root_4_3_11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_4.l.v).add T4_3.l.v).add T5_11.r.v) T1_5.l T2_2.r T3_4.l T4_3.l T5_11.r suffix16852 = some suffix16852 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_4.l.v).add T4_3.l.v).add T5_11.r.v) T1_5.l T2_2.r T3_4.l T4_3.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix16852
  | decide +kernel

theorem ok_root_4_3_11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_4.l.v).add T4_3.r.v).add T5_11.l.v) T1_5.l T2_2.r T3_4.l T4_3.r T5_11.l suffix16852 = some suffix16853 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_4.l.v).add T4_3.r.v).add T5_11.l.v) T1_5.l T2_2.r T3_4.l T4_3.r T5_11.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix16853
  | decide +kernel

theorem ok_root_4_3_11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_4.l.v).add T4_3.r.v).add T5_11.r.v) T1_5.l T2_2.r T3_4.l T4_3.r T5_11.r suffix16853 = some suffix16853 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_4.l.v).add T4_3.r.v).add T5_11.r.v) T1_5.l T2_2.r T3_4.l T4_3.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix16853
  | decide +kernel

theorem ok_root_4_3_11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_4.r.v).add T4_3.l.v).add T5_11.l.v) T1_5.l T2_2.r T3_4.r T4_3.l T5_11.l suffix16853 = some suffix16854 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_4.r.v).add T4_3.l.v).add T5_11.l.v) T1_5.l T2_2.r T3_4.r T4_3.l T5_11.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix16854
  | decide +kernel

theorem ok_root_4_3_11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_4.r.v).add T4_3.l.v).add T5_11.r.v) T1_5.l T2_2.r T3_4.r T4_3.l T5_11.r suffix16854 = some suffix16854 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_4.r.v).add T4_3.l.v).add T5_11.r.v) T1_5.l T2_2.r T3_4.r T4_3.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix16854
  | decide +kernel

theorem ok_root_4_3_11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_4.r.v).add T4_3.r.v).add T5_11.l.v) T1_5.l T2_2.r T3_4.r T4_3.r T5_11.l suffix16854 = some suffix16858 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_4.r.v).add T4_3.r.v).add T5_11.l.v) T1_5.l T2_2.r T3_4.r T4_3.r T5_11.l ([0, 3084962635275424742, 3584861760306250662, 3346171817406325398] ++ tail) = some tail from by
      intro tail
      rfl) suffix16858
  | decide +kernel

theorem ok_root_4_3_11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_4.r.v).add T4_3.r.v).add T5_11.r.v) T1_5.l T2_2.r T3_4.r T4_3.r T5_11.r suffix16858 = some suffix16858 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_4.r.v).add T4_3.r.v).add T5_11.r.v) T1_5.l T2_2.r T3_4.r T4_3.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix16858
  | decide +kernel

theorem ok_root_4_3_11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_4.l.v).add T4_3.l.v).add T5_11.l.v) T1_5.r T2_2.l T3_4.l T4_3.l T5_11.l suffix16858 = some suffix16860 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_4.l.v).add T4_3.l.v).add T5_11.l.v) T1_5.r T2_2.l T3_4.l T4_3.l T5_11.l ([0, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix16860
  | decide +kernel

theorem ok_root_4_3_11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_4.l.v).add T4_3.l.v).add T5_11.r.v) T1_5.r T2_2.l T3_4.l T4_3.l T5_11.r suffix16860 = some suffix16860 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_4.l.v).add T4_3.l.v).add T5_11.r.v) T1_5.r T2_2.l T3_4.l T4_3.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix16860
  | decide +kernel

theorem ok_root_4_3_11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_4.l.v).add T4_3.r.v).add T5_11.l.v) T1_5.r T2_2.l T3_4.l T4_3.r T5_11.l suffix16860 = some suffix16913 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_4.l.v).add T4_3.r.v).add T5_11.l.v) T1_5.r T2_2.l T3_4.l T4_3.r T5_11.l ([0, 4003935315956866382, 4076157893186903574, 3997067821574081378, 0, 763, 763, 763, 763, 175, 763, 763, 763, 4610698383265699570, 0, 763, 763, 763, 763, 175, 763, 175, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 175, 763, 175, 763, 763, 763, 763, 763, 4557638765246825826, 3977219438462643526, 21, 4610846495281767594, 4611646552784233922, 4589429003303001142, 21, 4609097053490230366, 4611357652172919914, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix16913
  | decide +kernel

theorem ok_root_4_3_11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_4.l.v).add T4_3.r.v).add T5_11.r.v) T1_5.r T2_2.l T3_4.l T4_3.r T5_11.r suffix16913 = some suffix16914 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_4.l.v).add T4_3.r.v).add T5_11.r.v) T1_5.r T2_2.l T3_4.l T4_3.r T5_11.r ([4611672898796353250] ++ tail) = some tail from by
      intro tail
      rfl) suffix16914
  | decide +kernel

theorem ok_root_4_3_11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_4.r.v).add T4_3.l.v).add T5_11.l.v) T1_5.r T2_2.l T3_4.r T4_3.l T5_11.l suffix16914 = some suffix16917 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_4.r.v).add T4_3.l.v).add T5_11.l.v) T1_5.r T2_2.l T3_4.r T4_3.l T5_11.l ([0, 4610963579565691806, 4269208848122978774] ++ tail) = some tail from by
      intro tail
      rfl) suffix16917
  | decide +kernel

theorem ok_root_4_3_11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_4.r.v).add T4_3.l.v).add T5_11.r.v) T1_5.r T2_2.l T3_4.r T4_3.l T5_11.r suffix16917 = some suffix16917 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_4.r.v).add T4_3.l.v).add T5_11.r.v) T1_5.r T2_2.l T3_4.r T4_3.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix16917
  | decide +kernel

theorem ok_root_4_3_11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_4.r.v).add T4_3.r.v).add T5_11.l.v) T1_5.r T2_2.l T3_4.r T4_3.r T5_11.l suffix16917 = some suffix17014 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_4.r.v).add T4_3.r.v).add T5_11.l.v) T1_5.r T2_2.l T3_4.r T4_3.r T5_11.l ([0, 0, 175, 763, 175, 763, 67, 763, 175, 175, 763, 763, 763, 175, 763, 175, 763, 175, 175, 175, 175, 4440547085360595798, 0, 175, 175, 175, 175, 175, 175, 175, 175, 175, 763, 175, 763, 175, 763, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 763, 175, 763, 175, 175, 175, 175, 3783020801450517278, 3945151564328247518, 3990187320058438230, 3476776705218453662, 3575855665050214934, 4539512185400214014, 4395510968593220526, 0, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 3810042304515924854, 3900053900771664254, 3900036085247173358, 3521812641169768718, 3584862812572533374, 4611288966430855518, 21, 4026172042743873542, 4035222887414088222, 4188311112138498054, 4242389251470328214, 3620777853481730054, 3774014375138804022, 4125295120253599790, 21, 3701956952765693966, 3755999924905304478] ++ tail) = some tail from by
      intro tail
      rfl) suffix17014
  | decide +kernel

theorem ok_root_4_3_11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_4.r.v).add T4_3.r.v).add T5_11.r.v) T1_5.r T2_2.l T3_4.r T4_3.r T5_11.r suffix17014 = some suffix17022 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_4.r.v).add T4_3.r.v).add T5_11.r.v) T1_5.r T2_2.l T3_4.r T4_3.r T5_11.r ([0, 4314446038171653266, 3810042201654445154, 4026215919508767614, 3665927460003791686, 3647913026941772702, 4026215447657792414, 3846071771582874246] ++ tail) = some tail from by
      intro tail
      rfl) suffix17022
  | decide +kernel

theorem ok_root_4_3_11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_4.l.v).add T4_3.l.v).add T5_11.l.v) T1_5.r T2_2.r T3_4.l T4_3.l T5_11.l suffix17022 = some suffix17022 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_4.l.v).add T4_3.l.v).add T5_11.l.v) T1_5.r T2_2.r T3_4.l T4_3.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix17022
  | decide +kernel

theorem ok_root_4_3_11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_4.l.v).add T4_3.l.v).add T5_11.r.v) T1_5.r T2_2.r T3_4.l T4_3.l T5_11.r suffix17022 = some suffix17022 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_4.l.v).add T4_3.l.v).add T5_11.r.v) T1_5.r T2_2.r T3_4.l T4_3.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix17022
  | decide +kernel

theorem ok_root_4_3_11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_4.l.v).add T4_3.r.v).add T5_11.l.v) T1_5.r T2_2.r T3_4.l T4_3.r T5_11.l suffix17022 = some suffix17023 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_4.l.v).add T4_3.r.v).add T5_11.l.v) T1_5.r T2_2.r T3_4.l T4_3.r T5_11.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix17023
  | decide +kernel

theorem ok_root_4_3_11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_4.l.v).add T4_3.r.v).add T5_11.r.v) T1_5.r T2_2.r T3_4.l T4_3.r T5_11.r suffix17023 = some suffix17023 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_4.l.v).add T4_3.r.v).add T5_11.r.v) T1_5.r T2_2.r T3_4.l T4_3.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix17023
  | decide +kernel

theorem ok_root_4_3_11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_4.r.v).add T4_3.l.v).add T5_11.l.v) T1_5.r T2_2.r T3_4.r T4_3.l T5_11.l suffix17023 = some suffix17023 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_4.r.v).add T4_3.l.v).add T5_11.l.v) T1_5.r T2_2.r T3_4.r T4_3.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix17023
  | decide +kernel

theorem ok_root_4_3_11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_4.r.v).add T4_3.l.v).add T5_11.r.v) T1_5.r T2_2.r T3_4.r T4_3.l T5_11.r suffix17023 = some suffix17023 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_4.r.v).add T4_3.l.v).add T5_11.r.v) T1_5.r T2_2.r T3_4.r T4_3.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix17023
  | decide +kernel

theorem ok_root_4_3_11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_4.r.v).add T4_3.r.v).add T5_11.l.v) T1_5.r T2_2.r T3_4.r T4_3.r T5_11.l suffix17023 = some suffix17026 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_4.r.v).add T4_3.r.v).add T5_11.l.v) T1_5.r T2_2.r T3_4.r T4_3.r T5_11.l ([0, 3954157595444896230, 3557841377899889006] ++ tail) = some tail from by
      intro tail
      rfl) suffix17026
  | decide +kernel

theorem ok_root_4_3_11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_4.r.v).add T4_3.r.v).add T5_11.r.v) T1_5.r T2_2.r T3_4.r T4_3.r T5_11.r suffix17026 = some suffix17027 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_4.r.v).add T4_3.r.v).add T5_11.r.v) T1_5.r T2_2.r T3_4.r T4_3.r T5_11.r ([4161322615704651034] ++ tail) = some tail from by
      intro tail
      rfl) suffix17027
  | decide +kernel

theorem ok_root_4_3_11 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_2.v).add T3_4.v).add T4_3.v).add T5_11.v) T1_5 T2_2 T3_4 T4_3 T5_11 suffix16419 = some suffix17027 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_5 T2_2 T3_4 T4_3 T5_11 suffix16420 = some suffix17027
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16858)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16852)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16592)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16457)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16457)
            · exact ok_root_4_3_11_b0
            · exact ok_root_4_3_11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16591)
            · exact ok_root_4_3_11_b2
            · exact ok_root_4_3_11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16635)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16634)
            · exact ok_root_4_3_11_b4
            · exact ok_root_4_3_11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16851)
            · exact ok_root_4_3_11_b6
            · exact ok_root_4_3_11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16853)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16852)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16852)
            · exact ok_root_4_3_11_b8
            · exact ok_root_4_3_11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16853)
            · exact ok_root_4_3_11_b10
            · exact ok_root_4_3_11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16854)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16854)
            · exact ok_root_4_3_11_b12
            · exact ok_root_4_3_11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16858)
            · exact ok_root_4_3_11_b14
            · exact ok_root_4_3_11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17022)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16914)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16860)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16860)
            · exact ok_root_4_3_11_b16
            · exact ok_root_4_3_11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16913)
            · exact ok_root_4_3_11_b18
            · exact ok_root_4_3_11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16917)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16917)
            · exact ok_root_4_3_11_b20
            · exact ok_root_4_3_11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17014)
            · exact ok_root_4_3_11_b22
            · exact ok_root_4_3_11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17023)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17022)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17022)
            · exact ok_root_4_3_11_b24
            · exact ok_root_4_3_11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17023)
            · exact ok_root_4_3_11_b26
            · exact ok_root_4_3_11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17023)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17023)
            · exact ok_root_4_3_11_b28
            · exact ok_root_4_3_11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17026)
            · exact ok_root_4_3_11_b30
            · exact ok_root_4_3_11_b31

theorem ok_root_4_3 : run_root_4 T4_3 suffix14302 = some suffix17027 := by
  have h12 : allH [] run_root_4_3 suffix17027 = some suffix17027 := rfl
  have h11 := prepend (f := run_root_4_3) ok_root_4_3_11 h12
  have h10 := prepend (f := run_root_4_3) ok_root_4_3_10 h11
  have h9 := prepend (f := run_root_4_3) ok_root_4_3_9 h10
  have h8 := prepend (f := run_root_4_3) ok_root_4_3_8 h9
  have h7 := prepend (f := run_root_4_3) ok_root_4_3_7 h8
  have h6 := prepend (f := run_root_4_3) ok_root_4_3_6 h7
  have h5 := prepend (f := run_root_4_3) ok_root_4_3_5 h6
  have h4 := prepend (f := run_root_4_3) ok_root_4_3_4 h5
  have h3 := prepend (f := run_root_4_3) ok_root_4_3_3 h4
  have h2 := prepend (f := run_root_4_3) ok_root_4_3_2 h3
  have h1 := prepend (f := run_root_4_3) ok_root_4_3_1 h2
  have h0 := prepend (f := run_root_4_3) ok_root_4_3_0 h1
  exact h0

noncomputable def run_root_4_4 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_2.v).add T3_4.v).add T4_4.v).add v.v) T1_5 T2_2 T3_4 T4_4 v

theorem ok_root_4_4_0 : run_root_4_4 T5_0 suffix17027 = some suffix17029 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_4 T5_0 ([0, 3873091355808753154] ++ tail) = some tail from by
      intro tail
      rfl) suffix17029
  | decide +kernel

theorem ok_root_4_4_1 : run_root_4_4 T5_1 suffix17029 = some suffix17029 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_4 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix17029
  | decide +kernel

theorem ok_root_4_4_2 : run_root_4_4 T5_2 suffix17029 = some suffix17029 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_4 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix17029
  | decide +kernel

theorem ok_root_4_4_3 : run_root_4_4 T5_3 suffix17029 = some suffix17029 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_4 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix17029
  | decide +kernel

theorem ok_root_4_4_4 : run_root_4_4 T5_4 suffix17029 = some suffix17029 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_4 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix17029
  | decide +kernel

theorem ok_root_4_4_5 : run_root_4_4 T5_5 suffix17029 = some suffix17029 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_4 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix17029
  | decide +kernel

theorem ok_root_4_4_6 : run_root_4_4 T5_6 suffix17029 = some suffix17029 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_4 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix17029
  | decide +kernel

theorem ok_root_4_4_7 : run_root_4_4 T5_7 suffix17029 = some suffix17029 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_4 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix17029
  | decide +kernel

theorem ok_root_4_4_8 : run_root_4_4 T5_8 suffix17029 = some suffix17030 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_4 T5_8 ([2549044658821961410] ++ tail) = some tail from by
      intro tail
      rfl) suffix17030
  | decide +kernel

theorem ok_root_4_4_9 : run_root_4_4 T5_9 suffix17030 = some suffix17031 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_4 T5_9 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix17031
  | decide +kernel

theorem ok_root_4_4_10 : run_root_4_4 T5_10 suffix17031 = some suffix17226 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_4 T5_10 ([0, 0, 961273122047129250, 1433958080017593262, 1793841240958039170, 0, 1171819918702034054, 13, 1272680455652505378, 1813508097289222106, 1677819566605940610, 2101615328004323354, 1459311741219724274, 2001040801566558994, 1777066459785065478, 0, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 175, 763, 1490177409603859430, 763, 763, 763, 763, 763, 1562199750525056034, 763, 1940044293376513370, 1846480459890260970, 2253198400066423530, 2137072774517093562, 2507106420126176754, 0, 1507770587794108854, 2057139837378105350, 2264208508502945798, 0, 1742414628090016334, 2013087332286067502, 2130199858726596638, 2319350725181231558, 2057578494879068854, 2328286400576746382, 5, 2535523429775888918, 2282864712330440710, 0, 175, 763, 1544625456928518902, 763, 175, 175, 1877997910423712230, 763, 763, 763, 1199, 763, 763, 763, 1199, 763, 175, 175, 1850976085194117566, 763, 175, 175, 175, 175, 763, 763, 1199, 763, 175, 175, 2166228518390182238, 763, 2193249167457792318, 2517131590014078982, 2697653480410353710, 2427437168041963582, 2526058903028707334, 2796731748912402726, 2427436193269346694, 2670315463899426822, 2850775798828560518, 2598573884990599310, 3008550849690465290, 3271689214272845402, 3001879793336176646, 0, 2724102701125201974, 2994889857471205734, 2796451343197712390, 2967869294499967190, 3009185139025088518, 0, 2008611064256563690, 2459787839436425802, 2443635080413671430, 0, 763, 763, 175, 175, 1760736632207569382, 763, 1587694797777196826, 763, 763, 763, 763, 2318219118894568446, 175, 175, 2444108802186400946, 4302363705564004358, 763, 2372979195643933014, 2693895854996064858, 2749439788430913742, 3273118578844160390, 2579854507332481646, 3224722958357030874, 1, 4275465373746470918, 3529618299160702982, 3218895253049806854, 2347684497454678022, 0, 2642818955062915078, 0, 175, 175, 175, 175, 175, 175, 175, 175, 175, 1, 763, 175, 175, 1, 175, 175, 175, 175, 175, 175, 175, 1, 175, 175, 2580401045644988422, 1, 2904520348486500358, 1, 2795923638404214790, 3084751710396297222, 2742592062963126278, 1, 3021701830799245318, 1, 1, 1, 1, 3165500351334612998, 1, 1, 2984872178160259078, 3350684439829893422, 4257441005738913974, 3019824123933323270, 0, 2939924339781652486, 3255897094610087942, 1, 3120851313860087814, 2895671032104144902, 3209955247727513606] ++ tail) = some tail from by
      intro tail
      rfl) suffix17226
  | decide +kernel

theorem ok_root_4_4_11 : run_root_4_4 T5_11 suffix17226 = some suffix17339 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_4 T5_11 ([0, 0, 13, 2570592221362476698, 13, 2732598662511294202, 0, 2328339022666667218, 13, 2499494405291242294, 2661623708375012442, 2562403057828181314, 2688645529301545854, 2975749062482076690, 2967868122548135010, 2427436004416271126, 13, 2841768376369508798, 2976876098868921102, 2562544834698416582, 2706659713507119894, 2958861060569117502, 3093968834616423602, 2625594276166898534, 2967869114203370006, 3075955256118436710, 2715667170309059094, 3453834309371692626, 3003324813573928026, 13, 3701576268927661098, 0, 2803446794798246274, 0, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 2301335859019354630, 763, 763, 763, 763, 3345871063810106706, 2634126401178268678, 3327548802078921826, 13, 13, 3537542330269722602, 4609329291847254494, 3792027017875153750, 3048932856332300534, 4116286001958953078, 3882098821234500510, 3557126830301456026, 3174074571673117874, 0, 4169088795392184326, 3274113464090092294, 2769710151521055078, 2922832246760084222, 3111984714805502070, 3229078047376957926, 2841768385244721254, 2949854492791669206, 3265106427885101470, 3346170980634166102, 2895810846430433726, 13, 3184042257127710942, 3274114009106440774, 2931840334674710726, 3030919255851831854, 3382183023220408326, 3485783123317522918, 2994890609597116430, 3120991119948431814, 3228920284831088646, 3400215159676231918, 1, 3120991613664149702, 3467768913644396614, 3521811851432583734, 3075955316839518302, 3175034255196422678, 3319097778728763398, 3427236722904637782, 1, 3166027584000327966, 3909120324601652174, 3521714068806316038, 3444879887052727346, 3664505135971468674, 0, 3373192664172286454, 3247092591630410046, 3319149953689600678, 3012905059113718046, 3557840785773461630, 3373193690509713454, 3963163382301434930, 3819012907291021326, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix17339
  | decide +kernel

theorem ok_root_4_4 : run_root_4 T4_4 suffix17027 = some suffix17339 := by
  have h12 : allH [] run_root_4_4 suffix17339 = some suffix17339 := rfl
  have h11 := prepend (f := run_root_4_4) ok_root_4_4_11 h12
  have h10 := prepend (f := run_root_4_4) ok_root_4_4_10 h11
  have h9 := prepend (f := run_root_4_4) ok_root_4_4_9 h10
  have h8 := prepend (f := run_root_4_4) ok_root_4_4_8 h9
  have h7 := prepend (f := run_root_4_4) ok_root_4_4_7 h8
  have h6 := prepend (f := run_root_4_4) ok_root_4_4_6 h7
  have h5 := prepend (f := run_root_4_4) ok_root_4_4_5 h6
  have h4 := prepend (f := run_root_4_4) ok_root_4_4_4 h5
  have h3 := prepend (f := run_root_4_4) ok_root_4_4_3 h4
  have h2 := prepend (f := run_root_4_4) ok_root_4_4_2 h3
  have h1 := prepend (f := run_root_4_4) ok_root_4_4_1 h2
  have h0 := prepend (f := run_root_4_4) ok_root_4_4_0 h1
  exact h0

theorem ok_root_4_5 : run_root_4 T4_5 suffix17339 = some suffix17343 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_5 ([13, 2039827172417448362, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix17343
  | decide +kernel

theorem ok_root_4_6 : run_root_4 T4_6 suffix17343 = some suffix17345 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_6 ([162125238487509546, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix17345
  | decide +kernel

theorem ok_root_4_7 : run_root_4 T4_7 suffix17345 = some suffix17346 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_7 ([8107303205824570] ++ tail) = some tail from by
      intro tail
      rfl) suffix17346
  | decide +kernel

theorem ok_root_4_8 : run_root_4 T4_8 suffix17346 = some suffix17347 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_8 ([8812399019872278] ++ tail) = some tail from by
      intro tail
      rfl) suffix17347
  | decide +kernel

theorem ok_root_4_9 : run_root_4 T4_9 suffix17347 = some suffix17359 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_9 ([0, 2244371467891187718, 2641303060162592774, 2731638776326914054, 0, 1317412839529161158, 2065318197337202694, 1345270065128243646, 2200346326873694214, 2497715654353117190, 2119782927467757574, 8725369099358358] ++ tail) = some tail from by
      intro tail
      rfl) suffix17359
  | decide +kernel

theorem ok_root_4_10 : run_root_4 T4_10 suffix17359 = some suffix17382 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_10 ([0, 2954405333481194618, 3189199443868918542, 3315379288011964422, 17, 3262087711341068294, 3706471080779965358, 0, 2351846572736185682, 2694643511242564614, 2163904849998816554, 3197969147928160074, 2820665137552212198, 3377796475221017938, 3001327851089027078, 2596531890288918662, 3472978997168784326, 3135925906298684554, 2812255617012973574, 2551407658467393542, 3225404163167339086, 3027725166246847190, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix17382
  | decide +kernel

theorem ok_root_4_11 : run_root_4 T4_11 suffix17382 = some suffix17384 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_11 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix17384
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix14298 = some suffix17384 := by
  have h12 : allH [] run_root_4 suffix17384 = some suffix17384 := rfl
  have h11 := prepend (f := run_root_4) ok_root_4_11 h12
  have h10 := prepend (f := run_root_4) ok_root_4_10 h11
  have h9 := prepend (f := run_root_4) ok_root_4_9 h10
  have h8 := prepend (f := run_root_4) ok_root_4_8 h9
  have h7 := prepend (f := run_root_4) ok_root_4_7 h8
  have h6 := prepend (f := run_root_4) ok_root_4_6 h7
  have h5 := prepend (f := run_root_4) ok_root_4_5 h6
  have h4 := prepend (f := run_root_4) ok_root_4_4 h5
  have h3 := prepend (f := run_root_4) ok_root_4_3 h4
  have h2 := prepend (f := run_root_4) ok_root_4_2 h3
  have h1 := prepend (f := run_root_4) ok_root_4_1 h2
  have h0 := prepend (f := run_root_4) ok_root_4_0 h1
  exact h0

theorem ok_root_5 : run_root T3_5 suffix17384 = some suffix17442 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([2765904963776866842, 3072448436233889874, 0, 0, 3624849765290859082, 0, 0, 3309123953614794758, 3494035034370253574, 2885569733102571526, 3417754998190206982, 9, 3146637704959528966, 3575196146600251678, 3372261751925645318, 3520906850200379398, 0, 3575161073896154442, 3728810694232695478, 3872934266084304178, 3575257324113896530, 4115945156368843526, 4089186943515328518, 4197352069794767678, 3953885371593023870, 0, 4071250211368928426, 0, 0, 2660310398413180934, 3030198822622105606, 2939419140000321542, 3381497039299129350, 3092897606040092678, 1, 3237012716555067398, 3101847433180594182, 0, 3548833195551232270, 3746990960671433778, 3855077858014990750, 3566417157248770054, 3972171423285723646, 3309553391569387526, 3774012438902333774, 3773723348265086982, 3990185812735787694, 3512312002631528454, 3864084413871583718, 0, 2336545778603829818, 0, 197547062632795142, 8406370032446106, 2739389194952179718, 3036890498002141190, 2693161310281705186, 3278664505934947562] ++ tail) = some tail from by
      intro tail
      rfl) suffix17442
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix17442 = some suffix17448 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([2415498940241308026, 2613859479366502370, 0, 9, 2262553034064978750, 2839101746460070630] ++ tail) = some tail from by
      intro tail
      rfl) suffix17448
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix17448 = some suffix17451 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([2038093738671158794, 1206586455256577490, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix17451
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix17451 = some suffix17454 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([936087788753154054, 1409335056248541190, 1895345738606436358] ++ tail) = some tail from by
      intro tail
      rfl) suffix17454
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix17454 = some suffix17467 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([0, 0, 1885199714751252650, 0, 2075075921469931526, 2642547178046332934, 2273027880221712390, 2696801616826859526, 1405120413489885854, 3165078962274570798, 3138303560625324838, 0, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix17467
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix17467 = some suffix17524 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([1489959771460082090, 0, 0, 3877774810190948978, 3127805561041742346, 4445060594098580426, 3843780861301959490, 0, 1454660111595814082, 0, 3218721918388759218, 4079282955002846066, 0, 0, 1272772313605818306, 9, 3236226323892046346, 9, 3619560263957559522, 2759710697517001410, 0, 1291458917446379890, 4007525184251631386, 2958335308410677850, 3247093493235259818, 4527835897529374986, 0, 4609867126407609018, 9, 4574137379903773058, 4512216877958708302, 0, 4195949412423309434, 4151682764099295890, 5, 5, 0, 9, 0, 2579883165612485450, 3682913015848725130, 4242106917524085338, 0, 0, 2795739693686775814, 3201722465150009350, 3728652974443716798, 3900096695826310070, 3538274735117158218, 3466401635694258242, 0, 4087133880092870002, 3591843122010933378, 9, 4608184040734942158, 4463708108570978546, 3406685527102294546] ++ tail) = some tail from by
      intro tail
      rfl) suffix17524
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix17524 = some suffix17543 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([279221358238612426, 1480653736819825274, 2038691020715072082, 4608548026108972054, 3951927515279482878, 1516572831566011050, 1777394538936015666, 0, 0, 0, 3557162014530701290, 4430347250746271858, 4566083090771479074, 3790808234871212690, 21, 3646044423875291482, 3628223101325576834, 4283819227353573618, 3442643981146802802] ++ tail) = some tail from by
      intro tail
      rfl) suffix17543
  | decide +kernel

theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_5.v).add T2_2.v) T1_5 T2_2 L3 L4 L5 suffix0 = some suffix17543 := by
  have h12 : allH [] run_root suffix17543 = some suffix17543 := rfl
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

end NoFourMUBs.KernelAtlas.X.SC175.Replay05_02
