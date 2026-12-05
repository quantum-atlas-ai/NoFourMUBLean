import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell07_08
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay07_08
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_7.v).add T2_8.v).add v.v) T1_7 T2_8 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix49 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([3082813244586718770, 2822387499060424830, 7725128945755866, 0, 1867349989445868590, 3037660364759399822, 0, 2148212846248405074, 1499695153022777442, 0, 0, 0, 818450075011455106, 8167480643459026, 1245957787938371786, 368270432085293122, 21, 7363162042349930, 882041429166942538, 1228537125254621578, 233215219721140946, 0, 8071655237818146, 8212027419449186, 21, 7574950734059690, 8730593255729418, 125982048941111754, 21, 8097815531063826, 0, 1723040281109043482, 1142542121873938642, 1804254607303948674, 25104057185974946, 1096371429760031594, 1723691191371737570, 0, 404739470525462578, 1525889588885715386, 7583368576784762, 538831870993890162, 1098557257332202146, 8404930917800890, 0, 9, 7408675826427882, 7575252734879954, 1804202906485119642] ++ tail) = some tail from by
      intro tail
      rfl) suffix49
  | decide +kernel

noncomputable def run_root_1 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_7.v).add T2_8.v).add T3_1.v).add v.v) T1_7 T2_8 T3_1 v L5

theorem ok_root_1_0 : run_root_1 T4_0 suffix49 = some suffix55 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_0 ([3571994617848658466, 3046582300636935866, 3011283777159647238, 647733710726758406, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix55
  | decide +kernel

theorem ok_root_1_1 : run_root_1 T4_1 suffix55 = some suffix59 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_1 ([3378995041111372334, 3019745362437230598, 1, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix59
  | decide +kernel

theorem ok_root_1_2 : run_root_1 T4_2 suffix59 = some suffix59 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix59
  | decide +kernel

theorem ok_root_1_3 : run_root_1 T4_3 suffix59 = some suffix59 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix59
  | decide +kernel

theorem ok_root_1_4 : run_root_1 T4_4 suffix59 = some suffix59 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix59
  | decide +kernel

theorem ok_root_1_5 : run_root_1 T4_5 suffix59 = some suffix59 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix59
  | decide +kernel

theorem ok_root_1_6 : run_root_1 T4_6 suffix59 = some suffix59 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix59
  | decide +kernel

theorem ok_root_1_7 : run_root_1 T4_7 suffix59 = some suffix59 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix59
  | decide +kernel

theorem ok_root_1_8 : run_root_1 T4_8 suffix59 = some suffix61 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_8 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix61
  | decide +kernel

noncomputable def run_root_1_9 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_8.v).add T3_1.v).add T4_9.v).add v.v) T1_7 T2_8 T3_1 T4_9 v

theorem ok_root_1_9_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.l.v).add T3_1.l.v).add T4_9.l.v).add T5_0.l.v) T1_7.l T2_8.l T3_1.l T4_9.l T5_0.l suffix62 = some suffix66 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.l.v).add T3_1.l.v).add T4_9.l.v).add T5_0.l.v) T1_7.l T2_8.l T3_1.l T4_9.l T5_0.l ([0, 340839816037808226, 539059772657923842, 1273296045101426818] ++ tail) = some tail from by
      intro tail
      rfl) suffix66
  | decide +kernel

theorem ok_root_1_9_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.l.v).add T3_1.l.v).add T4_9.l.v).add T5_0.r.v) T1_7.l T2_8.l T3_1.l T4_9.l T5_0.r suffix66 = some suffix83 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.l.v).add T3_1.l.v).add T4_9.l.v).add T5_0.r.v) T1_7.l T2_8.l T3_1.l T4_9.l T5_0.r ([0, 152045122396092170, 116333405347509650, 1269295361476006802, 333201396721512678, 7371657504897186, 7715091381991242, 1106317265446618646, 8027649359844458, 503457585441773570, 161703129060996738, 900302118398981642, 1481681596209824870, 52688604760873370, 8009296591427618, 323010136139254098, 616990533243983198] ++ tail) = some tail from by
      intro tail
      rfl) suffix83
  | decide +kernel

theorem ok_root_1_9_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.l.v).add T3_1.l.v).add T4_9.r.v).add T5_0.l.v) T1_7.l T2_8.l T3_1.l T4_9.r T5_0.l suffix83 = some suffix216 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.l.v).add T3_1.l.v).add T4_9.r.v).add T5_0.l.v) T1_7.l T2_8.l T3_1.l T4_9.r T5_0.l ([0, 13, 565914244189337754, 13, 827017469351418058, 1069789637179226450, 0, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 399, 579, 399, 399, 579, 399, 1272319678881347986, 0, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 399, 579, 579, 579, 399, 579, 579, 132996934355769938, 448116966767221370, 1528986573299124338, 915308254139251910, 0, 141221281423875182, 579, 267330867032898646, 579, 579, 579, 579, 579, 5831938077973798, 59404422613868118, 5770253816446302, 9, 9, 347151451936816830, 321506003872709718, 399, 13, 399, 579, 399, 579, 399, 399, 399, 399, 644116425768636366, 399, 980333370602387754, 13, 2061725095399585986, 13, 0, 579, 579, 579, 579, 579, 399, 399, 579, 399, 579, 399, 579, 579, 399, 399, 399, 655608004866423458, 889698428361538242, 997485752829635538, 0, 399, 399, 399, 13, 399, 399, 399, 399, 399, 399, 399, 399] ++ tail) = some tail from by
      intro tail
      rfl) suffix216
  | decide +kernel

theorem ok_root_1_9_0_b3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.l T3_1.l.l T4_9.r.l T5_0.r.l suffix217 = some suffix218 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.l T3_1.l.l T4_9.r.l T5_0.r.l ([332114254708602714] ++ tail) = some tail from by
      intro tail
      rfl) suffix218
  | decide +kernel

theorem ok_root_1_9_0_b3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.l T3_1.l.l T4_9.r.l T5_0.r.r suffix218 = some suffix219 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.l T3_1.l.l T4_9.r.l T5_0.r.r ([296415714594518514] ++ tail) = some tail from by
      intro tail
      rfl) suffix219
  | decide +kernel

theorem ok_root_1_9_0_b3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.l T3_1.l.l T4_9.r.r T5_0.r.l suffix219 = some suffix220 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.l T3_1.l.l T4_9.r.r T5_0.r.l ([548234148486051746] ++ tail) = some tail from by
      intro tail
      rfl) suffix220
  | decide +kernel

theorem ok_root_1_9_0_b3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.l T3_1.l.l T4_9.r.r T5_0.r.r suffix220 = some suffix221 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.l T3_1.l.l T4_9.r.r T5_0.r.r ([530576412281665082] ++ tail) = some tail from by
      intro tail
      rfl) suffix221
  | decide +kernel

theorem ok_root_1_9_0_b3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.l T3_1.l.r T4_9.r.l T5_0.r.l suffix221 = some suffix254 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.l T3_1.l.r T4_9.r.l T5_0.r.l ([0, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 399, 579, 579, 579, 579, 579, 579, 579, 399, 579, 579, 579, 579, 579, 399, 399, 399, 399, 399, 399, 399, 399] ++ tail) = some tail from by
      intro tail
      rfl) suffix254
  | decide +kernel

theorem ok_root_1_9_0_b3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.l T3_1.l.r T4_9.r.l T5_0.r.r suffix254 = some suffix281 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.l T3_1.l.r T4_9.r.l T5_0.r.r ([0, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 647978303432422666, 399, 579, 579, 1107882486299177446, 399, 579] ++ tail) = some tail from by
      intro tail
      rfl) suffix281
  | decide +kernel

theorem ok_root_1_9_0_b3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.l T3_1.l.r T4_9.r.r T5_0.r.l suffix281 = some suffix314 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.l T3_1.l.r T4_9.r.r T5_0.r.l ([0, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 399, 399, 399, 399, 399, 399, 399, 399] ++ tail) = some tail from by
      intro tail
      rfl) suffix314
  | decide +kernel

theorem ok_root_1_9_0_b3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.l T3_1.l.r T4_9.r.r T5_0.r.r suffix314 = some suffix347 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.l T3_1.l.r T4_9.r.r T5_0.r.r ([0, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 399, 579, 579, 579, 399, 579, 399, 579] ++ tail) = some tail from by
      intro tail
      rfl) suffix347
  | decide +kernel

theorem ok_root_1_9_0_b3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.r T3_1.l.l T4_9.r.l T5_0.r.l suffix347 = some suffix348 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.r T3_1.l.l T4_9.r.l T5_0.r.l ([7327453726808306] ++ tail) = some tail from by
      intro tail
      rfl) suffix348
  | decide +kernel

theorem ok_root_1_9_0_b3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.r T3_1.l.l T4_9.r.l T5_0.r.r suffix348 = some suffix349 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.r T3_1.l.l T4_9.r.l T5_0.r.r ([7706097703843722] ++ tail) = some tail from by
      intro tail
      rfl) suffix349
  | decide +kernel

theorem ok_root_1_9_0_b3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.r T3_1.l.l T4_9.r.r T5_0.r.l suffix349 = some suffix350 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.r T3_1.l.l T4_9.r.r T5_0.r.l ([133340067597908306] ++ tail) = some tail from by
      intro tail
      rfl) suffix350
  | decide +kernel

theorem ok_root_1_9_0_b3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.r T3_1.l.l T4_9.r.r T5_0.r.r suffix350 = some suffix351 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.r T3_1.l.l T4_9.r.r T5_0.r.r ([88770676172781522] ++ tail) = some tail from by
      intro tail
      rfl) suffix351
  | decide +kernel

theorem ok_root_1_9_0_b3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.r T3_1.l.r T4_9.r.l T5_0.r.l suffix351 = some suffix378 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.r T3_1.l.r T4_9.r.l T5_0.r.l ([0, 399, 151425263991781578, 399, 399, 579, 399, 399, 6791106750462554, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399] ++ tail) = some tail from by
      intro tail
      rfl) suffix378
  | decide +kernel

theorem ok_root_1_9_0_b3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.r T3_1.l.r T4_9.r.l T5_0.r.r suffix378 = some suffix408 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.r T3_1.l.r T4_9.r.l T5_0.r.r ([0, 250891706923218794, 359334562775430666, 579, 651, 809713446824600222, 579, 579, 651, 651, 651, 651, 651, 651, 399, 395442395732244058, 399, 440451943572174474, 399, 594225623812010790, 399, 399, 399, 124834897788401610, 399, 399, 399, 346300275315712886, 399, 399] ++ tail) = some tail from by
      intro tail
      rfl) suffix408
  | decide +kernel

theorem ok_root_1_9_0_b3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.r T3_1.l.r T4_9.r.r T5_0.r.l suffix408 = some suffix441 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.r T3_1.l.r T4_9.r.r T5_0.r.l ([0, 399, 399, 579, 579, 399, 399, 579, 579, 399, 399, 6245328453852190, 579, 399, 399, 579, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399] ++ tail) = some tail from by
      intro tail
      rfl) suffix441
  | decide +kernel

theorem ok_root_1_9_0_b3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.r T3_1.l.r T4_9.r.r T5_0.r.r suffix441 = some suffix474 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.r T3_1.l.r T4_9.r.r T5_0.r.r ([0, 579, 579, 579, 579, 579, 579, 579, 579, 651, 651, 651, 651, 399, 651, 579, 547, 399, 399, 399, 579, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399] ++ tail) = some tail from by
      intro tail
      rfl) suffix474
  | decide +kernel

theorem ok_root_1_9_0_b3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_7.l.r T2_8.l.l T3_1.l.l T4_9.r.l T5_0.r.l suffix474 = some suffix475 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_7.l.r T2_8.l.l T3_1.l.l T4_9.r.l T5_0.r.l ([683487221209839690] ++ tail) = some tail from by
      intro tail
      rfl) suffix475
  | decide +kernel

theorem ok_root_1_9_0_b3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_7.l.r T2_8.l.l T3_1.l.l T4_9.r.l T5_0.r.r suffix475 = some suffix476 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_7.l.r T2_8.l.l T3_1.l.l T4_9.r.l T5_0.r.r ([359755907866818290] ++ tail) = some tail from by
      intro tail
      rfl) suffix476
  | decide +kernel

theorem ok_root_1_9_0_b3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_7.l.r T2_8.l.l T3_1.l.l T4_9.r.r T5_0.r.l suffix476 = some suffix477 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_7.l.r T2_8.l.l T3_1.l.l T4_9.r.r T5_0.r.l ([935596441223182482] ++ tail) = some tail from by
      intro tail
      rfl) suffix477
  | decide +kernel

theorem ok_root_1_9_0_b3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_7.l.r T2_8.l.l T3_1.l.l T4_9.r.r T5_0.r.r suffix477 = some suffix478 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_7.l.r T2_8.l.l T3_1.l.l T4_9.r.r T5_0.r.r ([602915008690517842] ++ tail) = some tail from by
      intro tail
      rfl) suffix478
  | decide +kernel

theorem ok_root_1_9_0_b3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_7.l.r T2_8.l.l T3_1.l.r T4_9.r.l T5_0.r.l suffix478 = some suffix507 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_7.l.r T2_8.l.l T3_1.l.r T4_9.r.l T5_0.r.l ([0, 399, 579, 399, 399, 579, 579, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 17, 399, 399, 579, 399, 399, 399, 399, 399, 399, 399, 399] ++ tail) = some tail from by
      intro tail
      rfl) suffix507
  | decide +kernel

theorem ok_root_1_9_0_b3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_7.l.r T2_8.l.l T3_1.l.r T4_9.r.l T5_0.r.r suffix507 = some suffix530 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_7.l.r T2_8.l.l T3_1.l.r T4_9.r.l T5_0.r.r ([0, 579, 579, 579, 579, 579, 399, 17, 399, 579, 399, 17, 399, 399, 579, 579, 399, 399, 399, 399, 17, 399, 399] ++ tail) = some tail from by
      intro tail
      rfl) suffix530
  | decide +kernel

theorem ok_root_1_9_0_b3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_7.l.r T2_8.l.l T3_1.l.r T4_9.r.r T5_0.r.l suffix530 = some suffix563 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_7.l.r T2_8.l.l T3_1.l.r T4_9.r.r T5_0.r.l ([0, 399, 399, 579, 579, 399, 399, 579, 579, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 579, 579, 399, 399, 579, 399, 399, 399, 399, 399, 399, 399, 399, 399] ++ tail) = some tail from by
      intro tail
      rfl) suffix563
  | decide +kernel

theorem ok_root_1_9_0_b3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_7.l.r T2_8.l.l T3_1.l.r T4_9.r.r T5_0.r.r suffix563 = some suffix595 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_7.l.r T2_8.l.l T3_1.l.r T4_9.r.r T5_0.r.r ([0, 579, 579, 579, 579, 579, 579, 579, 579, 399, 399, 399, 579, 399, 399, 399, 399, 579, 579, 579, 399, 579, 579, 579, 399, 399, 399, 399, 399, 399, 399, 399] ++ tail) = some tail from by
      intro tail
      rfl) suffix595
  | decide +kernel

theorem ok_root_1_9_0_b3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_7.l.r T2_8.l.r T3_1.l.l T4_9.r.l T5_0.r.l suffix595 = some suffix596 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_7.l.r T2_8.l.r T3_1.l.l T4_9.r.l T5_0.r.l ([277736644620802506] ++ tail) = some tail from by
      intro tail
      rfl) suffix596
  | decide +kernel

theorem ok_root_1_9_0_b3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_7.l.r T2_8.l.r T3_1.l.l T4_9.r.l T5_0.r.r suffix596 = some suffix597 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_7.l.r T2_8.l.r T3_1.l.l T4_9.r.l T5_0.r.r ([8000285699881090] ++ tail) = some tail from by
      intro tail
      rfl) suffix597
  | decide +kernel

theorem ok_root_1_9_0_b3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_7.l.r T2_8.l.r T3_1.l.l T4_9.r.r T5_0.r.l suffix597 = some suffix598 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_7.l.r T2_8.l.r T3_1.l.l T4_9.r.r T5_0.r.l ([565852671420545530] ++ tail) = some tail from by
      intro tail
      rfl) suffix598
  | decide +kernel

theorem ok_root_1_9_0_b3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_7.l.r T2_8.l.r T3_1.l.l T4_9.r.r T5_0.r.r suffix598 = some suffix599 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_7.l.r T2_8.l.r T3_1.l.l T4_9.r.r T5_0.r.r ([134092055709219042] ++ tail) = some tail from by
      intro tail
      rfl) suffix599
  | decide +kernel

theorem ok_root_1_9_0_b3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_7.l.r T2_8.l.r T3_1.l.r T4_9.r.l T5_0.r.l suffix599 = some suffix621 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_7.l.r T2_8.l.r T3_1.l.r T4_9.r.l T5_0.r.l ([0, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399] ++ tail) = some tail from by
      intro tail
      rfl) suffix621
  | decide +kernel

theorem ok_root_1_9_0_b3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_7.l.r T2_8.l.r T3_1.l.r T4_9.r.l T5_0.r.r suffix621 = some suffix654 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_7.l.r T2_8.l.r T3_1.l.r T4_9.r.l T5_0.r.r ([0, 399, 422551816937404066, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399] ++ tail) = some tail from by
      intro tail
      rfl) suffix654
  | decide +kernel

theorem ok_root_1_9_0_b3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_7.l.r T2_8.l.r T3_1.l.r T4_9.r.r T5_0.r.l suffix654 = some suffix687 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_7.l.r T2_8.l.r T3_1.l.r T4_9.r.r T5_0.r.l ([0, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399] ++ tail) = some tail from by
      intro tail
      rfl) suffix687
  | decide +kernel

theorem ok_root_1_9_0_b3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_7.l.r T2_8.l.r T3_1.l.r T4_9.r.r T5_0.r.r suffix687 = some suffix720 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_7.l.r T2_8.l.r T3_1.l.r T4_9.r.r T5_0.r.r ([0, 399, 399, 399, 315, 399, 399, 399, 399, 399, 399, 399, 315, 399, 399, 399, 399, 399, 399, 399, 315, 399, 399, 399, 399, 399, 399, 399, 315, 399, 399, 399, 399] ++ tail) = some tail from by
      intro tail
      rfl) suffix720
  | decide +kernel

theorem ok_root_1_9_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.l.v).add T3_1.l.v).add T4_9.r.v).add T5_0.r.v) T1_7.l T2_8.l T3_1.l T4_9.r T5_0.r suffix216 = some suffix720 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_8.l T3_1.l T4_9.r T5_0.r suffix217 = some suffix720
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix474)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix347)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix221)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix219)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix218)
            · exact ok_root_1_9_0_b3_b0
            · exact ok_root_1_9_0_b3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix220)
            · exact ok_root_1_9_0_b3_b2
            · exact ok_root_1_9_0_b3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix281)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix254)
            · exact ok_root_1_9_0_b3_b4
            · exact ok_root_1_9_0_b3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix314)
            · exact ok_root_1_9_0_b3_b6
            · exact ok_root_1_9_0_b3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix351)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix349)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix348)
            · exact ok_root_1_9_0_b3_b8
            · exact ok_root_1_9_0_b3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix350)
            · exact ok_root_1_9_0_b3_b10
            · exact ok_root_1_9_0_b3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix408)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix378)
            · exact ok_root_1_9_0_b3_b12
            · exact ok_root_1_9_0_b3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix441)
            · exact ok_root_1_9_0_b3_b14
            · exact ok_root_1_9_0_b3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix595)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix478)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix476)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix475)
            · exact ok_root_1_9_0_b3_b16
            · exact ok_root_1_9_0_b3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix477)
            · exact ok_root_1_9_0_b3_b18
            · exact ok_root_1_9_0_b3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix530)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix507)
            · exact ok_root_1_9_0_b3_b20
            · exact ok_root_1_9_0_b3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix563)
            · exact ok_root_1_9_0_b3_b22
            · exact ok_root_1_9_0_b3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix599)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix597)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix596)
            · exact ok_root_1_9_0_b3_b24
            · exact ok_root_1_9_0_b3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix598)
            · exact ok_root_1_9_0_b3_b26
            · exact ok_root_1_9_0_b3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix654)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix621)
            · exact ok_root_1_9_0_b3_b28
            · exact ok_root_1_9_0_b3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix687)
            · exact ok_root_1_9_0_b3_b30
            · exact ok_root_1_9_0_b3_b31

theorem ok_root_1_9_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.l.v).add T3_1.r.v).add T4_9.l.v).add T5_0.l.v) T1_7.l T2_8.l T3_1.r T4_9.l T5_0.l suffix720 = some suffix722 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.l.v).add T3_1.r.v).add T4_9.l.v).add T5_0.l.v) T1_7.l T2_8.l T3_1.r T4_9.l T5_0.l ([0, 2272867732075979558] ++ tail) = some tail from by
      intro tail
      rfl) suffix722
  | decide +kernel

theorem ok_root_1_9_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.l.v).add T3_1.r.v).add T4_9.l.v).add T5_0.r.v) T1_7.l T2_8.l T3_1.r T4_9.l T5_0.r suffix722 = some suffix727 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.l.v).add T3_1.r.v).add T4_9.l.v).add T5_0.r.v) T1_7.l T2_8.l T3_1.r T4_9.l T5_0.r ([0, 2264490268447064070, 3485783623548842366, 3012765585757061126, 2994030389359547094] ++ tail) = some tail from by
      intro tail
      rfl) suffix727
  | decide +kernel

theorem ok_root_1_9_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.l.v).add T3_1.r.v).add T4_9.r.v).add T5_0.l.v) T1_7.l T2_8.l T3_1.r T4_9.r T5_0.l suffix727 = some suffix846 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.l.v).add T3_1.r.v).add T4_9.r.v).add T5_0.l.v) T1_7.l T2_8.l T3_1.r T4_9.r T5_0.l ([0, 2190526727906412874, 0, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 2262205686217869890, 0, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 3798613596426999122, 3631626416221623614, 3852571357972763330, 0, 2350884996838059406, 0, 579, 579, 579, 579, 9, 579, 579, 9, 579, 399, 579, 579, 579, 579, 579, 399, 399, 579, 0, 579, 579, 579, 9, 3493724954405378106, 3082643584031079558, 0, 579, 579, 579, 579, 579, 579, 579, 579, 399, 579, 579, 579, 579, 579, 579, 579, 579, 399, 399, 579, 579, 3672706045609777058, 4416114283168113782, 2159626830507399274, 0, 399, 579, 399, 399, 579, 399, 399, 399, 399, 399, 399, 399, 399, 399, 3199470191331772258] ++ tail) = some tail from by
      intro tail
      rfl) suffix846
  | decide +kernel

theorem ok_root_1_9_0_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.l T3_1.r.l T4_9.r.l T5_0.r.l suffix847 = some suffix872 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.l T3_1.r.l T4_9.r.l T5_0.r.l ([0, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 399, 399, 579, 579] ++ tail) = some tail from by
      intro tail
      rfl) suffix872
  | decide +kernel

theorem ok_root_1_9_0_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.l T3_1.r.l T4_9.r.l T5_0.r.r suffix872 = some suffix886 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.l T3_1.r.l T4_9.r.l T5_0.r.r ([0, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579] ++ tail) = some tail from by
      intro tail
      rfl) suffix886
  | decide +kernel

theorem ok_root_1_9_0_b7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.l T3_1.r.l T4_9.r.r T5_0.r.l suffix886 = some suffix919 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.l T3_1.r.l T4_9.r.r T5_0.r.l ([0, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 399, 399, 579, 399, 579, 579, 579, 579] ++ tail) = some tail from by
      intro tail
      rfl) suffix919
  | decide +kernel

theorem ok_root_1_9_0_b7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.l T3_1.r.l T4_9.r.r T5_0.r.r suffix919 = some suffix950 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.l T3_1.r.l T4_9.r.r T5_0.r.r ([0, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 399, 579, 579, 579, 579, 579, 579, 579] ++ tail) = some tail from by
      intro tail
      rfl) suffix950
  | decide +kernel

theorem ok_root_1_9_0_b7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.l T3_1.r.r T4_9.r.l T5_0.r.l suffix950 = some suffix951 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.l T3_1.r.r T4_9.r.l T5_0.r.l ([4114516957691121966] ++ tail) = some tail from by
      intro tail
      rfl) suffix951
  | decide +kernel

theorem ok_root_1_9_0_b7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.l T3_1.r.r T4_9.r.l T5_0.r.r suffix951 = some suffix952 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.l T3_1.r.r T4_9.r.l T5_0.r.r ([3691583075131412486] ++ tail) = some tail from by
      intro tail
      rfl) suffix952
  | decide +kernel

theorem ok_root_1_9_0_b7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.l T3_1.r.r T4_9.r.r T5_0.r.l suffix952 = some suffix973 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.l T3_1.r.r T4_9.r.r T5_0.r.l ([0, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579] ++ tail) = some tail from by
      intro tail
      rfl) suffix973
  | decide +kernel

theorem ok_root_1_9_0_b7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.l T3_1.r.r T4_9.r.r T5_0.r.r suffix973 = some suffix974 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.l T3_1.r.r T4_9.r.r T5_0.r.r ([3934733603124850694] ++ tail) = some tail from by
      intro tail
      rfl) suffix974
  | decide +kernel

theorem ok_root_1_9_0_b7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.r.l.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.r T3_1.r.l T4_9.r.l T5_0.r.l suffix974 = some suffix989 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.r.l.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.r T3_1.r.l T4_9.r.l T5_0.r.l ([0, 579, 579, 579, 579, 579, 579, 9, 399, 399, 399, 579, 399, 399, 399] ++ tail) = some tail from by
      intro tail
      rfl) suffix989
  | decide +kernel

theorem ok_root_1_9_0_b7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.r.l.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.r T3_1.r.l T4_9.r.l T5_0.r.r suffix989 = some suffix1010 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.r.l.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.r T3_1.r.l T4_9.r.l T5_0.r.r ([0, 1543984945208090630, 579, 579, 579, 579, 651, 651, 1551774407051031254, 3979392046204227590, 579, 2282980221305389062, 399, 579, 579, 579, 399, 399, 399, 399, 1376947862051164538] ++ tail) = some tail from by
      intro tail
      rfl) suffix1010
  | decide +kernel

theorem ok_root_1_9_0_b7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.r.l.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.r T3_1.r.l T4_9.r.r T5_0.r.l suffix1010 = some suffix1043 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.r.l.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.r T3_1.r.l T4_9.r.r T5_0.r.l ([0, 579, 579, 579, 579, 579, 579, 579, 579, 579, 399, 579, 579, 579, 579, 579, 579, 399, 399, 399, 399, 399, 399, 579, 399, 399, 399, 399, 399, 399, 399, 399, 399] ++ tail) = some tail from by
      intro tail
      rfl) suffix1043
  | decide +kernel

theorem ok_root_1_9_0_b7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.r.l.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.r T3_1.r.l T4_9.r.r T5_0.r.r suffix1043 = some suffix1076 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.r.l.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.r T3_1.r.l T4_9.r.r T5_0.r.r ([0, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 399, 399, 399, 399, 399, 579, 399, 579, 399, 399, 399, 399, 399, 399, 399, 399] ++ tail) = some tail from by
      intro tail
      rfl) suffix1076
  | decide +kernel

theorem ok_root_1_9_0_b7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.r.r.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.r T3_1.r.r T4_9.r.l T5_0.r.l suffix1076 = some suffix1077 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.r.r.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.r T3_1.r.r T4_9.r.l T5_0.r.l ([3627151634301195810] ++ tail) = some tail from by
      intro tail
      rfl) suffix1077
  | decide +kernel

theorem ok_root_1_9_0_b7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.r.r.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.r T3_1.r.r T4_9.r.l T5_0.r.r suffix1077 = some suffix1078 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.r.r.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.r T3_1.r.r T4_9.r.l T5_0.r.r ([3870997380060942926] ++ tail) = some tail from by
      intro tail
      rfl) suffix1078
  | decide +kernel

theorem ok_root_1_9_0_b7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.r.r.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.r T3_1.r.r T4_9.r.r T5_0.r.l suffix1078 = some suffix1102 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.r.r.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.r T3_1.r.r T4_9.r.r T5_0.r.l ([0, 579, 579, 579, 579, 579, 579, 579, 579, 579, 3779790399296510026, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 3617515557001107842, 579] ++ tail) = some tail from by
      intro tail
      rfl) suffix1102
  | decide +kernel

theorem ok_root_1_9_0_b7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.r.r.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.r T3_1.r.r T4_9.r.r T5_0.r.r suffix1102 = some suffix1128 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.r.r.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.r T3_1.r.r T4_9.r.r T5_0.r.r ([0, 579, 579, 579, 579, 579, 579, 4240046438660182934, 579, 579, 579, 4185835954130392330, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579] ++ tail) = some tail from by
      intro tail
      rfl) suffix1128
  | decide +kernel

theorem ok_root_1_9_0_b7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_7.l.r T2_8.l.l T3_1.r.l T4_9.r.l T5_0.r.l suffix1128 = some suffix1149 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_7.l.r T2_8.l.l T3_1.r.l T4_9.r.l T5_0.r.l ([0, 579, 579, 579, 579, 579, 579, 399, 399, 399, 399, 579, 399, 579, 579, 579, 399, 399, 399, 399, 399] ++ tail) = some tail from by
      intro tail
      rfl) suffix1149
  | decide +kernel

theorem ok_root_1_9_0_b7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_7.l.r T2_8.l.l T3_1.r.l T4_9.r.l T5_0.r.r suffix1149 = some suffix1166 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_7.l.r T2_8.l.l T3_1.r.l T4_9.r.l T5_0.r.r ([0, 579, 579, 579, 579, 399, 579, 579, 579, 579, 579, 579, 399, 399, 399, 399, 579] ++ tail) = some tail from by
      intro tail
      rfl) suffix1166
  | decide +kernel

theorem ok_root_1_9_0_b7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_7.l.r T2_8.l.l T3_1.r.l T4_9.r.r T5_0.r.l suffix1166 = some suffix1199 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_7.l.r T2_8.l.l T3_1.r.l T4_9.r.r T5_0.r.l ([0, 579, 579, 579, 579, 579, 579, 579, 579, 399, 399, 399, 399, 399, 399, 579, 399, 579, 399, 579, 579, 579, 579, 579, 579, 399, 399, 399, 399, 399, 399, 399, 399] ++ tail) = some tail from by
      intro tail
      rfl) suffix1199
  | decide +kernel

theorem ok_root_1_9_0_b7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_7.l.r T2_8.l.l T3_1.r.l T4_9.r.r T5_0.r.r suffix1199 = some suffix1232 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_7.l.r T2_8.l.l T3_1.r.l T4_9.r.r T5_0.r.r ([0, 579, 579, 579, 579, 579, 579, 579, 579, 399, 399, 399, 399, 399, 579, 399, 579, 579, 579, 579, 579, 579, 579, 579, 579, 399, 399, 399, 399, 399, 399, 399, 399] ++ tail) = some tail from by
      intro tail
      rfl) suffix1232
  | decide +kernel

theorem ok_root_1_9_0_b7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_7.l.r T2_8.l.l T3_1.r.r T4_9.r.l T5_0.r.l suffix1232 = some suffix1233 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_7.l.r T2_8.l.l T3_1.r.r T4_9.r.l T5_0.r.l ([3390235742218359158] ++ tail) = some tail from by
      intro tail
      rfl) suffix1233
  | decide +kernel

theorem ok_root_1_9_0_b7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_7.l.r T2_8.l.l T3_1.r.r T4_9.r.l T5_0.r.r suffix1233 = some suffix1234 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_7.l.r T2_8.l.l T3_1.r.r T4_9.r.l T5_0.r.r ([4169008710292607550] ++ tail) = some tail from by
      intro tail
      rfl) suffix1234
  | decide +kernel

theorem ok_root_1_9_0_b7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_7.l.r T2_8.l.l T3_1.r.r T4_9.r.r T5_0.r.l suffix1234 = some suffix1255 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_7.l.r T2_8.l.l T3_1.r.r T4_9.r.r T5_0.r.l ([0, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579] ++ tail) = some tail from by
      intro tail
      rfl) suffix1255
  | decide +kernel

theorem ok_root_1_9_0_b7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_7.l.r T2_8.l.l T3_1.r.r T4_9.r.r T5_0.r.r suffix1255 = some suffix1256 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_7.l.r T2_8.l.l T3_1.r.r T4_9.r.r T5_0.r.r ([4376147999034708606] ++ tail) = some tail from by
      intro tail
      rfl) suffix1256
  | decide +kernel

theorem ok_root_1_9_0_b7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.r.l.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_7.l.r T2_8.l.r T3_1.r.l T4_9.r.l T5_0.r.l suffix1256 = some suffix1272 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.r.l.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_7.l.r T2_8.l.r T3_1.r.l T4_9.r.l T5_0.r.l ([0, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399] ++ tail) = some tail from by
      intro tail
      rfl) suffix1272
  | decide +kernel

theorem ok_root_1_9_0_b7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.r.l.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_7.l.r T2_8.l.r T3_1.r.l T4_9.r.l T5_0.r.r suffix1272 = some suffix1296 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.r.l.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_7.l.r T2_8.l.r T3_1.r.l T4_9.r.l T5_0.r.r ([0, 399, 1292530988127736382, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399] ++ tail) = some tail from by
      intro tail
      rfl) suffix1296
  | decide +kernel

theorem ok_root_1_9_0_b7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.r.l.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_7.l.r T2_8.l.r T3_1.r.l T4_9.r.r T5_0.r.l suffix1296 = some suffix1329 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.r.l.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_7.l.r T2_8.l.r T3_1.r.l T4_9.r.r T5_0.r.l ([0, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399] ++ tail) = some tail from by
      intro tail
      rfl) suffix1329
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay07_08
