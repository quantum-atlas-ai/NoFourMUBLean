import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell03_10.Part003

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay03_10
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_8_1_4 : run_root_8_1 T5_4 suffix5007 = some suffix5007 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_1 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5007
  | decide +kernel

theorem ok_root_8_1_5 : run_root_8_1 T5_5 suffix5007 = some suffix5007 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_1 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5007
  | decide +kernel

theorem ok_root_8_1_6 : run_root_8_1 T5_6 suffix5007 = some suffix5007 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_1 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5007
  | decide +kernel

theorem ok_root_8_1_7 : run_root_8_1 T5_7 suffix5007 = some suffix5007 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_1 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5007
  | decide +kernel

theorem ok_root_8_1_8 : run_root_8_1 T5_8 suffix5007 = some suffix5007 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_1 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5007
  | decide +kernel

theorem ok_root_8_1_9 : run_root_8_1 T5_9 suffix5007 = some suffix5007 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_1 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5007
  | decide +kernel

theorem ok_root_8_1_10 : run_root_8_1 T5_10 suffix5007 = some suffix5007 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_1 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5007
  | decide +kernel

theorem ok_root_8_1_11 : run_root_8_1 T5_11 suffix5007 = some suffix5007 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_1 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5007
  | decide +kernel

theorem ok_root_8_1 : run_root_8 T4_1 suffix181 = some suffix5007 := by
  have h12 : allH [] run_root_8_1 suffix5007 = some suffix5007 := rfl
  have h11 := prepend (f := run_root_8_1) ok_root_8_1_11 h12
  have h10 := prepend (f := run_root_8_1) ok_root_8_1_10 h11
  have h9 := prepend (f := run_root_8_1) ok_root_8_1_9 h10
  have h8 := prepend (f := run_root_8_1) ok_root_8_1_8 h9
  have h7 := prepend (f := run_root_8_1) ok_root_8_1_7 h8
  have h6 := prepend (f := run_root_8_1) ok_root_8_1_6 h7
  have h5 := prepend (f := run_root_8_1) ok_root_8_1_5 h6
  have h4 := prepend (f := run_root_8_1) ok_root_8_1_4 h5
  have h3 := prepend (f := run_root_8_1) ok_root_8_1_3 h4
  have h2 := prepend (f := run_root_8_1) ok_root_8_1_2 h3
  have h1 := prepend (f := run_root_8_1) ok_root_8_1_1 h2
  have h0 := prepend (f := run_root_8_1) ok_root_8_1_0 h1
  exact h0

noncomputable def run_root_8_2 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_10.v).add T3_8.v).add T4_2.v).add v.v) T1_3 T2_10 T3_8 T4_2 v

theorem ok_root_8_2_0 : run_root_8_2 T5_0 suffix5007 = some suffix5008 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_2 T5_0 ([2102525722361518218] ++ tail) = some tail from by
      intro tail
      rfl) suffix5008
  | decide +kernel

theorem ok_root_8_2_1 : run_root_8_2 T5_1 suffix5008 = some suffix5011 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_2 T5_1 ([0, 3093546338708171034, 2625594747719448258] ++ tail) = some tail from by
      intro tail
      rfl) suffix5011
  | decide +kernel

theorem ok_root_8_2_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_8.l.v).add T4_2.l.v).add T5_2.l.v) T1_3.l T2_10.l T3_8.l T4_2.l T5_2.l suffix5012 = some suffix5013 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_8.l.v).add T4_2.l.v).add T5_2.l.v) T1_3.l T2_10.l T3_8.l T4_2.l T5_2.l ([4287423993664251010] ++ tail) = some tail from by
      intro tail
      rfl) suffix5013
  | decide +kernel

theorem ok_root_8_2_2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_8.l.v).add T4_2.l.v).add T5_2.r.v) T1_3.l T2_10.l T3_8.l T4_2.l T5_2.r suffix5013 = some suffix5014 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_8.l.v).add T4_2.l.v).add T5_2.r.v) T1_3.l T2_10.l T3_8.l T4_2.l T5_2.r ([4565918075656540166] ++ tail) = some tail from by
      intro tail
      rfl) suffix5014
  | decide +kernel

theorem ok_root_8_2_2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_8.l.v).add T4_2.r.v).add T5_2.l.v) T1_3.l T2_10.l T3_8.l T4_2.r T5_2.l suffix5014 = some suffix5014 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_8.l.v).add T4_2.r.v).add T5_2.l.v) T1_3.l T2_10.l T3_8.l T4_2.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5014
  | decide +kernel

theorem ok_root_8_2_2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_8.l.v).add T4_2.r.v).add T5_2.r.v) T1_3.l T2_10.l T3_8.l T4_2.r T5_2.r suffix5014 = some suffix5014 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_8.l.v).add T4_2.r.v).add T5_2.r.v) T1_3.l T2_10.l T3_8.l T4_2.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5014
  | decide +kernel

theorem ok_root_8_2_2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_8.r.v).add T4_2.l.v).add T5_2.l.v) T1_3.l T2_10.l T3_8.r T4_2.l T5_2.l suffix5014 = some suffix5029 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_8.r.v).add T4_2.l.v).add T5_2.l.v) T1_3.l T2_10.l T3_8.r T4_2.l T5_2.l ([0, 3971871411686066602, 4566100272514660314, 3557038869177731522, 3944119739182475434, 4332458826503805906, 3998893009458043898, 3674933298122688506, 4413523525941765322, 3381891064492107954, 3818529122701502090, 3998365244959680154, 3647912361371699658, 3057940311987301242, 3445249811548474002] ++ tail) = some tail from by
      intro tail
      rfl) suffix5029
  | decide +kernel

theorem ok_root_8_2_2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_8.r.v).add T4_2.l.v).add T5_2.r.v) T1_3.l T2_10.l T3_8.r T4_2.l T5_2.r suffix5029 = some suffix5173 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_8.r.v).add T4_2.l.v).add T5_2.r.v) T1_3.l T2_10.l T3_8.r T4_2.l T5_2.r ([0, 4610270584617268578, 4609488424478135094, 4610208325081831050, 4609373555837924434, 4529773327354435922, 4546904342174635730, 4610907733770656354, 4600903020643882938, 4610653497997951286, 4249332825097396230, 0, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 1039, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 0, 635, 1039, 1039, 635, 1039, 635, 635, 1039, 635, 635, 635, 635, 635, 1039, 1039, 1039, 635, 1039, 635, 1039, 635, 1039, 635, 1039, 635, 635, 635, 635, 4610626113764459462, 4609945190190383486, 3882100650859541370, 4611222898068217878, 0, 635, 635, 635, 635, 635, 635, 635, 635, 635, 91, 635, 635, 91, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 0, 635, 635, 635, 1039, 635, 635, 635, 635, 91, 91, 635, 1039, 91, 91, 635, 635, 635, 635, 635, 1039, 635, 635, 635, 635, 635, 635, 635, 635, 91, 91, 635, 635, 4611285897127032698, 4610437839443064042] ++ tail) = some tail from by
      intro tail
      rfl) suffix5173
  | decide +kernel

theorem ok_root_8_2_2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_8.r.v).add T4_2.r.v).add T5_2.l.v) T1_3.l T2_10.l T3_8.r T4_2.r T5_2.l suffix5173 = some suffix5173 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_8.r.v).add T4_2.r.v).add T5_2.l.v) T1_3.l T2_10.l T3_8.r T4_2.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5173
  | decide +kernel

theorem ok_root_8_2_2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_8.r.v).add T4_2.r.v).add T5_2.r.v) T1_3.l T2_10.l T3_8.r T4_2.r T5_2.r suffix5173 = some suffix5173 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_8.r.v).add T4_2.r.v).add T5_2.r.v) T1_3.l T2_10.l T3_8.r T4_2.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5173
  | decide +kernel

theorem ok_root_8_2_2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_8.l.v).add T4_2.l.v).add T5_2.l.v) T1_3.l T2_10.r T3_8.l T4_2.l T5_2.l suffix5173 = some suffix5173 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_8.l.v).add T4_2.l.v).add T5_2.l.v) T1_3.l T2_10.r T3_8.l T4_2.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5173
  | decide +kernel

theorem ok_root_8_2_2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_8.l.v).add T4_2.l.v).add T5_2.r.v) T1_3.l T2_10.r T3_8.l T4_2.l T5_2.r suffix5173 = some suffix5174 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_8.l.v).add T4_2.l.v).add T5_2.r.v) T1_3.l T2_10.r T3_8.l T4_2.l T5_2.r ([3727932219864389730] ++ tail) = some tail from by
      intro tail
      rfl) suffix5174
  | decide +kernel

theorem ok_root_8_2_2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_8.l.v).add T4_2.r.v).add T5_2.l.v) T1_3.l T2_10.r T3_8.l T4_2.r T5_2.l suffix5174 = some suffix5174 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_8.l.v).add T4_2.r.v).add T5_2.l.v) T1_3.l T2_10.r T3_8.l T4_2.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5174
  | decide +kernel

theorem ok_root_8_2_2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_8.l.v).add T4_2.r.v).add T5_2.r.v) T1_3.l T2_10.r T3_8.l T4_2.r T5_2.r suffix5174 = some suffix5174 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_8.l.v).add T4_2.r.v).add T5_2.r.v) T1_3.l T2_10.r T3_8.l T4_2.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5174
  | decide +kernel

theorem ok_root_8_2_2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_8.r.v).add T4_2.l.v).add T5_2.l.v) T1_3.l T2_10.r T3_8.r T4_2.l T5_2.l suffix5174 = some suffix5175 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_8.r.v).add T4_2.l.v).add T5_2.l.v) T1_3.l T2_10.r T3_8.r T4_2.l T5_2.l ([3400126742672587770] ++ tail) = some tail from by
      intro tail
      rfl) suffix5175
  | decide +kernel

theorem ok_root_8_2_2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_8.r.v).add T4_2.l.v).add T5_2.r.v) T1_3.l T2_10.r T3_8.r T4_2.l T5_2.r suffix5175 = some suffix5211 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_8.r.v).add T4_2.l.v).add T5_2.r.v) T1_3.l T2_10.r T3_8.r T4_2.l T5_2.r ([0, 3872265910186154994, 5, 3890402960210926782, 3916629040676477554, 3882100147290700770, 4034167468694968458, 3575854891887025310, 0, 91, 91, 91, 91, 635, 635, 91, 91, 91, 91, 91, 91, 635, 1039, 91, 91, 635, 635, 91, 91, 91, 91, 635, 635, 4160328955351537858, 3102748781964500606, 3381294969925934166] ++ tail) = some tail from by
      intro tail
      rfl) suffix5211
  | decide +kernel

theorem ok_root_8_2_2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_8.r.v).add T4_2.r.v).add T5_2.l.v) T1_3.l T2_10.r T3_8.r T4_2.r T5_2.l suffix5211 = some suffix5211 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_8.r.v).add T4_2.r.v).add T5_2.l.v) T1_3.l T2_10.r T3_8.r T4_2.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5211
  | decide +kernel

theorem ok_root_8_2_2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_8.r.v).add T4_2.r.v).add T5_2.r.v) T1_3.l T2_10.r T3_8.r T4_2.r T5_2.r suffix5211 = some suffix5211 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_8.r.v).add T4_2.r.v).add T5_2.r.v) T1_3.l T2_10.r T3_8.r T4_2.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5211
  | decide +kernel

theorem ok_root_8_2_2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_8.l.v).add T4_2.l.v).add T5_2.l.v) T1_3.r T2_10.l T3_8.l T4_2.l T5_2.l suffix5211 = some suffix5212 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_8.l.v).add T4_2.l.v).add T5_2.l.v) T1_3.r T2_10.l T3_8.l T4_2.l T5_2.l ([3629899092154966238] ++ tail) = some tail from by
      intro tail
      rfl) suffix5212
  | decide +kernel

theorem ok_root_8_2_2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_8.l.v).add T4_2.l.v).add T5_2.r.v) T1_3.r T2_10.l T3_8.l T4_2.l T5_2.r suffix5212 = some suffix5213 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_8.l.v).add T4_2.l.v).add T5_2.r.v) T1_3.r T2_10.l T3_8.l T4_2.l T5_2.r ([3300046043598602246] ++ tail) = some tail from by
      intro tail
      rfl) suffix5213
  | decide +kernel

theorem ok_root_8_2_2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_8.l.v).add T4_2.r.v).add T5_2.l.v) T1_3.r T2_10.l T3_8.l T4_2.r T5_2.l suffix5213 = some suffix5213 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_8.l.v).add T4_2.r.v).add T5_2.l.v) T1_3.r T2_10.l T3_8.l T4_2.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5213
  | decide +kernel

theorem ok_root_8_2_2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_8.l.v).add T4_2.r.v).add T5_2.r.v) T1_3.r T2_10.l T3_8.l T4_2.r T5_2.r suffix5213 = some suffix5213 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_8.l.v).add T4_2.r.v).add T5_2.r.v) T1_3.r T2_10.l T3_8.l T4_2.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5213
  | decide +kernel

theorem ok_root_8_2_2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_8.r.v).add T4_2.l.v).add T5_2.l.v) T1_3.r T2_10.l T3_8.r T4_2.l T5_2.l suffix5213 = some suffix5227 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_8.r.v).add T4_2.l.v).add T5_2.l.v) T1_3.r T2_10.l T3_8.r T4_2.l T5_2.l ([0, 3157020010730522138, 3620890854520283670, 2841767435922065130, 3238084177943937846, 4007882617434030998, 3030919817727895522, 17, 2652617019851049130, 17, 2985787245693149190, 2211264187969107226, 2364386756254871710, 1950056104837474010] ++ tail) = some tail from by
      intro tail
      rfl) suffix5227
  | decide +kernel

theorem ok_root_8_2_2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_8.r.v).add T4_2.l.v).add T5_2.r.v) T1_3.r T2_10.l T3_8.r T4_2.l T5_2.r suffix5227 = some suffix5356 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_8.r.v).add T4_2.l.v).add T5_2.r.v) T1_3.r T2_10.l T3_8.r T4_2.l T5_2.r ([0, 3556675640027684870, 1, 0, 635, 1039, 1039, 1039, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 1039, 3271972120349458438, 1039, 1, 1, 1039, 1039, 1039, 1039, 635, 635, 635, 635, 0, 635, 1039, 635, 1039, 1039, 635, 635, 635, 635, 635, 635, 4322616077950164998, 3853323525999632390, 3629898826478306190, 3781803497596911622, 0, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 1039, 1039, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 0, 635, 1039, 635, 1039, 635, 635, 635, 635, 635, 635, 635, 1039, 635, 635, 635, 635, 1039, 1039, 1039, 635, 635, 635, 635, 635, 1039, 1039, 635, 635, 635, 635, 4251394163088671818, 4610873508032876590, 1, 2534217993360941062, 1, 1, 2823755102880817398, 2058142848702677502, 0, 1039, 1039, 1039, 635, 1039, 635, 1039, 3463264988265759086, 3363029764056014854] ++ tail) = some tail from by
      intro tail
      rfl) suffix5356
  | decide +kernel

theorem ok_root_8_2_2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_8.r.v).add T4_2.r.v).add T5_2.l.v) T1_3.r T2_10.l T3_8.r T4_2.r T5_2.l suffix5356 = some suffix5356 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_8.r.v).add T4_2.r.v).add T5_2.l.v) T1_3.r T2_10.l T3_8.r T4_2.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5356
  | decide +kernel

theorem ok_root_8_2_2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_8.r.v).add T4_2.r.v).add T5_2.r.v) T1_3.r T2_10.l T3_8.r T4_2.r T5_2.r suffix5356 = some suffix5357 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_8.r.v).add T4_2.r.v).add T5_2.r.v) T1_3.r T2_10.l T3_8.r T4_2.r T5_2.r ([3372401734916644870] ++ tail) = some tail from by
      intro tail
      rfl) suffix5357
  | decide +kernel

theorem ok_root_8_2_2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_8.l.v).add T4_2.l.v).add T5_2.l.v) T1_3.r T2_10.r T3_8.l T4_2.l T5_2.l suffix5357 = some suffix5357 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_8.l.v).add T4_2.l.v).add T5_2.l.v) T1_3.r T2_10.r T3_8.l T4_2.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5357
  | decide +kernel

theorem ok_root_8_2_2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_8.l.v).add T4_2.l.v).add T5_2.r.v) T1_3.r T2_10.r T3_8.l T4_2.l T5_2.r suffix5357 = some suffix5357 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_8.l.v).add T4_2.l.v).add T5_2.r.v) T1_3.r T2_10.r T3_8.l T4_2.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5357
  | decide +kernel

theorem ok_root_8_2_2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_8.l.v).add T4_2.r.v).add T5_2.l.v) T1_3.r T2_10.r T3_8.l T4_2.r T5_2.l suffix5357 = some suffix5357 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_8.l.v).add T4_2.r.v).add T5_2.l.v) T1_3.r T2_10.r T3_8.l T4_2.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5357
  | decide +kernel

theorem ok_root_8_2_2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_8.l.v).add T4_2.r.v).add T5_2.r.v) T1_3.r T2_10.r T3_8.l T4_2.r T5_2.r suffix5357 = some suffix5357 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_8.l.v).add T4_2.r.v).add T5_2.r.v) T1_3.r T2_10.r T3_8.l T4_2.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5357
  | decide +kernel

theorem ok_root_8_2_2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_8.r.v).add T4_2.l.v).add T5_2.l.v) T1_3.r T2_10.r T3_8.r T4_2.l T5_2.l suffix5357 = some suffix5359 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_8.r.v).add T4_2.l.v).add T5_2.l.v) T1_3.r T2_10.r T3_8.r T4_2.l T5_2.l ([0, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix5359
  | decide +kernel

theorem ok_root_8_2_2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_8.r.v).add T4_2.l.v).add T5_2.r.v) T1_3.r T2_10.r T3_8.r T4_2.l T5_2.r suffix5359 = some suffix5404 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_8.r.v).add T4_2.l.v).add T5_2.r.v) T1_3.r T2_10.r T3_8.r T4_2.l T5_2.r ([0, 2994662880534817162, 3990187698332955922, 0, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 0, 635, 1039, 635, 1039, 635, 91, 635, 635, 1039, 1039, 91, 91, 635, 635, 1039, 1039, 635, 635, 635, 635, 635, 635, 635, 17, 4467514988797367770, 2724456042582244366, 1796749583458789482, 1977079408700576282, 3485783733466088086] ++ tail) = some tail from by
      intro tail
      rfl) suffix5404
  | decide +kernel

theorem ok_root_8_2_2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_8.r.v).add T4_2.r.v).add T5_2.l.v) T1_3.r T2_10.r T3_8.r T4_2.r T5_2.l suffix5404 = some suffix5404 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_8.r.v).add T4_2.r.v).add T5_2.l.v) T1_3.r T2_10.r T3_8.r T4_2.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5404
  | decide +kernel

theorem ok_root_8_2_2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_8.r.v).add T4_2.r.v).add T5_2.r.v) T1_3.r T2_10.r T3_8.r T4_2.r T5_2.r suffix5404 = some suffix5404 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_8.r.v).add T4_2.r.v).add T5_2.r.v) T1_3.r T2_10.r T3_8.r T4_2.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5404
  | decide +kernel

theorem ok_root_8_2_2 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_10.v).add T3_8.v).add T4_2.v).add T5_2.v) T1_3 T2_10 T3_8 T4_2 T5_2 suffix5011 = some suffix5404 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_3 T2_10 T3_8 T4_2 T5_2 suffix5012 = some suffix5404
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5211)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5173)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5014)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5014)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5013)
            · exact ok_root_8_2_2_b0
            · exact ok_root_8_2_2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5014)
            · exact ok_root_8_2_2_b2
            · exact ok_root_8_2_2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5173)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5029)
            · exact ok_root_8_2_2_b4
            · exact ok_root_8_2_2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5173)
            · exact ok_root_8_2_2_b6
            · exact ok_root_8_2_2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5174)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5174)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5173)
            · exact ok_root_8_2_2_b8
            · exact ok_root_8_2_2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5174)
            · exact ok_root_8_2_2_b10
            · exact ok_root_8_2_2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5211)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5175)
            · exact ok_root_8_2_2_b12
            · exact ok_root_8_2_2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5211)
            · exact ok_root_8_2_2_b14
            · exact ok_root_8_2_2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5357)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5213)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5213)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5212)
            · exact ok_root_8_2_2_b16
            · exact ok_root_8_2_2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5213)
            · exact ok_root_8_2_2_b18
            · exact ok_root_8_2_2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5356)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5227)
            · exact ok_root_8_2_2_b20
            · exact ok_root_8_2_2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5356)
            · exact ok_root_8_2_2_b22
            · exact ok_root_8_2_2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5357)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5357)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5357)
            · exact ok_root_8_2_2_b24
            · exact ok_root_8_2_2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5357)
            · exact ok_root_8_2_2_b26
            · exact ok_root_8_2_2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5404)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5359)
            · exact ok_root_8_2_2_b28
            · exact ok_root_8_2_2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5404)
            · exact ok_root_8_2_2_b30
            · exact ok_root_8_2_2_b31

theorem ok_root_8_2_3 : run_root_8_2 T5_3 suffix5404 = some suffix5483 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_2 T5_3 ([0, 0, 4608670586100298358, 4609119255043028362, 4014354220019408902, 4609339947517210766, 0, 1039, 1039, 1039, 1039, 1039, 91, 1039, 1039, 1039, 635, 1039, 1039, 1039, 635, 1039, 635, 4401303732542517254, 4609726022211228350, 0, 5, 4168435835382797754, 0, 91, 91, 91, 1039, 91, 1039, 91, 1039, 635, 91, 91, 91, 1039, 4293692390000038886, 5, 0, 1, 1, 0, 1039, 1039, 1039, 1039, 1039, 635, 1039, 635, 1039, 1039, 1039, 1039, 4051368067267280902, 1, 0, 0, 1039, 635, 1039, 635, 91, 1039, 1039, 1039, 1039, 1039, 1039, 3717364103053742086, 4610526947053679134, 3246038487245264970, 2389901813582274566] ++ tail) = some tail from by
      intro tail
      rfl) suffix5483
  | decide +kernel

theorem ok_root_8_2_4 : run_root_8_2 T5_4 suffix5483 = some suffix5483 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_2 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5483
  | decide +kernel

theorem ok_root_8_2_5 : run_root_8_2 T5_5 suffix5483 = some suffix5483 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_2 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5483
  | decide +kernel

theorem ok_root_8_2_6 : run_root_8_2 T5_6 suffix5483 = some suffix5483 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_2 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5483
  | decide +kernel

theorem ok_root_8_2_7 : run_root_8_2 T5_7 suffix5483 = some suffix5483 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_2 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5483
  | decide +kernel

theorem ok_root_8_2_8 : run_root_8_2 T5_8 suffix5483 = some suffix5483 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_2 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5483
  | decide +kernel

theorem ok_root_8_2_9 : run_root_8_2 T5_9 suffix5483 = some suffix5483 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_2 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5483
  | decide +kernel

theorem ok_root_8_2_10 : run_root_8_2 T5_10 suffix5483 = some suffix5483 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_2 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5483
  | decide +kernel

theorem ok_root_8_2_11 : run_root_8_2 T5_11 suffix5483 = some suffix5483 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_2 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5483
  | decide +kernel

theorem ok_root_8_2 : run_root_8 T4_2 suffix5007 = some suffix5483 := by
  have h12 : allH [] run_root_8_2 suffix5483 = some suffix5483 := rfl
  have h11 := prepend (f := run_root_8_2) ok_root_8_2_11 h12
  have h10 := prepend (f := run_root_8_2) ok_root_8_2_10 h11
  have h9 := prepend (f := run_root_8_2) ok_root_8_2_9 h10
  have h8 := prepend (f := run_root_8_2) ok_root_8_2_8 h9
  have h7 := prepend (f := run_root_8_2) ok_root_8_2_7 h8
  have h6 := prepend (f := run_root_8_2) ok_root_8_2_6 h7
  have h5 := prepend (f := run_root_8_2) ok_root_8_2_5 h6
  have h4 := prepend (f := run_root_8_2) ok_root_8_2_4 h5
  have h3 := prepend (f := run_root_8_2) ok_root_8_2_3 h4
  have h2 := prepend (f := run_root_8_2) ok_root_8_2_2 h3
  have h1 := prepend (f := run_root_8_2) ok_root_8_2_1 h2
  have h0 := prepend (f := run_root_8_2) ok_root_8_2_0 h1
  exact h0

theorem ok_root_8_3 : run_root_8 T4_3 suffix5483 = some suffix5483 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5483
  | decide +kernel

theorem ok_root_8_4 : run_root_8 T4_4 suffix5483 = some suffix5483 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5483
  | decide +kernel

theorem ok_root_8_5 : run_root_8 T4_5 suffix5483 = some suffix5483 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5483
  | decide +kernel

theorem ok_root_8_6 : run_root_8 T4_6 suffix5483 = some suffix5488 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_6 ([0, 0, 3905906888141258758, 3762468230412443654, 3110025821246624686] ++ tail) = some tail from by
      intro tail
      rfl) suffix5488
  | decide +kernel

theorem ok_root_8_7 : run_root_8 T4_7 suffix5488 = some suffix5502 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_7 ([3263913466292835850, 0, 0, 4301067355790557190, 3950889618180755462, 17, 4030727974666326398, 4363993608579527350, 0, 3735577569055584262, 3451042272911553030, 3509992966858495138, 1768313771348986514, 2389836907802794170] ++ tail) = some tail from by
      intro tail
      rfl) suffix5502
  | decide +kernel

theorem ok_root_8_8 : run_root_8 T4_8 suffix5502 = some suffix5510 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_8 ([2804675045148342186, 0, 17, 0, 2999729097061430850, 3458769820449757194, 1272935404398836530, 1768801953656789322] ++ tail) = some tail from by
      intro tail
      rfl) suffix5510
  | decide +kernel

theorem ok_root_8_9 : run_root_8 T4_9 suffix5510 = some suffix5512 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_9 ([2585073291784702778, 2693159734129793690] ++ tail) = some tail from by
      intro tail
      rfl) suffix5512
  | decide +kernel

theorem ok_root_8_10 : run_root_8 T4_10 suffix5512 = some suffix5514 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_10 ([1774425779697372662, 1324066215805308766] ++ tail) = some tail from by
      intro tail
      rfl) suffix5514
  | decide +kernel

theorem ok_root_8_11 : run_root_8 T4_11 suffix5514 = some suffix5516 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_11 ([0, 6195604386614558] ++ tail) = some tail from by
      intro tail
      rfl) suffix5516
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix170 = some suffix5516 := by
  have h12 : allH [] run_root_8 suffix5516 = some suffix5516 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_3.v).add T2_10.v).add T3_9.v).add v.v) T1_3 T2_10 T3_9 v L5

theorem ok_root_9_0 : run_root_9 T4_0 suffix5516 = some suffix5526 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_0 ([0, 6019909396917390, 103591276442250454, 5585276028210662, 0, 1378109455893596858, 355793147791297942, 4644258508033334, 5923359855562390, 6441938209139674] ++ tail) = some tail from by
      intro tail
      rfl) suffix5526
  | decide +kernel

noncomputable def run_root_9_1 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_10.v).add T3_9.v).add T4_1.v).add v.v) T1_3 T2_10 T3_9 T4_1 v

theorem ok_root_9_1_0 : run_root_9_1 T5_0 suffix5526 = some suffix5526 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_1 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5526
  | decide +kernel

theorem ok_root_9_1_1 : run_root_9_1 T5_1 suffix5526 = some suffix5530 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_1 T5_1 ([0, 269684574349426118, 2021320191818963650, 513406394104281498] ++ tail) = some tail from by
      intro tail
      rfl) suffix5530
  | decide +kernel

theorem ok_root_9_1_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_9.l.v).add T4_1.l.v).add T5_2.l.v) T1_3.l T2_10.l T3_9.l T4_1.l T5_2.l suffix5531 = some suffix5626 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_9.l.v).add T4_1.l.v).add T5_2.l.v) T1_3.l T2_10.l T3_9.l T4_1.l T5_2.l ([0, 635677963035082718, 269500556357484286, 0, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 91, 1103, 91, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 91, 1103, 1103, 1103, 1103, 951487536238440446, 7198515812732390, 1062037917866118606, 0, 1103, 91, 91, 91, 1103, 1103, 1103, 91, 91, 91, 91, 1103, 91, 1103, 91, 1103, 1103, 1103, 91, 1103, 91, 1103, 1103, 70634826560638974, 6626839681538482, 7716725503425330, 0, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 6696577426307610, 7163392115600178, 224298662676638894, 7611678916123670, 7321210915359682] ++ tail) = some tail from by
      intro tail
      rfl) suffix5626
  | decide +kernel

theorem ok_root_9_1_2_b1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_1.l.l.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.l T3_9.l.l T4_1.l.l T5_2.r.l suffix5627 = some suffix5645 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_1.l.l.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.l T3_9.l.l T4_1.l.l T5_2.r.l ([0, 1103, 1583, 1103, 1583, 1583, 1583, 1103, 1583, 1583, 1583, 1103, 1583, 1583, 1103, 1583, 1103, 1583] ++ tail) = some tail from by
      intro tail
      rfl) suffix5645
  | decide +kernel

theorem ok_root_9_1_2_b1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_1.l.l.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.l T3_9.l.l T4_1.l.l T5_2.r.r suffix5645 = some suffix5646 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_1.l.l.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.l T3_9.l.l T4_1.l.l T5_2.r.r ([1324066329378629634] ++ tail) = some tail from by
      intro tail
      rfl) suffix5646
  | decide +kernel

theorem ok_root_9_1_2_b1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_1.l.r.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.l T3_9.l.l T4_1.l.r T5_2.r.l suffix5646 = some suffix5679 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_1.l.r.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.l T3_9.l.l T4_1.l.r T5_2.r.l ([0, 1103, 1103, 91, 91, 1103, 1583, 1103, 1103, 91, 91, 91, 91, 1103, 1583, 1103, 91, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 91, 91, 91, 91, 1103, 1103, 1103, 1103] ++ tail) = some tail from by
      intro tail
      rfl) suffix5679
  | decide +kernel

theorem ok_root_9_1_2_b1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_1.l.r.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.l T3_9.l.l T4_1.l.r T5_2.r.r suffix5679 = some suffix5709 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_1.l.r.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.l T3_9.l.l T4_1.l.r T5_2.r.r ([0, 1583, 1583, 1583, 1583, 1583, 1583, 91, 1583, 91, 91, 1583, 1583, 1583, 1583, 1583, 1583, 1583, 1583, 1583, 1583, 1583, 91, 1583, 91, 91, 1583, 1583, 1583, 1583] ++ tail) = some tail from by
      intro tail
      rfl) suffix5709
  | decide +kernel

theorem ok_root_9_1_2_b1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_1.l.l.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.l T3_9.l.r T4_1.l.l T5_2.r.l suffix5709 = some suffix5710 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_1.l.l.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.l T3_9.l.r T4_1.l.l T5_2.r.l ([4555704697551626] ++ tail) = some tail from by
      intro tail
      rfl) suffix5710
  | decide +kernel

theorem ok_root_9_1_2_b1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_1.l.l.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.l T3_9.l.r T4_1.l.l T5_2.r.r suffix5710 = some suffix5711 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_1.l.l.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.l T3_9.l.r T4_1.l.l T5_2.r.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix5711
  | decide +kernel

theorem ok_root_9_1_2_b1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_1.l.r.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.l T3_9.l.r T4_1.l.r T5_2.r.l suffix5711 = some suffix5730 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_1.l.r.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.l T3_9.l.r T4_1.l.r T5_2.r.l ([0, 1583, 1103, 1583, 1583, 1583, 1103, 1583, 1583, 1103, 1583, 1103, 1583, 1103, 1583, 1103, 1103, 6098932886428154, 1583] ++ tail) = some tail from by
      intro tail
      rfl) suffix5730
  | decide +kernel

theorem ok_root_9_1_2_b1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_1.l.r.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.l T3_9.l.r T4_1.l.r T5_2.r.r suffix5730 = some suffix5744 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_1.l.r.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.l T3_9.l.r T4_1.l.r T5_2.r.r ([0, 1583, 1583, 1583, 1583, 1583, 1583, 1583, 1583, 1583, 491, 1583, 1583, 1583] ++ tail) = some tail from by
      intro tail
      rfl) suffix5744
  | decide +kernel

theorem ok_root_9_1_2_b1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_1.l.l.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.r T3_9.l.l T4_1.l.l T5_2.r.l suffix5744 = some suffix5761 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_1.l.l.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.r T3_9.l.l T4_1.l.l T5_2.r.l ([0, 6117404953483570, 91, 91, 1583, 1583, 6926344129587986, 91, 91, 6996540982619238, 1103, 6433892436547754, 7014107709528618, 1583, 7594494575758218, 91, 7014159190350450] ++ tail) = some tail from by
      intro tail
      rfl) suffix5761
  | decide +kernel

theorem ok_root_9_1_2_b1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_1.l.l.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.r T3_9.l.l T4_1.l.l T5_2.r.r suffix5761 = some suffix5762 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_1.l.l.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.r T3_9.l.l T4_1.l.l T5_2.r.r ([490901136453749498] ++ tail) = some tail from by
      intro tail
      rfl) suffix5762
  | decide +kernel

theorem ok_root_9_1_2_b1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_1.l.r.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.r T3_9.l.l T4_1.l.r T5_2.r.l suffix5762 = some suffix5795 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_1.l.r.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.r T3_9.l.l T4_1.l.r T5_2.r.l ([0, 91, 91, 91, 91, 1103, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 1103, 1583, 91, 91, 91, 91, 91, 91, 7814220614577318, 91, 91, 91] ++ tail) = some tail from by
      intro tail
      rfl) suffix5795
  | decide +kernel

theorem ok_root_9_1_2_b1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_1.l.r.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.r T3_9.l.l T4_1.l.r T5_2.r.r suffix5795 = some suffix5828 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_1.l.r.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.r T3_9.l.l T4_1.l.r T5_2.r.r ([0, 91, 91, 91, 91, 1583, 1583, 91, 91, 91, 91, 91, 91, 91, 1583, 91, 91, 91, 91, 91, 91, 1583, 1583, 91, 91, 91, 91, 91, 91, 91, 1583, 91, 91] ++ tail) = some tail from by
      intro tail
      rfl) suffix5828
  | decide +kernel

theorem ok_root_9_1_2_b1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_1.l.l.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.r T3_9.l.r T4_1.l.l T5_2.r.l suffix5828 = some suffix5829 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_1.l.l.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.r T3_9.l.r T4_1.l.l T5_2.r.l ([5809035226598614] ++ tail) = some tail from by
      intro tail
      rfl) suffix5829
  | decide +kernel

theorem ok_root_9_1_2_b1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_1.l.l.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.r T3_9.l.r T4_1.l.l T5_2.r.r suffix5829 = some suffix5830 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_1.l.l.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.r T3_9.l.r T4_1.l.l T5_2.r.r ([445864805482908522] ++ tail) = some tail from by
      intro tail
      rfl) suffix5830
  | decide +kernel

theorem ok_root_9_1_2_b1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_1.l.r.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.r T3_9.l.r T4_1.l.r T5_2.r.l suffix5830 = some suffix5849 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_1.l.r.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.r T3_9.l.r T4_1.l.r T5_2.r.l ([0, 1583, 1583, 1583, 1583, 1583, 7216069419167550, 1583, 7084287458286338, 1583, 1103, 491, 7259801254759574, 1583, 7743817653234846, 7093160768342898, 305293216073690598, 1583, 969603953184784382] ++ tail) = some tail from by
      intro tail
      rfl) suffix5849
  | decide +kernel

theorem ok_root_9_1_2_b1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_1.l.r.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.r T3_9.l.r T4_1.l.r T5_2.r.r suffix5849 = some suffix5877 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_1.l.r.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.r T3_9.l.r T4_1.l.r T5_2.r.r ([0, 1583, 1583, 491, 1583, 1583, 1583, 1583, 1583, 1583, 1583, 1495958440639787006, 1583, 1583, 1583, 491, 491, 1583, 491, 491, 1583, 266055424102455122, 491, 491, 6037982761953794, 175763529430800314, 491, 491] ++ tail) = some tail from by
      intro tail
      rfl) suffix5877
  | decide +kernel

theorem ok_root_9_1_2_b1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_1.l.l.v).add T5_2.r.l.v) T1_3.l.r T2_10.l.l T3_9.l.l T4_1.l.l T5_2.r.l suffix5877 = some suffix5878 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_1.l.l.v).add T5_2.r.l.v) T1_3.l.r T2_10.l.l T3_9.l.l T4_1.l.l T5_2.r.l ([5809215934642314] ++ tail) = some tail from by
      intro tail
      rfl) suffix5878
  | decide +kernel

theorem ok_root_9_1_2_b1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_1.l.l.v).add T5_2.r.r.v) T1_3.l.r T2_10.l.l T3_9.l.l T4_1.l.l T5_2.r.r suffix5878 = some suffix5879 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_1.l.l.v).add T5_2.r.r.v) T1_3.l.r T2_10.l.l T3_9.l.l T4_1.l.l T5_2.r.r ([67668342197434058] ++ tail) = some tail from by
      intro tail
      rfl) suffix5879
  | decide +kernel

theorem ok_root_9_1_2_b1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_1.l.r.v).add T5_2.r.l.v) T1_3.l.r T2_10.l.l T3_9.l.l T4_1.l.r T5_2.r.l suffix5879 = some suffix5912 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_1.l.r.v).add T5_2.r.l.v) T1_3.l.r T2_10.l.l T3_9.l.l T4_1.l.r T5_2.r.l ([0, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 91, 91, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 5594038450984250, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103] ++ tail) = some tail from by
      intro tail
      rfl) suffix5912
  | decide +kernel

theorem ok_root_9_1_2_b1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_1.l.r.v).add T5_2.r.r.v) T1_3.l.r T2_10.l.l T3_9.l.l T4_1.l.r T5_2.r.r suffix5912 = some suffix5941 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_1.l.r.v).add T5_2.r.r.v) T1_3.l.r T2_10.l.l T3_9.l.l T4_1.l.r T5_2.r.r ([0, 1583, 17, 1583, 1576268012333568454, 1583, 1583, 1583, 1583, 635077915255116446, 91, 1583, 1583, 1583, 1583, 1583, 131149745606251302, 274992246548328942, 878210542403842310, 193848279870468702, 842181676640178614, 5620555503596770, 257268127350149934, 5409526798717950, 428158622883451422, 5576540729029930, 212161762374185854, 5383061252117618, 338016261633806982] ++ tail) = some tail from by
      intro tail
      rfl) suffix5941
  | decide +kernel

theorem ok_root_9_1_2_b1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_1.l.l.v).add T5_2.r.l.v) T1_3.l.r T2_10.l.l T3_9.l.r T4_1.l.l T5_2.r.l suffix5941 = some suffix5942 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_1.l.l.v).add T5_2.r.l.v) T1_3.l.r T2_10.l.l T3_9.l.r T4_1.l.l T5_2.r.l ([5694695186577682] ++ tail) = some tail from by
      intro tail
      rfl) suffix5942
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay03_10
