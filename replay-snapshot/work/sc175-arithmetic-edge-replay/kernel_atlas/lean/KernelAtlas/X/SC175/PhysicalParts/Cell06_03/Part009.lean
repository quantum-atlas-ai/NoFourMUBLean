import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell06_03.Part008

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay06_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_3_3_7 : run_root_3_3 T5_7 suffix9629 = some suffix9813 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_3 T5_7 ([0, 0, 2080671727293595406, 3026426713510362114, 0, 17, 17, 17, 2270042367853600574, 17, 17, 2819551522021449094, 2441662367830908438, 17, 17, 17, 17, 0, 2756211524867894162, 2162079661714803742, 17, 2972569264485501138, 2369790601281390690, 3895622049505530702, 3431750297170281786, 0, 17, 3197563705282370442, 3314657586705033498, 3463276117246650682, 0, 2873304875222842382, 17, 0, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 3413736349672941738, 2504009954173947254, 3044441421055908990, 17, 0, 263, 263, 263, 263, 751, 17, 1107, 263, 751, 3017736130813500638, 751, 263, 751, 17, 751, 17, 263, 263, 263, 263, 751, 263, 263, 263, 751, 263, 263, 263, 751, 751, 751, 751, 3517318905381976474, 17, 2702168020654636526, 17, 3179549881007974730, 3733492017278371402, 0, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 2558748271684692394, 263, 263, 263, 263, 263, 263, 263, 751, 263, 263, 263, 3967679223411917914, 2666324489606105874, 17, 3395722234396158354, 3823563774080272082, 0, 263, 263, 263, 263, 751, 263, 263, 263, 219, 263, 219, 263, 751, 751, 751, 263, 219, 219, 219, 219, 751, 751, 751, 263, 219, 219, 219, 219, 751, 751, 751, 751, 4111793978441991482, 3224585456810699402, 2945362571535412130, 3598383908197959690, 3544340150691890762, 3071462480835423058] ++ tail) = some tail from by
      intro tail
      rfl) suffix9813
  | decide +kernel

theorem ok_root_3_3_8 : run_root_3_3 T5_8 suffix9813 = some suffix9814 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_3 T5_8 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix9814
  | decide +kernel

theorem ok_root_3_3_9 : run_root_3_3 T5_9 suffix9814 = some suffix9814 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_3 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9814
  | decide +kernel

theorem ok_root_3_3_10 : run_root_3_3 T5_10 suffix9814 = some suffix9814 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_3 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9814
  | decide +kernel

theorem ok_root_3_3_11 : run_root_3_3 T5_11 suffix9814 = some suffix9814 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_3 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9814
  | decide +kernel

theorem ok_root_3_3 : run_root_3 T4_3 suffix9301 = some suffix9814 := by
  have h12 : allH [] run_root_3_3 suffix9814 = some suffix9814 := rfl
  have h11 := prepend (f := run_root_3_3) ok_root_3_3_11 h12
  have h10 := prepend (f := run_root_3_3) ok_root_3_3_10 h11
  have h9 := prepend (f := run_root_3_3) ok_root_3_3_9 h10
  have h8 := prepend (f := run_root_3_3) ok_root_3_3_8 h9
  have h7 := prepend (f := run_root_3_3) ok_root_3_3_7 h8
  have h6 := prepend (f := run_root_3_3) ok_root_3_3_6 h7
  have h5 := prepend (f := run_root_3_3) ok_root_3_3_5 h6
  have h4 := prepend (f := run_root_3_3) ok_root_3_3_4 h5
  have h3 := prepend (f := run_root_3_3) ok_root_3_3_3 h4
  have h2 := prepend (f := run_root_3_3) ok_root_3_3_2 h3
  have h1 := prepend (f := run_root_3_3) ok_root_3_3_1 h2
  have h0 := prepend (f := run_root_3_3) ok_root_3_3_0 h1
  exact h0

noncomputable def run_root_3_4 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_3.v).add T3_3.v).add T4_4.v).add v.v) T1_6 T2_3 T3_3 T4_4 v

theorem ok_root_3_4_0 : run_root_3_4 T5_0 suffix9814 = some suffix9814 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_4 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9814
  | decide +kernel

theorem ok_root_3_4_1 : run_root_3_4 T5_1 suffix9814 = some suffix9814 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_4 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9814
  | decide +kernel

theorem ok_root_3_4_2 : run_root_3_4 T5_2 suffix9814 = some suffix9814 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_4 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9814
  | decide +kernel

theorem ok_root_3_4_3 : run_root_3_4 T5_3 suffix9814 = some suffix9814 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_4 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9814
  | decide +kernel

theorem ok_root_3_4_4 : run_root_3_4 T5_4 suffix9814 = some suffix9814 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_4 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9814
  | decide +kernel

theorem ok_root_3_4_5 : run_root_3_4 T5_5 suffix9814 = some suffix9815 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_4 T5_5 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix9815
  | decide +kernel

theorem ok_root_3_4_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_3.l.v).add T4_4.l.v).add T5_6.l.v) T1_6.l T2_3.l T3_3.l T4_4.l T5_6.l suffix9816 = some suffix9817 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_3.l.v).add T4_4.l.v).add T5_6.l.v) T1_6.l T2_3.l T3_3.l T4_4.l T5_6.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix9817
  | decide +kernel

theorem ok_root_3_4_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_3.l.v).add T4_4.l.v).add T5_6.r.v) T1_6.l T2_3.l T3_3.l T4_4.l T5_6.r suffix9817 = some suffix9821 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_3.l.v).add T4_4.l.v).add T5_6.r.v) T1_6.l T2_3.l T3_3.l T4_4.l T5_6.r ([0, 21, 42823002984042494, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix9821
  | decide +kernel

theorem ok_root_3_4_6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_3.l.v).add T4_4.r.v).add T5_6.l.v) T1_6.l T2_3.l T3_3.l T4_4.r T5_6.l suffix9821 = some suffix9821 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_3.l.v).add T4_4.r.v).add T5_6.l.v) T1_6.l T2_3.l T3_3.l T4_4.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9821
  | decide +kernel

theorem ok_root_3_4_6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_3.l.v).add T4_4.r.v).add T5_6.r.v) T1_6.l T2_3.l T3_3.l T4_4.r T5_6.r suffix9821 = some suffix9822 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_3.l.v).add T4_4.r.v).add T5_6.r.v) T1_6.l T2_3.l T3_3.l T4_4.r T5_6.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix9822
  | decide +kernel

theorem ok_root_3_4_6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_3.r.v).add T4_4.l.v).add T5_6.l.v) T1_6.l T2_3.l T3_3.r T4_4.l T5_6.l suffix9822 = some suffix9822 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_3.r.v).add T4_4.l.v).add T5_6.l.v) T1_6.l T2_3.l T3_3.r T4_4.l T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9822
  | decide +kernel

theorem ok_root_3_4_6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_3.r.v).add T4_4.l.v).add T5_6.r.v) T1_6.l T2_3.l T3_3.r T4_4.l T5_6.r suffix9822 = some suffix9822 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_3.r.v).add T4_4.l.v).add T5_6.r.v) T1_6.l T2_3.l T3_3.r T4_4.l T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9822
  | decide +kernel

theorem ok_root_3_4_6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_3.r.v).add T4_4.r.v).add T5_6.l.v) T1_6.l T2_3.l T3_3.r T4_4.r T5_6.l suffix9822 = some suffix9822 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_3.r.v).add T4_4.r.v).add T5_6.l.v) T1_6.l T2_3.l T3_3.r T4_4.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9822
  | decide +kernel

theorem ok_root_3_4_6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_3.r.v).add T4_4.r.v).add T5_6.r.v) T1_6.l T2_3.l T3_3.r T4_4.r T5_6.r suffix9822 = some suffix9822 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_3.r.v).add T4_4.r.v).add T5_6.r.v) T1_6.l T2_3.l T3_3.r T4_4.r T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9822
  | decide +kernel

theorem ok_root_3_4_6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_3.l.v).add T4_4.l.v).add T5_6.l.v) T1_6.l T2_3.r T3_3.l T4_4.l T5_6.l suffix9822 = some suffix9823 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_3.l.v).add T4_4.l.v).add T5_6.l.v) T1_6.l T2_3.r T3_3.l T4_4.l T5_6.l ([7312536174317102] ++ tail) = some tail from by
      intro tail
      rfl) suffix9823
  | decide +kernel

theorem ok_root_3_4_6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_3.l.v).add T4_4.l.v).add T5_6.r.v) T1_6.l T2_3.r T3_3.l T4_4.l T5_6.r suffix9823 = some suffix9839 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_3.l.v).add T4_4.l.v).add T5_6.r.v) T1_6.l T2_3.r T3_3.l T4_4.l T5_6.r ([0, 799172126459641854, 1159407097054502878, 7163225670909934, 520063470143234046, 21, 7408992415756022, 762871126384713726, 7084017456803774, 403356598930014206, 943313556861083646, 1, 223502335333892094, 1, 1132078056304271358, 421247774534615038] ++ tail) = some tail from by
      intro tail
      rfl) suffix9839
  | decide +kernel

theorem ok_root_3_4_6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_3.l.v).add T4_4.r.v).add T5_6.l.v) T1_6.l T2_3.r T3_3.l T4_4.r T5_6.l suffix9839 = some suffix9839 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_3.l.v).add T4_4.r.v).add T5_6.l.v) T1_6.l T2_3.r T3_3.l T4_4.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9839
  | decide +kernel

theorem ok_root_3_4_6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_3.l.v).add T4_4.r.v).add T5_6.r.v) T1_6.l T2_3.r T3_3.l T4_4.r T5_6.r suffix9839 = some suffix9840 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_3.l.v).add T4_4.r.v).add T5_6.r.v) T1_6.l T2_3.r T3_3.l T4_4.r T5_6.r ([7381994587647262] ++ tail) = some tail from by
      intro tail
      rfl) suffix9840
  | decide +kernel

theorem ok_root_3_4_6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_3.r.v).add T4_4.l.v).add T5_6.l.v) T1_6.l T2_3.r T3_3.r T4_4.l T5_6.l suffix9840 = some suffix9840 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_3.r.v).add T4_4.l.v).add T5_6.l.v) T1_6.l T2_3.r T3_3.r T4_4.l T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9840
  | decide +kernel

theorem ok_root_3_4_6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_3.r.v).add T4_4.l.v).add T5_6.r.v) T1_6.l T2_3.r T3_3.r T4_4.l T5_6.r suffix9840 = some suffix9841 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_3.r.v).add T4_4.l.v).add T5_6.r.v) T1_6.l T2_3.r T3_3.r T4_4.l T5_6.r ([789540515348099070] ++ tail) = some tail from by
      intro tail
      rfl) suffix9841
  | decide +kernel

theorem ok_root_3_4_6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_3.r.v).add T4_4.r.v).add T5_6.l.v) T1_6.l T2_3.r T3_3.r T4_4.r T5_6.l suffix9841 = some suffix9841 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_3.r.v).add T4_4.r.v).add T5_6.l.v) T1_6.l T2_3.r T3_3.r T4_4.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9841
  | decide +kernel

theorem ok_root_3_4_6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_3.r.v).add T4_4.r.v).add T5_6.r.v) T1_6.l T2_3.r T3_3.r T4_4.r T5_6.r suffix9841 = some suffix9842 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_3.r.v).add T4_4.r.v).add T5_6.r.v) T1_6.l T2_3.r T3_3.r T4_4.r T5_6.r ([6977846059044446] ++ tail) = some tail from by
      intro tail
      rfl) suffix9842
  | decide +kernel

theorem ok_root_3_4_6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_3.l.v).add T4_4.l.v).add T5_6.l.v) T1_6.r T2_3.l T3_3.l T4_4.l T5_6.l suffix9842 = some suffix9843 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_3.l.v).add T4_4.l.v).add T5_6.l.v) T1_6.r T2_3.l T3_3.l T4_4.l T5_6.l ([7532600589945966] ++ tail) = some tail from by
      intro tail
      rfl) suffix9843
  | decide +kernel

theorem ok_root_3_4_6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_3.l.v).add T4_4.l.v).add T5_6.r.v) T1_6.r T2_3.l T3_3.l T4_4.l T5_6.r suffix9843 = some suffix9857 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_3.l.v).add T4_4.l.v).add T5_6.r.v) T1_6.r T2_3.l T3_3.l T4_4.l T5_6.r ([0, 21, 21, 7066995692531294, 21, 21, 231851530169773814, 21, 7568054915984646, 313584397035916274, 21, 21, 880633278265904074, 367794374734584754] ++ tail) = some tail from by
      intro tail
      rfl) suffix9857
  | decide +kernel

theorem ok_root_3_4_6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_3.l.v).add T4_4.r.v).add T5_6.l.v) T1_6.r T2_3.l T3_3.l T4_4.r T5_6.l suffix9857 = some suffix9857 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_3.l.v).add T4_4.r.v).add T5_6.l.v) T1_6.r T2_3.l T3_3.l T4_4.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9857
  | decide +kernel

theorem ok_root_3_4_6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_3.l.v).add T4_4.r.v).add T5_6.r.v) T1_6.r T2_3.l T3_3.l T4_4.r T5_6.r suffix9857 = some suffix9858 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_3.l.v).add T4_4.r.v).add T5_6.r.v) T1_6.r T2_3.l T3_3.l T4_4.r T5_6.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix9858
  | decide +kernel

theorem ok_root_3_4_6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_3.r.v).add T4_4.l.v).add T5_6.l.v) T1_6.r T2_3.l T3_3.r T4_4.l T5_6.l suffix9858 = some suffix9858 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_3.r.v).add T4_4.l.v).add T5_6.l.v) T1_6.r T2_3.l T3_3.r T4_4.l T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9858
  | decide +kernel

theorem ok_root_3_4_6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_3.r.v).add T4_4.l.v).add T5_6.r.v) T1_6.r T2_3.l T3_3.r T4_4.l T5_6.r suffix9858 = some suffix9859 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_3.r.v).add T4_4.l.v).add T5_6.r.v) T1_6.r T2_3.l T3_3.r T4_4.l T5_6.r ([637271532102606078] ++ tail) = some tail from by
      intro tail
      rfl) suffix9859
  | decide +kernel

theorem ok_root_3_4_6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_3.r.v).add T4_4.r.v).add T5_6.l.v) T1_6.r T2_3.l T3_3.r T4_4.r T5_6.l suffix9859 = some suffix9859 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_3.r.v).add T4_4.r.v).add T5_6.l.v) T1_6.r T2_3.l T3_3.r T4_4.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9859
  | decide +kernel

theorem ok_root_3_4_6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_3.r.v).add T4_4.r.v).add T5_6.r.v) T1_6.r T2_3.l T3_3.r T4_4.r T5_6.r suffix9859 = some suffix9859 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_3.r.v).add T4_4.r.v).add T5_6.r.v) T1_6.r T2_3.l T3_3.r T4_4.r T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9859
  | decide +kernel

theorem ok_root_3_4_6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_3.l.v).add T4_4.l.v).add T5_6.l.v) T1_6.r T2_3.r T3_3.l T4_4.l T5_6.l suffix9859 = some suffix9867 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_3.l.v).add T4_4.l.v).add T5_6.l.v) T1_6.r T2_3.r T3_3.l T4_4.l T5_6.l ([0, 7444571363151398, 7426842123554590, 1, 7567750618770830, 7558765928492606, 7690441136737670, 7365569319595758] ++ tail) = some tail from by
      intro tail
      rfl) suffix9867
  | decide +kernel

theorem ok_root_3_4_6_b25_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_6.r.l T2_3.r.l T3_3.l.l T4_4.l.l T5_6.r.l suffix9868 = some suffix9869 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_6.r.l T2_3.r.l T3_3.l.l T4_4.l.l T5_6.r.l ([7312767347920598] ++ tail) = some tail from by
      intro tail
      rfl) suffix9869
  | decide +kernel

theorem ok_root_3_4_6_b25_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_6.r.l T2_3.r.l T3_3.l.l T4_4.l.l T5_6.r.r suffix9869 = some suffix9902 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_6.r.l T2_3.r.l T3_3.l.l T4_4.l.l T5_6.r.r ([0, 859, 263, 859, 263, 322037486418505726, 1107, 1107, 1107, 859, 263, 859, 859, 520116490885681150, 859, 859, 859, 859, 263, 859, 263, 69968071449407486, 859, 859, 859, 859, 263, 859, 263, 859, 859, 859, 859] ++ tail) = some tail from by
      intro tail
      rfl) suffix9902
  | decide +kernel

theorem ok_root_3_4_6_b25_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_6.r.l T2_3.r.l T3_3.l.l T4_4.l.r T5_6.r.l suffix9902 = some suffix9903 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_6.r.l T2_3.r.l T3_3.l.l T4_4.l.r T5_6.r.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix9903
  | decide +kernel

theorem ok_root_3_4_6_b25_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_6.r.l T2_3.r.l T3_3.l.l T4_4.l.r T5_6.r.r suffix9903 = some suffix9928 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_6.r.l T2_3.r.l T3_3.l.l T4_4.l.r T5_6.r.r ([0, 21, 859, 21, 1107, 859, 859, 859, 21, 859, 1107, 859, 859, 859, 21, 859, 1107, 859, 859, 859, 859, 859, 859, 859, 859] ++ tail) = some tail from by
      intro tail
      rfl) suffix9928
  | decide +kernel

theorem ok_root_3_4_6_b25_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_6.r.l T2_3.r.l T3_3.l.r T4_4.l.l T5_6.r.l suffix9928 = some suffix9929 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_6.r.l T2_3.r.l T3_3.l.r T4_4.l.l T5_6.r.l ([7066832734998438] ++ tail) = some tail from by
      intro tail
      rfl) suffix9929
  | decide +kernel

theorem ok_root_3_4_6_b25_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_6.r.l T2_3.r.l T3_3.l.r T4_4.l.l T5_6.r.r suffix9929 = some suffix9930 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_6.r.l T2_3.r.l T3_3.l.r T4_4.l.l T5_6.r.r ([438770608455184382] ++ tail) = some tail from by
      intro tail
      rfl) suffix9930
  | decide +kernel

theorem ok_root_3_4_6_b25_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_6.r.l T2_3.r.l T3_3.l.r T4_4.l.r T5_6.r.l suffix9930 = some suffix9931 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_6.r.l T2_3.r.l T3_3.l.r T4_4.l.r T5_6.r.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix9931
  | decide +kernel

theorem ok_root_3_4_6_b25_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_6.r.l T2_3.r.l T3_3.l.r T4_4.l.r T5_6.r.r suffix9931 = some suffix9932 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_6.r.l T2_3.r.l T3_3.l.r T4_4.l.r T5_6.r.r ([7260024609066654] ++ tail) = some tail from by
      intro tail
      rfl) suffix9932
  | decide +kernel

theorem ok_root_3_4_6_b25_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_6.r.l T2_3.r.r T3_3.l.l T4_4.l.l T5_6.r.l suffix9932 = some suffix9933 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_6.r.l T2_3.r.r T3_3.l.l T4_4.l.l T5_6.r.l ([70301401020858366] ++ tail) = some tail from by
      intro tail
      rfl) suffix9933
  | decide +kernel

theorem ok_root_3_4_6_b25_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_6.r.l T2_3.r.r T3_3.l.l T4_4.l.l T5_6.r.r suffix9933 = some suffix9966 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_6.r.l T2_3.r.r T3_3.l.l T4_4.l.l T5_6.r.r ([0, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 898295349964644350, 859, 859, 859, 751, 263, 859, 859, 751, 751, 859, 859, 751, 751, 859, 859, 751, 751, 859, 859] ++ tail) = some tail from by
      intro tail
      rfl) suffix9966
  | decide +kernel

theorem ok_root_3_4_6_b25_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_6.r.l T2_3.r.r T3_3.l.l T4_4.l.r T5_6.r.l suffix9966 = some suffix9967 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_6.r.l T2_3.r.r T3_3.l.l T4_4.l.r T5_6.r.l ([7611173614112390] ++ tail) = some tail from by
      intro tail
      rfl) suffix9967
  | decide +kernel

theorem ok_root_3_4_6_b25_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_6.r.l T2_3.r.r T3_3.l.l T4_4.l.r T5_6.r.r suffix9967 = some suffix9999 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_6.r.l T2_3.r.r T3_3.l.l T4_4.l.r T5_6.r.r ([0, 859, 859, 859, 859, 859, 859, 21, 859, 859, 859, 859, 859, 859, 1, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859] ++ tail) = some tail from by
      intro tail
      rfl) suffix9999
  | decide +kernel

theorem ok_root_3_4_6_b25_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_6.r.l T2_3.r.r T3_3.l.r T4_4.l.l T5_6.r.l suffix9999 = some suffix10000 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_6.r.l T2_3.r.r T3_3.l.r T4_4.l.l T5_6.r.l ([322142644896681982] ++ tail) = some tail from by
      intro tail
      rfl) suffix10000
  | decide +kernel

theorem ok_root_3_4_6_b25_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_6.r.l T2_3.r.r T3_3.l.r T4_4.l.l T5_6.r.r suffix10000 = some suffix10031 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_6.r.l T2_3.r.r T3_3.l.r T4_4.l.l T5_6.r.r ([0, 1, 1199465306763444222, 1, 1107, 1316312829540474878, 879982437454614526, 1, 1361568299296849918, 1, 952233078091759614, 1, 1, 1, 1, 645997558305533950, 751, 859, 859, 780877071790649342, 1199193099592675326, 376010304503910398, 1107, 751, 751, 859, 859, 1, 751, 1, 924983197892083710] ++ tail) = some tail from by
      intro tail
      rfl) suffix10031
  | decide +kernel

theorem ok_root_3_4_6_b25_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_6.r.l T2_3.r.r T3_3.l.r T4_4.l.r T5_6.r.l suffix10031 = some suffix10032 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_6.r.l T2_3.r.r T3_3.l.r T4_4.l.r T5_6.r.l ([7374073845296942] ++ tail) = some tail from by
      intro tail
      rfl) suffix10032
  | decide +kernel

theorem ok_root_3_4_6_b25_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_6.r.l T2_3.r.r T3_3.l.r T4_4.l.r T5_6.r.r suffix10032 = some suffix10033 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_6.r.l T2_3.r.r T3_3.l.r T4_4.l.r T5_6.r.r ([106198247627247614] ++ tail) = some tail from by
      intro tail
      rfl) suffix10033
  | decide +kernel

theorem ok_root_3_4_6_b25_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_6.r.r T2_3.r.l T3_3.l.l T4_4.l.l T5_6.r.l suffix10033 = some suffix10034 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_6.r.r T2_3.r.l T3_3.l.l T4_4.l.l T5_6.r.l ([7515119871495614] ++ tail) = some tail from by
      intro tail
      rfl) suffix10034
  | decide +kernel

theorem ok_root_3_4_6_b25_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_6.r.r T2_3.r.l T3_3.l.l T4_4.l.l T5_6.r.r suffix10034 = some suffix10067 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_6.r.r T2_3.r.l T3_3.l.l T4_4.l.l T5_6.r.r ([0, 859, 263, 859, 263, 859, 859, 859, 859, 859, 263, 859, 263, 859, 859, 859, 859, 859, 263, 859, 859, 520574083804073126, 859, 859, 859, 859, 263, 859, 859, 859, 751, 859, 859] ++ tail) = some tail from by
      intro tail
      rfl) suffix10067
  | decide +kernel

theorem ok_root_3_4_6_b25_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_6.r.r T2_3.r.l T3_3.l.l T4_4.l.r T5_6.r.l suffix10067 = some suffix10068 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_6.r.r T2_3.r.l T3_3.l.l T4_4.l.r T5_6.r.l ([7734610119453910] ++ tail) = some tail from by
      intro tail
      rfl) suffix10068
  | decide +kernel

theorem ok_root_3_4_6_b25_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_6.r.r T2_3.r.l T3_3.l.l T4_4.l.r T5_6.r.r suffix10068 = some suffix10069 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_6.r.r T2_3.r.l T3_3.l.l T4_4.l.r T5_6.r.r ([7848916106808366] ++ tail) = some tail from by
      intro tail
      rfl) suffix10069
  | decide +kernel

theorem ok_root_3_4_6_b25_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_6.r.r T2_3.r.l T3_3.l.r T4_4.l.l T5_6.r.l suffix10069 = some suffix10070 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_6.r.r T2_3.r.l T3_3.l.r T4_4.l.l T5_6.r.l ([7286794553200294] ++ tail) = some tail from by
      intro tail
      rfl) suffix10070
  | decide +kernel

theorem ok_root_3_4_6_b25_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_6.r.r T2_3.r.l T3_3.l.r T4_4.l.l T5_6.r.r suffix10070 = some suffix10071 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_6.r.r T2_3.r.l T3_3.l.r T4_4.l.l T5_6.r.r ([556198440932494806] ++ tail) = some tail from by
      intro tail
      rfl) suffix10071
  | decide +kernel

theorem ok_root_3_4_6_b25_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_6.r.r T2_3.r.l T3_3.l.r T4_4.l.r T5_6.r.l suffix10071 = some suffix10072 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_6.r.r T2_3.r.l T3_3.l.r T4_4.l.r T5_6.r.l ([7576597832346998] ++ tail) = some tail from by
      intro tail
      rfl) suffix10072
  | decide +kernel

theorem ok_root_3_4_6_b25_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_6.r.r T2_3.r.l T3_3.l.r T4_4.l.r T5_6.r.r suffix10072 = some suffix10073 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_6.r.r T2_3.r.l T3_3.l.r T4_4.l.r T5_6.r.r ([7515217935019358] ++ tail) = some tail from by
      intro tail
      rfl) suffix10073
  | decide +kernel

theorem ok_root_3_4_6_b25_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_6.r.r T2_3.r.r T3_3.l.l T4_4.l.l T5_6.r.l suffix10073 = some suffix10106 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_6.r.r T2_3.r.r T3_3.l.l T4_4.l.l T5_6.r.l ([0, 7453333062741734, 751, 859, 859, 7304031191527238, 751, 7479721199406734, 859, 7444391267651462, 751, 7628877318287038, 859, 7259947974004718, 751, 7470805140606742, 859, 7567673414020646, 751, 7699408743312798, 859, 7418380128546438, 751, 7567690489171446, 859, 7576298035220126, 751, 7725616935505406, 859, 7391863314730766, 751, 7567553339371102, 859] ++ tail) = some tail from by
      intro tail
      rfl) suffix10106
  | decide +kernel

theorem ok_root_3_4_6_b25_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_6.r.r T2_3.r.r T3_3.l.l T4_4.l.l T5_6.r.r suffix10106 = some suffix10139 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_6.r.r T2_3.r.r T3_3.l.l T4_4.l.l T5_6.r.r ([0, 751, 263, 859, 859, 751, 751, 859, 859, 751, 751, 751, 751, 751, 751, 751, 751, 751, 219, 859, 859, 751, 751, 859, 751, 219, 219, 751, 751, 751, 751, 751, 751] ++ tail) = some tail from by
      intro tail
      rfl) suffix10139
  | decide +kernel

theorem ok_root_3_4_6_b25_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_6.r.r T2_3.r.r T3_3.l.l T4_4.l.r T5_6.r.l suffix10139 = some suffix10140 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_6.r.r T2_3.r.r T3_3.l.l T4_4.l.r T5_6.r.l ([7769502852836750] ++ tail) = some tail from by
      intro tail
      rfl) suffix10140
  | decide +kernel

theorem ok_root_3_4_6_b25_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_6.r.r T2_3.r.r T3_3.l.l T4_4.l.r T5_6.r.r suffix10140 = some suffix10173 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_6.r.r T2_3.r.r T3_3.l.l T4_4.l.r T5_6.r.r ([0, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859] ++ tail) = some tail from by
      intro tail
      rfl) suffix10173
  | decide +kernel

theorem ok_root_3_4_6_b25_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_6.r.r T2_3.r.r T3_3.l.r T4_4.l.l T5_6.r.l suffix10173 = some suffix10174 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_6.r.r T2_3.r.r T3_3.l.r T4_4.l.l T5_6.r.l ([7145937316884446] ++ tail) = some tail from by
      intro tail
      rfl) suffix10174
  | decide +kernel

theorem ok_root_3_4_6_b25_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_6.r.r T2_3.r.r T3_3.l.r T4_4.l.l T5_6.r.r suffix10174 = some suffix10207 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_6.r.r T2_3.r.r T3_3.l.r T4_4.l.l T5_6.r.r ([0, 751, 751, 859, 859, 573799672655294462, 751, 141955262316408830, 859, 751, 751, 751, 751, 751, 751, 385026248354000894, 751, 751, 751, 859, 751, 751, 751, 160136803371020014, 859, 751, 751, 751, 751, 751, 751, 751, 751] ++ tail) = some tail from by
      intro tail
      rfl) suffix10207
  | decide +kernel

theorem ok_root_3_4_6_b25_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_6.r.r T2_3.r.r T3_3.l.r T4_4.l.r T5_6.r.l suffix10207 = some suffix10208 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_6.r.r T2_3.r.r T3_3.l.r T4_4.l.r T5_6.r.l ([7523632714673742] ++ tail) = some tail from by
      intro tail
      rfl) suffix10208
  | decide +kernel

theorem ok_root_3_4_6_b25_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_6.r.r T2_3.r.r T3_3.l.r T4_4.l.r T5_6.r.r suffix10208 = some suffix10241 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_6.r.r T2_3.r.r T3_3.l.r T4_4.l.r T5_6.r.r ([0, 859, 859, 859, 859, 7251498780127014, 859, 7515025298361918, 859, 859, 859, 859, 859, 7172231257567214, 859, 7462137402093270, 859, 859, 859, 859, 859, 7383474183286358, 859, 7611824978005398, 859, 859, 859, 859, 859, 859, 859, 859, 859] ++ tail) = some tail from by
      intro tail
      rfl) suffix10241
  | decide +kernel

theorem ok_root_3_4_6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_3.l.v).add T4_4.l.v).add T5_6.r.v) T1_6.r T2_3.r T3_3.l T4_4.l T5_6.r suffix9867 = some suffix10241 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_3.r T3_3.l T4_4.l T5_6.r suffix9868 = some suffix10241
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10033)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9932)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9928)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9902)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9869)
            · exact ok_root_3_4_6_b25_b0
            · exact ok_root_3_4_6_b25_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9903)
            · exact ok_root_3_4_6_b25_b2
            · exact ok_root_3_4_6_b25_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9930)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9929)
            · exact ok_root_3_4_6_b25_b4
            · exact ok_root_3_4_6_b25_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9931)
            · exact ok_root_3_4_6_b25_b6
            · exact ok_root_3_4_6_b25_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9999)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9966)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9933)
            · exact ok_root_3_4_6_b25_b8
            · exact ok_root_3_4_6_b25_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9967)
            · exact ok_root_3_4_6_b25_b10
            · exact ok_root_3_4_6_b25_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10031)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10000)
            · exact ok_root_3_4_6_b25_b12
            · exact ok_root_3_4_6_b25_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10032)
            · exact ok_root_3_4_6_b25_b14
            · exact ok_root_3_4_6_b25_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10073)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10069)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10067)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10034)
            · exact ok_root_3_4_6_b25_b16
            · exact ok_root_3_4_6_b25_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10068)
            · exact ok_root_3_4_6_b25_b18
            · exact ok_root_3_4_6_b25_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10071)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10070)
            · exact ok_root_3_4_6_b25_b20
            · exact ok_root_3_4_6_b25_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10072)
            · exact ok_root_3_4_6_b25_b22
            · exact ok_root_3_4_6_b25_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10173)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10139)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10106)
            · exact ok_root_3_4_6_b25_b24
            · exact ok_root_3_4_6_b25_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10140)
            · exact ok_root_3_4_6_b25_b26
            · exact ok_root_3_4_6_b25_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10207)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10174)
            · exact ok_root_3_4_6_b25_b28
            · exact ok_root_3_4_6_b25_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10208)
            · exact ok_root_3_4_6_b25_b30
            · exact ok_root_3_4_6_b25_b31

theorem ok_root_3_4_6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_3.l.v).add T4_4.r.v).add T5_6.l.v) T1_6.r T2_3.r T3_3.l T4_4.r T5_6.l suffix10241 = some suffix10242 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_3.l.v).add T4_4.r.v).add T5_6.l.v) T1_6.r T2_3.r T3_3.l T4_4.r T5_6.l ([7602342801452270] ++ tail) = some tail from by
      intro tail
      rfl) suffix10242
  | decide +kernel

theorem ok_root_3_4_6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_3.l.v).add T4_4.r.v).add T5_6.r.v) T1_6.r T2_3.r T3_3.l T4_4.r T5_6.r suffix10242 = some suffix10254 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_3.l.v).add T4_4.r.v).add T5_6.r.v) T1_6.r T2_3.r T3_3.l T4_4.r T5_6.r ([0, 21, 21, 7966694003625334, 7646220220599854, 21, 21, 21, 8195366191631406, 7716794779561318, 7822193092734254, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix10254
  | decide +kernel

theorem ok_root_3_4_6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_3.r.v).add T4_4.l.v).add T5_6.l.v) T1_6.r T2_3.r T3_3.r T4_4.l T5_6.l suffix10254 = some suffix10255 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_3.r.v).add T4_4.l.v).add T5_6.l.v) T1_6.r T2_3.r T3_3.r T4_4.l T5_6.l ([115320099814191102] ++ tail) = some tail from by
      intro tail
      rfl) suffix10255
  | decide +kernel

theorem ok_root_3_4_6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_3.r.v).add T4_4.l.v).add T5_6.r.v) T1_6.r T2_3.r T3_3.r T4_4.l T5_6.r suffix10255 = some suffix10267 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_3.r.v).add T4_4.l.v).add T5_6.r.v) T1_6.r T2_3.r T3_3.r T4_4.l T5_6.r ([0, 6899903748272062, 1, 1172276685724454910, 1, 421002028330430462, 1114301669789199686, 565513108306316550, 339999167837302782, 951706242577862654, 7268944937398070, 105987848567943158] ++ tail) = some tail from by
      intro tail
      rfl) suffix10267
  | decide +kernel

theorem ok_root_3_4_6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_3.r.v).add T4_4.r.v).add T5_6.l.v) T1_6.r T2_3.r T3_3.r T4_4.r T5_6.l suffix10267 = some suffix10267 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_3.r.v).add T4_4.r.v).add T5_6.l.v) T1_6.r T2_3.r T3_3.r T4_4.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10267
  | decide +kernel

theorem ok_root_3_4_6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_3.r.v).add T4_4.r.v).add T5_6.r.v) T1_6.r T2_3.r T3_3.r T4_4.r T5_6.r suffix10267 = some suffix10268 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_3.r.v).add T4_4.r.v).add T5_6.r.v) T1_6.r T2_3.r T3_3.r T4_4.r T5_6.r ([7268270687055462] ++ tail) = some tail from by
      intro tail
      rfl) suffix10268
  | decide +kernel

theorem ok_root_3_4_6 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_3.v).add T3_3.v).add T4_4.v).add T5_6.v) T1_6 T2_3 T3_3 T4_4 T5_6 suffix9815 = some suffix10268 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_6 T2_3 T3_3 T4_4 T5_6 suffix9816 = some suffix10268
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9842)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9822)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9822)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9821)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9817)
            · exact ok_root_3_4_6_b0
            · exact ok_root_3_4_6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9821)
            · exact ok_root_3_4_6_b2
            · exact ok_root_3_4_6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9822)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9822)
            · exact ok_root_3_4_6_b4
            · exact ok_root_3_4_6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9822)
            · exact ok_root_3_4_6_b6
            · exact ok_root_3_4_6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9840)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9839)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9823)
            · exact ok_root_3_4_6_b8
            · exact ok_root_3_4_6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9839)
            · exact ok_root_3_4_6_b10
            · exact ok_root_3_4_6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9841)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9840)
            · exact ok_root_3_4_6_b12
            · exact ok_root_3_4_6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9841)
            · exact ok_root_3_4_6_b14
            · exact ok_root_3_4_6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9859)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9858)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9857)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9843)
            · exact ok_root_3_4_6_b16
            · exact ok_root_3_4_6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9857)
            · exact ok_root_3_4_6_b18
            · exact ok_root_3_4_6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9859)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9858)
            · exact ok_root_3_4_6_b20
            · exact ok_root_3_4_6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9859)
            · exact ok_root_3_4_6_b22
            · exact ok_root_3_4_6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10254)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10241)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9867)
            · exact ok_root_3_4_6_b24
            · exact ok_root_3_4_6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10242)
            · exact ok_root_3_4_6_b26
            · exact ok_root_3_4_6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10267)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10255)
            · exact ok_root_3_4_6_b28
            · exact ok_root_3_4_6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10267)
            · exact ok_root_3_4_6_b30
            · exact ok_root_3_4_6_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay06_03
