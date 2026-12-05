import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell10_04.Part000

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay10_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_1_1_9 : run_root_1_1 T5_9 suffix826 = some suffix900 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_1 T5_9 ([0, 2363022007798864386, 1940126935166230158, 0, 9, 1362712718506810322, 1902977547147664430, 1141552551230438966, 1812588370670313470, 1749142589695643614, 5, 1051920363853716734, 1570009915324375014, 0, 59, 59, 59, 59, 1060241467559624342, 59, 1343502050831081342, 1640774457994801150, 59, 1991646030056542206, 916504511928024374, 59, 1199747502975696454, 819, 59, 1467, 0, 9, 0, 9, 59, 819, 59, 9, 819, 819, 59, 1467, 59, 9, 0, 1804522698487896434, 5, 1687507534346198018, 0, 59, 59, 5, 59, 5, 59, 59, 59, 59, 59, 59, 2028902140344278518, 5, 0, 0, 59, 819, 59, 59, 59, 59, 59, 59, 4591692503777228666, 4611265495017137758] ++ tail) = some tail from by
      intro tail
      rfl) suffix900
  | decide +kernel

theorem ok_root_1_1_10 : run_root_1_1 T5_10 suffix900 = some suffix900 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_1 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix900
  | decide +kernel

theorem ok_root_1_1_11 : run_root_1_1 T5_11 suffix900 = some suffix900 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_1 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix900
  | decide +kernel

theorem ok_root_1_1 : run_root_1 T4_1 suffix50 = some suffix900 := by
  have h12 : allH [] run_root_1_1 suffix900 = some suffix900 := rfl
  have h11 := prepend (f := run_root_1_1) ok_root_1_1_11 h12
  have h10 := prepend (f := run_root_1_1) ok_root_1_1_10 h11
  have h9 := prepend (f := run_root_1_1) ok_root_1_1_9 h10
  have h8 := prepend (f := run_root_1_1) ok_root_1_1_8 h9
  have h7 := prepend (f := run_root_1_1) ok_root_1_1_7 h8
  have h6 := prepend (f := run_root_1_1) ok_root_1_1_6 h7
  have h5 := prepend (f := run_root_1_1) ok_root_1_1_5 h6
  have h4 := prepend (f := run_root_1_1) ok_root_1_1_4 h5
  have h3 := prepend (f := run_root_1_1) ok_root_1_1_3 h4
  have h2 := prepend (f := run_root_1_1) ok_root_1_1_2 h3
  have h1 := prepend (f := run_root_1_1) ok_root_1_1_1 h2
  have h0 := prepend (f := run_root_1_1) ok_root_1_1_0 h1
  exact h0

noncomputable def run_root_1_2 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_4.v).add T3_1.v).add T4_2.v).add v.v) T1_10 T2_4 T3_1 T4_2 v

theorem ok_root_1_2_0 : run_root_1_2 T5_0 suffix900 = some suffix900 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_2 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix900
  | decide +kernel

theorem ok_root_1_2_1 : run_root_1_2 T5_1 suffix900 = some suffix900 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_2 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix900
  | decide +kernel

theorem ok_root_1_2_2 : run_root_1_2 T5_2 suffix900 = some suffix900 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_2 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix900
  | decide +kernel

theorem ok_root_1_2_3 : run_root_1_2 T5_3 suffix900 = some suffix900 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_2 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix900
  | decide +kernel

theorem ok_root_1_2_4 : run_root_1_2 T5_4 suffix900 = some suffix900 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_2 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix900
  | decide +kernel

theorem ok_root_1_2_5 : run_root_1_2 T5_5 suffix900 = some suffix901 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_2 T5_5 ([900407670743554130] ++ tail) = some tail from by
      intro tail
      rfl) suffix901
  | decide +kernel

theorem ok_root_1_2_6 : run_root_1_2 T5_6 suffix901 = some suffix902 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_2 T5_6 ([8996034633225038] ++ tail) = some tail from by
      intro tail
      rfl) suffix902
  | decide +kernel

theorem ok_root_1_2_7 : run_root_1_2 T5_7 suffix902 = some suffix908 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_2 T5_7 ([0, 999332827509891078, 1877032647291846662, 8531761610736422, 1134386858909335558, 1453623506014715910] ++ tail) = some tail from by
      intro tail
      rfl) suffix908
  | decide +kernel

theorem ok_root_1_2_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.l.v).add T3_1.l.v).add T4_2.l.v).add T5_8.l.v) T1_10.l T2_4.l T3_1.l T4_2.l T5_8.l suffix909 = some suffix910 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.l.v).add T3_1.l.v).add T4_2.l.v).add T5_8.l.v) T1_10.l T2_4.l T3_1.l T4_2.l T5_8.l ([1927030129349537798] ++ tail) = some tail from by
      intro tail
      rfl) suffix910
  | decide +kernel

theorem ok_root_1_2_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.l.v).add T3_1.l.v).add T4_2.l.v).add T5_8.r.v) T1_10.l T2_4.l T3_1.l T4_2.l T5_8.r suffix910 = some suffix927 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.l.v).add T3_1.l.v).add T4_2.l.v).add T5_8.r.v) T1_10.l T2_4.l T3_1.l T4_2.l T5_8.r ([0, 1106280218782152754, 1407590384913971682, 13, 13, 1534078202456286978, 1893812018261330258, 1614967073997874618, 1965640914031986722, 1115718427123144162, 1371992596989589482, 1192138883342390418, 13, 1525647148057514870, 1822317374935561826, 1642560418546467302, 1930166271598691562] ++ tail) = some tail from by
      intro tail
      rfl) suffix927
  | decide +kernel

theorem ok_root_1_2_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.l.v).add T3_1.l.v).add T4_2.r.v).add T5_8.l.v) T1_10.l T2_4.l T3_1.l T4_2.r T5_8.l suffix927 = some suffix928 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.l.v).add T3_1.l.v).add T4_2.r.v).add T5_8.l.v) T1_10.l T2_4.l T3_1.l T4_2.r T5_8.l ([1705681009898561542] ++ tail) = some tail from by
      intro tail
      rfl) suffix928
  | decide +kernel

theorem ok_root_1_2_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.l.v).add T3_1.l.v).add T4_2.r.v).add T5_8.r.v) T1_10.l T2_4.l T3_1.l T4_2.r T5_8.r suffix928 = some suffix929 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.l.v).add T3_1.l.v).add T4_2.r.v).add T5_8.r.v) T1_10.l T2_4.l T3_1.l T4_2.r T5_8.r ([2146330257318240846] ++ tail) = some tail from by
      intro tail
      rfl) suffix929
  | decide +kernel

theorem ok_root_1_2_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.l.v).add T3_1.r.v).add T4_2.l.v).add T5_8.l.v) T1_10.l T2_4.l T3_1.r T4_2.l T5_8.l suffix929 = some suffix930 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.l.v).add T3_1.r.v).add T4_2.l.v).add T5_8.l.v) T1_10.l T2_4.l T3_1.r T4_2.l T5_8.l ([2138268251407482886] ++ tail) = some tail from by
      intro tail
      rfl) suffix930
  | decide +kernel

theorem ok_root_1_2_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.l.v).add T3_1.r.v).add T4_2.l.v).add T5_8.r.v) T1_10.l T2_4.l T3_1.r T4_2.l T5_8.r suffix930 = some suffix931 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.l.v).add T3_1.r.v).add T4_2.l.v).add T5_8.r.v) T1_10.l T2_4.l T3_1.r T4_2.l T5_8.r ([2633325946322731590] ++ tail) = some tail from by
      intro tail
      rfl) suffix931
  | decide +kernel

theorem ok_root_1_2_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.l.v).add T3_1.r.v).add T4_2.r.v).add T5_8.l.v) T1_10.l T2_4.l T3_1.r T4_2.r T5_8.l suffix931 = some suffix932 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.l.v).add T3_1.r.v).add T4_2.r.v).add T5_8.l.v) T1_10.l T2_4.l T3_1.r T4_2.r T5_8.l ([2263889353692839942] ++ tail) = some tail from by
      intro tail
      rfl) suffix932
  | decide +kernel

theorem ok_root_1_2_8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.l.v).add T3_1.r.v).add T4_2.r.v).add T5_8.r.v) T1_10.l T2_4.l T3_1.r T4_2.r T5_8.r suffix932 = some suffix933 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.l.v).add T3_1.r.v).add T4_2.r.v).add T5_8.r.v) T1_10.l T2_4.l T3_1.r T4_2.r T5_8.r ([2677807789441056774] ++ tail) = some tail from by
      intro tail
      rfl) suffix933
  | decide +kernel

theorem ok_root_1_2_8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.r.v).add T3_1.l.v).add T4_2.l.v).add T5_8.l.v) T1_10.l T2_4.r T3_1.l T4_2.l T5_8.l suffix933 = some suffix934 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.r.v).add T3_1.l.v).add T4_2.l.v).add T5_8.l.v) T1_10.l T2_4.r T3_1.l T4_2.l T5_8.l ([1922174506388348934] ++ tail) = some tail from by
      intro tail
      rfl) suffix934
  | decide +kernel

theorem ok_root_1_2_8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.r.v).add T3_1.l.v).add T4_2.l.v).add T5_8.r.v) T1_10.l T2_4.r T3_1.l T4_2.l T5_8.r suffix934 = some suffix935 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.r.v).add T3_1.l.v).add T4_2.l.v).add T5_8.r.v) T1_10.l T2_4.r T3_1.l T4_2.l T5_8.r ([2102310210424885574] ++ tail) = some tail from by
      intro tail
      rfl) suffix935
  | decide +kernel

theorem ok_root_1_2_8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.r.v).add T3_1.l.v).add T4_2.r.v).add T5_8.l.v) T1_10.l T2_4.r T3_1.l T4_2.r T5_8.l suffix935 = some suffix935 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.r.v).add T3_1.l.v).add T4_2.r.v).add T5_8.l.v) T1_10.l T2_4.r T3_1.l T4_2.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix935
  | decide +kernel

theorem ok_root_1_2_8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.r.v).add T3_1.l.v).add T4_2.r.v).add T5_8.r.v) T1_10.l T2_4.r T3_1.l T4_2.r T5_8.r suffix935 = some suffix936 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.r.v).add T3_1.l.v).add T4_2.r.v).add T5_8.r.v) T1_10.l T2_4.r T3_1.l T4_2.r T5_8.r ([2362810422523600902] ++ tail) = some tail from by
      intro tail
      rfl) suffix936
  | decide +kernel

theorem ok_root_1_2_8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.r.v).add T3_1.r.v).add T4_2.l.v).add T5_8.l.v) T1_10.l T2_4.r T3_1.r T4_2.l T5_8.l suffix936 = some suffix936 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.r.v).add T3_1.r.v).add T4_2.l.v).add T5_8.l.v) T1_10.l T2_4.r T3_1.r T4_2.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix936
  | decide +kernel

theorem ok_root_1_2_8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.r.v).add T3_1.r.v).add T4_2.l.v).add T5_8.r.v) T1_10.l T2_4.r T3_1.r T4_2.l T5_8.r suffix936 = some suffix937 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.r.v).add T3_1.r.v).add T4_2.l.v).add T5_8.r.v) T1_10.l T2_4.r T3_1.r T4_2.l T5_8.r ([2660425997565599750] ++ tail) = some tail from by
      intro tail
      rfl) suffix937
  | decide +kernel

theorem ok_root_1_2_8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.r.v).add T3_1.r.v).add T4_2.r.v).add T5_8.l.v) T1_10.l T2_4.r T3_1.r T4_2.r T5_8.l suffix937 = some suffix937 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.r.v).add T3_1.r.v).add T4_2.r.v).add T5_8.l.v) T1_10.l T2_4.r T3_1.r T4_2.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix937
  | decide +kernel

theorem ok_root_1_2_8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.r.v).add T3_1.r.v).add T4_2.r.v).add T5_8.r.v) T1_10.l T2_4.r T3_1.r T4_2.r T5_8.r suffix937 = some suffix938 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.r.v).add T3_1.r.v).add T4_2.r.v).add T5_8.r.v) T1_10.l T2_4.r T3_1.r T4_2.r T5_8.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix938
  | decide +kernel

theorem ok_root_1_2_8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.l.v).add T3_1.l.v).add T4_2.l.v).add T5_8.l.v) T1_10.r T2_4.l T3_1.l T4_2.l T5_8.l suffix938 = some suffix1059 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.l.v).add T3_1.l.v).add T4_2.l.v).add T5_8.l.v) T1_10.r T2_4.l T3_1.l T4_2.l T5_8.l ([0, 224177224911009362, 476119319005951930, 278132459526300994, 539055364596917922, 521581925942567962, 1008806098140221846, 656531585114768102, 944396922986636474, 332756197755728630, 530615513861633250, 611574754071942030, 945324533983821830, 882248128534499654, 1, 1098139349789458438, 7867862929577922, 16752157156710642, 21, 88677809816381418, 8153813228832234, 0, 927, 927, 927, 927, 927, 927, 927, 927, 927, 59, 927, 59, 927, 59, 927, 59, 927, 927, 679, 679, 927, 927, 679, 679, 927, 59, 679, 59, 927, 59, 679, 679, 26062821864629362, 0, 927, 679, 927, 927, 927, 927, 679, 679, 679, 927, 679, 927, 679, 679, 679, 679, 679, 679, 679, 679, 679, 679, 679, 679, 679, 679, 8382486472750250, 62276337146492450, 152207592231081170, 117093331805007902, 0, 59, 59, 8382667259450358, 59, 927, 59, 927, 59, 59, 59, 59, 59, 59, 59, 1107444470578647046, 59, 8268154757526842, 59, 679, 59, 927, 59, 679, 59, 59, 59, 8760642039468542, 59, 819469189982711814, 59, 891394868286197766, 59, 593946903169056774, 440807404449456278] ++ tail) = some tail from by
      intro tail
      rfl) suffix1059
  | decide +kernel

theorem ok_root_1_2_8_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_10.r.l T2_4.l.l T3_1.l.l T4_2.l.l T5_8.r.l suffix1060 = some suffix1061 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_10.r.l T2_4.l.l T3_1.l.l T4_2.l.l T5_8.r.l ([772996254254537034] ++ tail) = some tail from by
      intro tail
      rfl) suffix1061
  | decide +kernel

theorem ok_root_1_2_8_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_10.r.l T2_4.l.l T3_1.l.l T4_2.l.l T5_8.r.r suffix1061 = some suffix1062 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_10.r.l T2_4.l.l T3_1.l.l T4_2.l.l T5_8.r.r ([1132826827237948138] ++ tail) = some tail from by
      intro tail
      rfl) suffix1062
  | decide +kernel

theorem ok_root_1_2_8_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_10.r.l T2_4.l.l T3_1.l.l T4_2.l.r T5_8.r.l suffix1062 = some suffix1063 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_10.r.l T2_4.l.l T3_1.l.l T4_2.l.r T5_8.r.l ([844895518643537994] ++ tail) = some tail from by
      intro tail
      rfl) suffix1063
  | decide +kernel

theorem ok_root_1_2_8_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_10.r.l T2_4.l.l T3_1.l.l T4_2.l.r T5_8.r.r suffix1063 = some suffix1064 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_10.r.l T2_4.l.l T3_1.l.l T4_2.l.r T5_8.r.r ([1209185710797613570] ++ tail) = some tail from by
      intro tail
      rfl) suffix1064
  | decide +kernel

theorem ok_root_1_2_8_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_10.r.l T2_4.l.l T3_1.l.r T4_2.l.l T5_8.r.l suffix1064 = some suffix1065 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_10.r.l T2_4.l.l T3_1.l.r T4_2.l.l T5_8.r.l ([2052453953431315646] ++ tail) = some tail from by
      intro tail
      rfl) suffix1065
  | decide +kernel

theorem ok_root_1_2_8_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_10.r.l T2_4.l.l T3_1.l.r T4_2.l.l T5_8.r.r suffix1065 = some suffix1066 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_10.r.l T2_4.l.l T3_1.l.r T4_2.l.l T5_8.r.r ([2898149832908146622] ++ tail) = some tail from by
      intro tail
      rfl) suffix1066
  | decide +kernel

theorem ok_root_1_2_8_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_10.r.l T2_4.l.l T3_1.l.r T4_2.l.r T5_8.r.l suffix1066 = some suffix1099 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_10.r.l T2_4.l.l T3_1.l.r T4_2.l.r T5_8.r.l ([0, 13, 13, 13, 13, 1069679675473881522, 1316929053778094994, 1078678078677633330, 13, 700912272432437218, 13, 13, 13, 962156235032868498, 1200345637461289194, 989151444551697922, 1218333647733753938, 673477257843391082, 871310185695570858, 13, 13, 927, 1190793079856393254, 943526109399788002, 1199782686971308978, 59, 59, 592764308732885010, 13, 927, 59, 844965887706490586, 1902819217588982494] ++ tail) = some tail from by
      intro tail
      rfl) suffix1099
  | decide +kernel

theorem ok_root_1_2_8_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_10.r.l T2_4.l.l T3_1.l.r T4_2.l.r T5_8.r.r suffix1099 = some suffix1100 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_10.r.l T2_4.l.l T3_1.l.r T4_2.l.r T5_8.r.r ([2483273395914098186] ++ tail) = some tail from by
      intro tail
      rfl) suffix1100
  | decide +kernel

theorem ok_root_1_2_8_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_10.r.l T2_4.l.r T3_1.l.l T4_2.l.l T5_8.r.l suffix1100 = some suffix1101 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_10.r.l T2_4.l.r T3_1.l.l T4_2.l.l T5_8.r.l ([791450457934894842] ++ tail) = some tail from by
      intro tail
      rfl) suffix1101
  | decide +kernel

theorem ok_root_1_2_8_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_10.r.l T2_4.l.r T3_1.l.l T4_2.l.l T5_8.r.r suffix1101 = some suffix1102 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_10.r.l T2_4.l.r T3_1.l.l T4_2.l.l T5_8.r.r ([1097237835389802754] ++ tail) = some tail from by
      intro tail
      rfl) suffix1102
  | decide +kernel

theorem ok_root_1_2_8_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_10.r.l T2_4.l.r T3_1.l.l T4_2.l.r T5_8.r.l suffix1102 = some suffix1103 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_10.r.l T2_4.l.r T3_1.l.l T4_2.l.r T5_8.r.l ([872365717680108978] ++ tail) = some tail from by
      intro tail
      rfl) suffix1103
  | decide +kernel

theorem ok_root_1_2_8_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_10.r.l T2_4.l.r T3_1.l.l T4_2.l.r T5_8.r.r suffix1103 = some suffix1104 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_10.r.l T2_4.l.r T3_1.l.l T4_2.l.r T5_8.r.r ([1182603918204270562] ++ tail) = some tail from by
      intro tail
      rfl) suffix1104
  | decide +kernel

theorem ok_root_1_2_8_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_10.r.l T2_4.l.r T3_1.l.r T4_2.l.l T5_8.r.l suffix1104 = some suffix1137 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_10.r.l T2_4.l.r T3_1.l.r T4_2.l.l T5_8.r.l ([0, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59] ++ tail) = some tail from by
      intro tail
      rfl) suffix1137
  | decide +kernel

theorem ok_root_1_2_8_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_10.r.l T2_4.l.r T3_1.l.r T4_2.l.l T5_8.r.r suffix1137 = some suffix1169 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_10.r.l T2_4.l.r T3_1.l.r T4_2.l.l T5_8.r.r ([0, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59] ++ tail) = some tail from by
      intro tail
      rfl) suffix1169
  | decide +kernel

theorem ok_root_1_2_8_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_10.r.l T2_4.l.r T3_1.l.r T4_2.l.r T5_8.r.l suffix1169 = some suffix1170 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_10.r.l T2_4.l.r T3_1.l.r T4_2.l.r T5_8.r.l ([2169490366051299334] ++ tail) = some tail from by
      intro tail
      rfl) suffix1170
  | decide +kernel

theorem ok_root_1_2_8_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_10.r.l T2_4.l.r T3_1.l.r T4_2.l.r T5_8.r.r suffix1170 = some suffix1203 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_10.r.l T2_4.l.r T3_1.l.r T4_2.l.r T5_8.r.r ([0, 59, 13, 13, 13, 59, 1614096260612147938, 1353476821069457314, 13, 59, 59, 13, 13, 59, 59, 1183070111721665526, 1461580804446476090, 59, 59, 59, 13, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59] ++ tail) = some tail from by
      intro tail
      rfl) suffix1203
  | decide +kernel

theorem ok_root_1_2_8_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_10.r.r T2_4.l.l T3_1.l.l T4_2.l.l T5_8.r.l suffix1203 = some suffix1204 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_10.r.r T2_4.l.l T3_1.l.l T4_2.l.l T5_8.r.l ([367654695747697266] ++ tail) = some tail from by
      intro tail
      rfl) suffix1204
  | decide +kernel

theorem ok_root_1_2_8_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_10.r.r T2_4.l.l T3_1.l.l T4_2.l.l T5_8.r.r suffix1204 = some suffix1205 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_10.r.r T2_4.l.l T3_1.l.l T4_2.l.l T5_8.r.r ([781519668166532082] ++ tail) = some tail from by
      intro tail
      rfl) suffix1205
  | decide +kernel

theorem ok_root_1_2_8_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_10.r.r T2_4.l.l T3_1.l.l T4_2.l.r T5_8.r.l suffix1205 = some suffix1206 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_10.r.r T2_4.l.l T3_1.l.l T4_2.l.r T5_8.r.l ([457559562553166186] ++ tail) = some tail from by
      intro tail
      rfl) suffix1206
  | decide +kernel

theorem ok_root_1_2_8_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_10.r.r T2_4.l.l T3_1.l.l T4_2.l.r T5_8.r.r suffix1206 = some suffix1207 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_10.r.r T2_4.l.l T3_1.l.l T4_2.l.r T5_8.r.r ([871362962320870154] ++ tail) = some tail from by
      intro tail
      rfl) suffix1207
  | decide +kernel

theorem ok_root_1_2_8_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_10.r.r T2_4.l.l T3_1.l.r T4_2.l.l T5_8.r.l suffix1207 = some suffix1240 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_10.r.r T2_4.l.l T3_1.l.r T4_2.l.l T5_8.r.l ([0, 59, 59, 927, 59, 927, 59, 927, 927, 59, 59, 59, 59, 59, 59, 59, 59, 927, 59, 679, 927, 927, 927, 679, 927, 59, 59, 59, 59, 59, 59, 59, 59] ++ tail) = some tail from by
      intro tail
      rfl) suffix1240
  | decide +kernel

theorem ok_root_1_2_8_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_10.r.r T2_4.l.l T3_1.l.r T4_2.l.l T5_8.r.r suffix1240 = some suffix1273 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_10.r.r T2_4.l.l T3_1.l.r T4_2.l.l T5_8.r.r ([0, 59, 1208464430620274406, 979088713211473278, 1226408460385668782, 1316489248623611710, 9, 1334450870625382094, 1712326499603427326, 59, 59, 59, 59, 59, 59, 59, 59, 835035097853763054, 1086884832951168782, 852996719805210038, 1113836061971312350, 1158872057859280790, 1613405474451378174, 1181328483387019054, 1595285617289801726, 59, 59, 59, 59, 59, 59, 59, 59] ++ tail) = some tail from by
      intro tail
      rfl) suffix1273
  | decide +kernel

theorem ok_root_1_2_8_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_10.r.r T2_4.l.l T3_1.l.r T4_2.l.r T5_8.r.l suffix1273 = some suffix1306 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_10.r.r T2_4.l.l T3_1.l.r T4_2.l.r T5_8.r.l ([0, 927, 754216595425864706, 547350080048351866, 763197406410017714, 927, 927, 927, 1069160705633438766, 59, 59, 679, 664452466545179146, 59, 59, 679, 1375748527718867826, 679, 679, 679, 679, 679, 679, 679, 679, 59, 59, 679, 679, 59, 59, 679, 679] ++ tail) = some tail from by
      intro tail
      rfl) suffix1306
  | decide +kernel

theorem ok_root_1_2_8_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_10.r.r T2_4.l.l T3_1.l.r T4_2.l.r T5_8.r.r suffix1306 = some suffix1339 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_10.r.r T2_4.l.l T3_1.l.r T4_2.l.r T5_8.r.r ([0, 988043135908171070, 1244370082345496190, 13, 13, 1352412492627152486, 1703205045595189246, 1370400502899600886, 1703134711227600822, 59, 59, 898252618723240842, 13, 59, 59, 1879738269427442966, 1586384168971447830, 870967137849666942, 1131788887821340334, 879930356647775542, 1149750509772779126, 1208297304635141830, 1595162557853347838, 1226276518806179414, 1577033904573599742, 59, 59, 679, 1041945594032147782, 59, 59, 59, 1460256991184694926] ++ tail) = some tail from by
      intro tail
      rfl) suffix1339
  | decide +kernel

theorem ok_root_1_2_8_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_10.r.r T2_4.l.r T3_1.l.l T4_2.l.l T5_8.r.l suffix1339 = some suffix1340 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_10.r.r T2_4.l.r T3_1.l.l T4_2.l.l T5_8.r.l ([368120889197623338] ++ tail) = some tail from by
      intro tail
      rfl) suffix1340
  | decide +kernel

theorem ok_root_1_2_8_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_10.r.r T2_4.l.r T3_1.l.l T4_2.l.l T5_8.r.r suffix1340 = some suffix1341 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_10.r.r T2_4.l.r T3_1.l.l T4_2.l.l T5_8.r.r ([736923477038471722] ++ tail) = some tail from by
      intro tail
      rfl) suffix1341
  | decide +kernel

theorem ok_root_1_2_8_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_10.r.r T2_4.l.r T3_1.l.l T4_2.l.r T5_8.r.l suffix1341 = some suffix1342 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_10.r.r T2_4.l.r T3_1.l.l T4_2.l.r T5_8.r.l ([467024159164880610] ++ tail) = some tail from by
      intro tail
      rfl) suffix1342
  | decide +kernel

theorem ok_root_1_2_8_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_10.r.r T2_4.l.r T3_1.l.l T4_2.l.r T5_8.r.r suffix1342 = some suffix1343 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_10.r.r T2_4.l.r T3_1.l.l T4_2.l.r T5_8.r.r ([844781169702353154] ++ tail) = some tail from by
      intro tail
      rfl) suffix1343
  | decide +kernel

theorem ok_root_1_2_8_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_10.r.r T2_4.l.r T3_1.l.r T4_2.l.l T5_8.r.l suffix1343 = some suffix1376 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_10.r.r T2_4.l.r T3_1.l.r T4_2.l.l T5_8.r.l ([0, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59] ++ tail) = some tail from by
      intro tail
      rfl) suffix1376
  | decide +kernel

theorem ok_root_1_2_8_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_10.r.r T2_4.l.r T3_1.l.r T4_2.l.l T5_8.r.r suffix1376 = some suffix1409 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_10.r.r T2_4.l.r T3_1.l.r T4_2.l.l T5_8.r.r ([0, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59] ++ tail) = some tail from by
      intro tail
      rfl) suffix1409
  | decide +kernel

theorem ok_root_1_2_8_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_10.r.r T2_4.l.r T3_1.l.r T4_2.l.r T5_8.r.l suffix1409 = some suffix1442 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_10.r.r T2_4.l.r T3_1.l.r T4_2.l.r T5_8.r.l ([0, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59] ++ tail) = some tail from by
      intro tail
      rfl) suffix1442
  | decide +kernel

theorem ok_root_1_2_8_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_10.r.r T2_4.l.r T3_1.l.r T4_2.l.r T5_8.r.r suffix1442 = some suffix1475 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_10.r.r T2_4.l.r T3_1.l.r T4_2.l.r T5_8.r.r ([0, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59] ++ tail) = some tail from by
      intro tail
      rfl) suffix1475
  | decide +kernel

theorem ok_root_1_2_8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.l.v).add T3_1.l.v).add T4_2.l.v).add T5_8.r.v) T1_10.r T2_4.l T3_1.l T4_2.l T5_8.r suffix1059 = some suffix1475 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_4.l T3_1.l T4_2.l T5_8.r suffix1060 = some suffix1475
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1203)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1100)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1064)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1062)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1061)
            · exact ok_root_1_2_8_b17_b0
            · exact ok_root_1_2_8_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1063)
            · exact ok_root_1_2_8_b17_b2
            · exact ok_root_1_2_8_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1066)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1065)
            · exact ok_root_1_2_8_b17_b4
            · exact ok_root_1_2_8_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1099)
            · exact ok_root_1_2_8_b17_b6
            · exact ok_root_1_2_8_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1104)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1102)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1101)
            · exact ok_root_1_2_8_b17_b8
            · exact ok_root_1_2_8_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1103)
            · exact ok_root_1_2_8_b17_b10
            · exact ok_root_1_2_8_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1169)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1137)
            · exact ok_root_1_2_8_b17_b12
            · exact ok_root_1_2_8_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1170)
            · exact ok_root_1_2_8_b17_b14
            · exact ok_root_1_2_8_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1339)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1207)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1205)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1204)
            · exact ok_root_1_2_8_b17_b16
            · exact ok_root_1_2_8_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1206)
            · exact ok_root_1_2_8_b17_b18
            · exact ok_root_1_2_8_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1273)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1240)
            · exact ok_root_1_2_8_b17_b20
            · exact ok_root_1_2_8_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1306)
            · exact ok_root_1_2_8_b17_b22
            · exact ok_root_1_2_8_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1343)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1341)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1340)
            · exact ok_root_1_2_8_b17_b24
            · exact ok_root_1_2_8_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1342)
            · exact ok_root_1_2_8_b17_b26
            · exact ok_root_1_2_8_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1409)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1376)
            · exact ok_root_1_2_8_b17_b28
            · exact ok_root_1_2_8_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1442)
            · exact ok_root_1_2_8_b17_b30
            · exact ok_root_1_2_8_b17_b31

theorem ok_root_1_2_8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.l.v).add T3_1.l.v).add T4_2.r.v).add T5_8.l.v) T1_10.r T2_4.l T3_1.l T4_2.r T5_8.l suffix1475 = some suffix1484 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.l.v).add T3_1.l.v).add T4_2.r.v).add T5_8.l.v) T1_10.r T2_4.l T3_1.l T4_2.r T5_8.l ([0, 602017798475326866, 1043361765638497158, 701541193536971318, 1, 151631447601768162, 538923423177024746, 242156439493297038, 791709762912329734] ++ tail) = some tail from by
      intro tail
      rfl) suffix1484
  | decide +kernel

theorem ok_root_1_2_8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.l.v).add T3_1.l.v).add T4_2.r.v).add T5_8.r.v) T1_10.r T2_4.l T3_1.l T4_2.r T5_8.r suffix1484 = some suffix1565 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.l.v).add T3_1.l.v).add T4_2.r.v).add T5_8.r.v) T1_10.r T2_4.l T3_1.l T4_2.r T5_8.r ([0, 13, 13, 1380595175555605946, 1803247444773685298, 962305768874468450, 13, 1453224516394762590, 1803775211063600290, 1, 1875736048187614014, 520486812067883106, 952269425972988434, 569072031417258878, 1451240996341990934, 1532837953307469874, 556955414257837466, 943675643593336786, 13, 0, 376996147434894786, 574785094763239290, 13, 679, 1443342105139392758, 854034659922871562, 1, 59, 1, 1, 59, 1, 679, 679, 679, 679, 679, 679, 679, 679, 59, 679, 679, 59, 679, 679, 0, 13, 13, 13, 13, 1933829844021138110, 2352330357630149702, 1159654911392434130, 13, 59, 59, 13, 13, 59, 59, 998246605206422502, 1326235321130829658, 679, 943174265879931762, 682422884749023554, 13, 59, 59, 679, 1361578022239980346, 59, 59, 565786691752498938, 13, 59, 59, 679, 1955833271219495594, 1151316215820280102, 1578348939300455530] ++ tail) = some tail from by
      intro tail
      rfl) suffix1565
  | decide +kernel

theorem ok_root_1_2_8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.l.v).add T3_1.r.v).add T4_2.l.v).add T5_8.l.v) T1_10.r T2_4.l T3_1.r T4_2.l T5_8.l suffix1565 = some suffix1700 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.l.v).add T3_1.r.v).add T4_2.l.v).add T5_8.l.v) T1_10.r T2_4.l T3_1.r T4_2.l T5_8.l ([0, 1409063232925958150, 1634129362248753494, 1624787311300526086, 1777800330795548678, 3736775840553684998, 3371588885194911750, 2120217471789989894, 2192363232597786630, 1, 2255075003586396166, 3254793615761448966, 1, 662026866050552650, 0, 927, 927, 927, 927, 927, 927, 927, 927, 927, 819, 927, 927, 927, 819, 927, 927, 927, 927, 927, 927, 927, 927, 927, 927, 927, 819, 927, 679, 927, 819, 927, 927, 945033995998109702, 0, 927, 927, 927, 927, 927, 927, 927, 927, 927, 927, 927, 679, 679, 927, 927, 679, 679, 679, 679, 927, 927, 679, 3282161855823687686, 4051955981351907702, 3745342643068751878, 1949273762220204038, 0, 927, 59, 927, 59, 927, 819, 927, 927, 17, 59, 1, 59, 819, 2876666766206246918, 819, 59, 927, 59, 819, 819, 927, 927, 819, 59, 2057342192289808390, 59, 819, 819, 2921702560775880710, 819, 2021023699043483654, 0, 927, 927, 927, 927, 927, 927, 1, 59, 1, 1, 1, 679, 679, 679, 679, 927, 679, 679, 1, 59, 679, 1, 927, 679, 3227850466178924550, 3574609770036957190, 3353652518951272454] ++ tail) = some tail from by
      intro tail
      rfl) suffix1700
  | decide +kernel

theorem ok_root_1_2_8_b21_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_10.r.l T2_4.l.l T3_1.r.l T4_2.l.l T5_8.r.l suffix1701 = some suffix1702 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_10.r.l T2_4.l.l T3_1.r.l T4_2.l.l T5_8.r.l ([2741551979517498458] ++ tail) = some tail from by
      intro tail
      rfl) suffix1702
  | decide +kernel

theorem ok_root_1_2_8_b21_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_10.r.l T2_4.l.l T3_1.r.l T4_2.l.l T5_8.r.r suffix1702 = some suffix1703 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_10.r.l T2_4.l.l T3_1.r.l T4_2.l.l T5_8.r.r ([2713132004825934274] ++ tail) = some tail from by
      intro tail
      rfl) suffix1703
  | decide +kernel

theorem ok_root_1_2_8_b21_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_10.r.l T2_4.l.l T3_1.r.l T4_2.l.r T5_8.r.l suffix1703 = some suffix1704 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_10.r.l T2_4.l.l T3_1.r.l T4_2.l.r T5_8.r.l ([2308371881996534790] ++ tail) = some tail from by
      intro tail
      rfl) suffix1704
  | decide +kernel

theorem ok_root_1_2_8_b21_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_10.r.l T2_4.l.l T3_1.r.l T4_2.l.r T5_8.r.r suffix1704 = some suffix1705 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_10.r.l T2_4.l.l T3_1.r.l T4_2.l.r T5_8.r.r ([2775857296354879586] ++ tail) = some tail from by
      intro tail
      rfl) suffix1705
  | decide +kernel

theorem ok_root_1_2_8_b21_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_10.r.l T2_4.l.l T3_1.r.r T4_2.l.l T5_8.r.l suffix1705 = some suffix1706 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_10.r.l T2_4.l.l T3_1.r.r T4_2.l.l T5_8.r.l ([3817013826251273490] ++ tail) = some tail from by
      intro tail
      rfl) suffix1706
  | decide +kernel

theorem ok_root_1_2_8_b21_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_10.r.l T2_4.l.l T3_1.r.r T4_2.l.l T5_8.r.r suffix1706 = some suffix1706 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_10.r.l T2_4.l.l T3_1.r.r T4_2.l.l T5_8.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1706
  | decide +kernel

theorem ok_root_1_2_8_b21_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_10.r.l T2_4.l.l T3_1.r.r T4_2.l.r T5_8.r.l suffix1706 = some suffix1707 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_10.r.l T2_4.l.l T3_1.r.r T4_2.l.r T5_8.r.l ([4005954316685472366] ++ tail) = some tail from by
      intro tail
      rfl) suffix1707
  | decide +kernel

theorem ok_root_1_2_8_b21_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_10.r.l T2_4.l.l T3_1.r.r T4_2.l.r T5_8.r.r suffix1707 = some suffix1708 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_10.r.l T2_4.l.l T3_1.r.r T4_2.l.r T5_8.r.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1708
  | decide +kernel

theorem ok_root_1_2_8_b21_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_10.r.l T2_4.l.r T3_1.r.l T4_2.l.l T5_8.r.l suffix1708 = some suffix1731 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_10.r.l T2_4.l.r T3_1.r.l T4_2.l.l T5_8.r.l ([0, 59, 59, 1841179524056129542, 59, 59, 59, 59, 59, 59, 59, 819, 59, 2918282754215596038, 59, 59, 59, 59, 59, 59, 59, 59, 59] ++ tail) = some tail from by
      intro tail
      rfl) suffix1731
  | decide +kernel

theorem ok_root_1_2_8_b21_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_10.r.l T2_4.l.r T3_1.r.l T4_2.l.l T5_8.r.r suffix1731 = some suffix1749 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_10.r.l T2_4.l.r T3_1.r.l T4_2.l.l T5_8.r.r ([0, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59] ++ tail) = some tail from by
      intro tail
      rfl) suffix1749
  | decide +kernel

theorem ok_root_1_2_8_b21_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_10.r.l T2_4.l.r T3_1.r.l T4_2.l.r T5_8.r.l suffix1749 = some suffix1750 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_10.r.l T2_4.l.r T3_1.r.l T4_2.l.r T5_8.r.l ([2899230851234086918] ++ tail) = some tail from by
      intro tail
      rfl) suffix1750
  | decide +kernel

theorem ok_root_1_2_8_b21_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_10.r.l T2_4.l.r T3_1.r.l T4_2.l.r T5_8.r.r suffix1750 = some suffix1751 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_10.r.l T2_4.l.r T3_1.r.l T4_2.l.r T5_8.r.r ([3145909471384412446] ++ tail) = some tail from by
      intro tail
      rfl) suffix1751
  | decide +kernel

theorem ok_root_1_2_8_b21_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_10.r.l T2_4.l.r T3_1.r.r T4_2.l.l T5_8.r.l suffix1751 = some suffix1752 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_10.r.l T2_4.l.r T3_1.r.r T4_2.l.l T5_8.r.l ([3898711381283942406] ++ tail) = some tail from by
      intro tail
      rfl) suffix1752
  | decide +kernel

theorem ok_root_1_2_8_b21_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_10.r.l T2_4.l.r T3_1.r.r T4_2.l.l T5_8.r.r suffix1752 = some suffix1753 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_10.r.l T2_4.l.r T3_1.r.r T4_2.l.l T5_8.r.r ([4609620345349731102] ++ tail) = some tail from by
      intro tail
      rfl) suffix1753
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay10_04
