import MUB6Joint.FirstArithmetic.Parts.Slab00_11.Part003

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab00_11
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_5_2_10 : run_root_5_2 T5_10 suffix3735 = some suffix3735 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_2 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3735
  | decide +kernel

theorem ok_root_5_2_11 : run_root_5_2 T5_11 suffix3735 = some suffix3735 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_2 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3735
  | decide +kernel

theorem ok_root_5_2 : run_root_5 T4_2 suffix1065 = some suffix3735 := by
  have h12 : allH [] run_root_5_2 suffix3735 = some suffix3735 := rfl
  have h11 := prepend (f := run_root_5_2) ok_root_5_2_11 h12
  have h10 := prepend (f := run_root_5_2) ok_root_5_2_10 h11
  have h9 := prepend (f := run_root_5_2) ok_root_5_2_9 h10
  have h8 := prepend (f := run_root_5_2) ok_root_5_2_8 h9
  have h7 := prepend (f := run_root_5_2) ok_root_5_2_7 h8
  have h6 := prepend (f := run_root_5_2) ok_root_5_2_6 h7
  have h5 := prepend (f := run_root_5_2) ok_root_5_2_5 h6
  have h4 := prepend (f := run_root_5_2) ok_root_5_2_4 h5
  have h3 := prepend (f := run_root_5_2) ok_root_5_2_3 h4
  have h2 := prepend (f := run_root_5_2) ok_root_5_2_2 h3
  have h1 := prepend (f := run_root_5_2) ok_root_5_2_1 h2
  have h0 := prepend (f := run_root_5_2) ok_root_5_2_0 h1
  exact h0

theorem ok_root_5_3 : run_root_5 T4_3 suffix3735 = some suffix3742 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_3 ([2426061059390753950, 0, 962207106788096938, 9004382157295286, 8885090029279610, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3742
  | decide +kernel

theorem ok_root_5_4 : run_root_5 T4_4 suffix3742 = some suffix3742 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3742
  | decide +kernel

theorem ok_root_5_5 : run_root_5 T4_5 suffix3742 = some suffix3742 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3742
  | decide +kernel

theorem ok_root_5_6 : run_root_5 T4_6 suffix3742 = some suffix3742 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3742
  | decide +kernel

theorem ok_root_5_7 : run_root_5 T4_7 suffix3742 = some suffix3742 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3742
  | decide +kernel

theorem ok_root_5_8 : run_root_5 T4_8 suffix3742 = some suffix3742 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3742
  | decide +kernel

theorem ok_root_5_9 : run_root_5 T4_9 suffix3742 = some suffix3742 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3742
  | decide +kernel

theorem ok_root_5_10 : run_root_5 T4_10 suffix3742 = some suffix3742 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3742
  | decide +kernel

theorem ok_root_5_11 : run_root_5 T4_11 suffix3742 = some suffix3742 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3742
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix74 = some suffix3742 := by
  have h12 : allH [] run_root_5 suffix3742 = some suffix3742 := rfl
  have h11 := prepend (f := run_root_5) ok_root_5_11 h12
  have h10 := prepend (f := run_root_5) ok_root_5_10 h11
  have h9 := prepend (f := run_root_5) ok_root_5_9 h10
  have h8 := prepend (f := run_root_5) ok_root_5_8 h9
  have h7 := prepend (f := run_root_5) ok_root_5_7 h8
  have h6 := prepend (f := run_root_5) ok_root_5_6 h7
  have h5 := prepend (f := run_root_5) ok_root_5_5 h6
  have h4 := prepend (f := run_root_5) ok_root_5_4 h5
  have h3 := prepend (f := run_root_5) ok_root_5_3 h4
  have h2 := prepend (f := run_root_5) ok_root_5_2 h3
  have h1 := prepend (f := run_root_5) ok_root_5_1 h2
  have h0 := prepend (f := run_root_5) ok_root_5_0 h1
  exact h0

noncomputable def run_root_6 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_0.v).add T2_11.v).add T3_6.v).add v.v) T1_0 T2_11 T3_6 v L5

theorem ok_root_6_0 : run_root_6 T4_0 suffix3742 = some suffix3746 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_0 ([2604751848522022198, 3388527836538556414, 4086974081555181566, 4608653636812682834] ++ tail) = some tail from by
      intro tail
      rfl) suffix3746
  | decide +kernel

theorem ok_root_6_1 : run_root_6 T4_1 suffix3746 = some suffix3794 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_1 ([3881181948105726546, 0, 4608600868434666318, 4610496999942067618, 0, 21, 21, 21, 21, 1, 21, 1, 4608926434329478546, 1, 4609102476284164602, 0, 21, 4607498173179831338, 4608522509721233282, 4607753758722228590, 13, 4608811897558778734, 4404228172690756882, 0, 21, 21, 21, 1, 4609691789514851174, 3416071158613499910, 4034316393608822790, 3291584314977816950, 1, 5, 0, 3961007369831323170, 3127490249074003974, 2451677832200729762, 5, 1228602899752398854, 0, 1, 3572519074630197254, 1, 0, 1, 1, 3626878186579042310] ++ tail) = some tail from by
      intro tail
      rfl) suffix3794
  | decide +kernel

noncomputable def run_root_6_2 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_0.v).add T2_11.v).add T3_6.v).add T4_2.v).add v.v) T1_0 T2_11 T3_6 T4_2 v

theorem ok_root_6_2_0 : run_root_6_2 T5_0 suffix3794 = some suffix3794 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_2 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3794
  | decide +kernel

theorem ok_root_6_2_1 : run_root_6_2 T5_1 suffix3794 = some suffix3794 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_2 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3794
  | decide +kernel

theorem ok_root_6_2_2 : run_root_6_2 T5_2 suffix3794 = some suffix3794 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_2 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3794
  | decide +kernel

theorem ok_root_6_2_3 : run_root_6_2 T5_3 suffix3794 = some suffix3794 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_2 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3794
  | decide +kernel

theorem ok_root_6_2_4 : run_root_6_2 T5_4 suffix3794 = some suffix3795 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_2 T5_4 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3795
  | decide +kernel

theorem ok_root_6_2_5_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_6.l.v).add T4_2.l.v).add T5_5.l.v) T1_0.l T2_11.l T3_6.l T4_2.l T5_5.l suffix3796 = some suffix3798 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_6.l.v).add T4_2.l.v).add T5_5.l.v) T1_0.l T2_11.l T3_6.l T4_2.l T5_5.l ([0, 4609558996127181242] ++ tail) = some tail from by
      intro tail
      rfl) suffix3798
  | decide +kernel

theorem ok_root_6_2_5_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_6.l.v).add T4_2.l.v).add T5_5.r.v) T1_0.l T2_11.l T3_6.l T4_2.l T5_5.r suffix3798 = some suffix3805 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_6.l.v).add T4_2.l.v).add T5_5.r.v) T1_0.l T2_11.l T3_6.l T4_2.l T5_5.r ([0, 4608987722620077858, 1, 4493930895784259966, 4104919221088747526, 4592159860156196474, 3880538962287292422] ++ tail) = some tail from by
      intro tail
      rfl) suffix3805
  | decide +kernel

theorem ok_root_6_2_5_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_6.l.v).add T4_2.r.v).add T5_5.l.v) T1_0.l T2_11.l T3_6.l T4_2.r T5_5.l suffix3805 = some suffix3805 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_6.l.v).add T4_2.r.v).add T5_5.l.v) T1_0.l T2_11.l T3_6.l T4_2.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3805
  | decide +kernel

theorem ok_root_6_2_5_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_6.l.v).add T4_2.r.v).add T5_5.r.v) T1_0.l T2_11.l T3_6.l T4_2.r T5_5.r suffix3805 = some suffix3805 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_6.l.v).add T4_2.r.v).add T5_5.r.v) T1_0.l T2_11.l T3_6.l T4_2.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3805
  | decide +kernel

theorem ok_root_6_2_5_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_6.r.v).add T4_2.l.v).add T5_5.l.v) T1_0.l T2_11.l T3_6.r T4_2.l T5_5.l suffix3805 = some suffix3805 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_6.r.v).add T4_2.l.v).add T5_5.l.v) T1_0.l T2_11.l T3_6.r T4_2.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3805
  | decide +kernel

theorem ok_root_6_2_5_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_6.r.v).add T4_2.l.v).add T5_5.r.v) T1_0.l T2_11.l T3_6.r T4_2.l T5_5.r suffix3805 = some suffix3805 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_6.r.v).add T4_2.l.v).add T5_5.r.v) T1_0.l T2_11.l T3_6.r T4_2.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3805
  | decide +kernel

theorem ok_root_6_2_5_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_6.r.v).add T4_2.r.v).add T5_5.l.v) T1_0.l T2_11.l T3_6.r T4_2.r T5_5.l suffix3805 = some suffix3805 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_6.r.v).add T4_2.r.v).add T5_5.l.v) T1_0.l T2_11.l T3_6.r T4_2.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3805
  | decide +kernel

theorem ok_root_6_2_5_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_6.r.v).add T4_2.r.v).add T5_5.r.v) T1_0.l T2_11.l T3_6.r T4_2.r T5_5.r suffix3805 = some suffix3805 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_6.r.v).add T4_2.r.v).add T5_5.r.v) T1_0.l T2_11.l T3_6.r T4_2.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3805
  | decide +kernel

theorem ok_root_6_2_5_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_6.l.v).add T4_2.l.v).add T5_5.l.v) T1_0.l T2_11.r T3_6.l T4_2.l T5_5.l suffix3805 = some suffix3810 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_6.l.v).add T4_2.l.v).add T5_5.l.v) T1_0.l T2_11.r T3_6.l T4_2.l T5_5.l ([0, 4339229364942334770, 9, 4050876556452207790, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix3810
  | decide +kernel

theorem ok_root_6_2_5_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_6.l.v).add T4_2.l.v).add T5_5.r.v) T1_0.l T2_11.r T3_6.l T4_2.l T5_5.r suffix3810 = some suffix4010 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_6.l.v).add T4_2.l.v).add T5_5.r.v) T1_0.l T2_11.r T3_6.l T4_2.l T5_5.r ([0, 4491498926387669210, 4607867625633702822, 9, 4329361007566771190, 4283951280417409682, 4318960603162232434, 9, 3806306674645034618, 3591246864720274334, 0, 21, 21, 9, 4608794165564877170, 21, 4607919899385858810, 9, 4608337369922054890, 9, 21, 4608645310898022642, 4456269809329023730, 4421508976850059790, 21, 4546694126633633714, 4608557607245683894, 4608052429224540930, 4320836983540886566, 303, 21, 4348070391912069530, 0, 4607893339820549882, 1, 4608442562815559306, 1, 21, 1, 1, 13, 13, 4607779239358490738, 4273924023532495994, 13, 4608337988649084770, 1, 4608069858995668050, 1, 303, 1, 1, 1, 1, 1, 4274091965191202626, 3260808438545736558, 303, 3153065095133995158, 13, 13, 4383757254169576554, 1, 0, 9, 9, 9, 4365679130761538186, 9, 9, 9, 303, 9, 4142169036973295610, 4258973305402337154, 4060067623257787306, 303, 9, 303, 9, 4024373533040134442, 9, 0, 4609075245598328354, 1, 4609760631924798914, 1, 1, 4608381230229456914, 4607559397633446558, 4401953900558329778, 4608548021393658166, 4572906810257917714, 1, 9, 1, 303, 1, 4359321716028043518, 1, 1, 1, 1, 1, 303, 303, 303, 307, 4258755108178453358, 1, 3800262010686768006, 1, 4402826547716785330, 3465743738404151302, 3601545856858932722, 3047480538364559366, 4230335670356802218, 0, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 3423377828598520074, 2630647538274411890, 13, 13, 13, 13, 13, 13, 13, 13, 0, 9, 4239183126894087114, 9, 9, 9, 9, 13, 9, 9, 13, 9, 3906646795829169358, 303, 9, 303, 9, 3798780989997382370, 9, 3529057030924151378, 3771222804788698654, 3572546370953018854, 3501446266725743966, 3244486744297135406, 13, 3280990487389535210, 0, 4580573374125582914, 3886614773221443138, 2947464660287022362, 4409032346342462530, 13, 13, 4050603808850421914, 4545222477565600398, 13, 13, 3950289637856652178, 13, 13, 13, 13, 13, 303, 303, 303, 307, 3406731221853460258, 2469753802414777046, 3317608742900819546, 2182411771269201926, 13, 13, 311, 311, 13, 13, 13, 13, 13, 3065495227777222562, 2434674982620119710] ++ tail) = some tail from by
      intro tail
      rfl) suffix4010
  | decide +kernel

theorem ok_root_6_2_5_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_6.l.v).add T4_2.r.v).add T5_5.l.v) T1_0.l T2_11.r T3_6.l T4_2.r T5_5.l suffix4010 = some suffix4011 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_6.l.v).add T4_2.r.v).add T5_5.l.v) T1_0.l T2_11.r T3_6.l T4_2.r T5_5.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix4011
  | decide +kernel

theorem ok_root_6_2_5_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_6.l.v).add T4_2.r.v).add T5_5.r.v) T1_0.l T2_11.r T3_6.l T4_2.r T5_5.r suffix4011 = some suffix4077 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_6.l.v).add T4_2.r.v).add T5_5.r.v) T1_0.l T2_11.r T3_6.l T4_2.r T5_5.r ([0, 3636615321394238842, 9, 3082189748478715650, 9, 9, 2566658123790779850, 0, 9, 3961172308260811262, 3494612995965342518, 3418061439476618238, 2165392839041232902, 2958861068664231082, 2021998187429957638, 3503656877805077422, 1, 0, 9, 9, 9, 3272535951642765994, 9, 9, 9, 2938848337414237254, 9, 9, 9, 0, 2470610246892234094, 4113073609956471606, 9, 3555892914380862270, 9, 4032941331372389046, 9, 3581789943600474826, 3369017972804470554, 9, 3045844429550327338, 9, 13, 9, 3253827903030953306, 311, 311, 1638565272228418926, 1116538546459209734, 2985075852105950738, 1940126743141179398, 9, 1778761531693035526, 311, 311, 311, 311, 2425949257188001930, 1488839896588895150, 2201423785794029562, 810049795667575070, 9, 485746580548334698, 9, 1930825977808560782, 1463001371856224918] ++ tail) = some tail from by
      intro tail
      rfl) suffix4077
  | decide +kernel

theorem ok_root_6_2_5_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_6.r.v).add T4_2.l.v).add T5_5.l.v) T1_0.l T2_11.r T3_6.r T4_2.l T5_5.l suffix4077 = some suffix4077 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_6.r.v).add T4_2.l.v).add T5_5.l.v) T1_0.l T2_11.r T3_6.r T4_2.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4077
  | decide +kernel

theorem ok_root_6_2_5_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_6.r.v).add T4_2.l.v).add T5_5.r.v) T1_0.l T2_11.r T3_6.r T4_2.l T5_5.r suffix4077 = some suffix4078 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_6.r.v).add T4_2.l.v).add T5_5.r.v) T1_0.l T2_11.r T3_6.r T4_2.l T5_5.r ([2534035649034322374] ++ tail) = some tail from by
      intro tail
      rfl) suffix4078
  | decide +kernel

theorem ok_root_6_2_5_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_6.r.v).add T4_2.r.v).add T5_5.l.v) T1_0.l T2_11.r T3_6.r T4_2.r T5_5.l suffix4078 = some suffix4078 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_6.r.v).add T4_2.r.v).add T5_5.l.v) T1_0.l T2_11.r T3_6.r T4_2.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4078
  | decide +kernel

theorem ok_root_6_2_5_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_6.r.v).add T4_2.r.v).add T5_5.r.v) T1_0.l T2_11.r T3_6.r T4_2.r T5_5.r suffix4078 = some suffix4079 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_6.r.v).add T4_2.r.v).add T5_5.r.v) T1_0.l T2_11.r T3_6.r T4_2.r T5_5.r ([1867502904032789382] ++ tail) = some tail from by
      intro tail
      rfl) suffix4079
  | decide +kernel

theorem ok_root_6_2_5_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_6.l.v).add T4_2.l.v).add T5_5.l.v) T1_0.r T2_11.l T3_6.l T4_2.l T5_5.l suffix4079 = some suffix4081 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_6.l.v).add T4_2.l.v).add T5_5.l.v) T1_0.r T2_11.l T3_6.l T4_2.l T5_5.l ([0, 4610288874606012714] ++ tail) = some tail from by
      intro tail
      rfl) suffix4081
  | decide +kernel

theorem ok_root_6_2_5_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_6.l.v).add T4_2.l.v).add T5_5.r.v) T1_0.r T2_11.l T3_6.l T4_2.l T5_5.r suffix4081 = some suffix4123 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_6.l.v).add T4_2.l.v).add T5_5.r.v) T1_0.r T2_11.l T3_6.l T4_2.l T5_5.r ([0, 4610516839739867646, 1, 0, 21, 1, 1, 21, 4610271884042970178, 4565547199112202490, 4611559184140698390, 1, 1, 21, 1, 1, 4611674637003356090, 2877798076633883054, 3674933985224779610, 2472473242520888118, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3728976846015153110, 2408693116118319110, 1, 2373394618416779910, 1616192219756822534, 1896012473557468210, 1107883029279359014] ++ tail) = some tail from by
      intro tail
      rfl) suffix4123
  | decide +kernel

theorem ok_root_6_2_5_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_6.l.v).add T4_2.r.v).add T5_5.l.v) T1_0.r T2_11.l T3_6.l T4_2.r T5_5.l suffix4123 = some suffix4123 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_6.l.v).add T4_2.r.v).add T5_5.l.v) T1_0.r T2_11.l T3_6.l T4_2.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4123
  | decide +kernel

theorem ok_root_6_2_5_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_6.l.v).add T4_2.r.v).add T5_5.r.v) T1_0.r T2_11.l T3_6.l T4_2.r T5_5.r suffix4123 = some suffix4124 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_6.l.v).add T4_2.r.v).add T5_5.r.v) T1_0.r T2_11.l T3_6.l T4_2.r T5_5.r ([2535522903024910814] ++ tail) = some tail from by
      intro tail
      rfl) suffix4124
  | decide +kernel

theorem ok_root_6_2_5_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_6.r.v).add T4_2.l.v).add T5_5.l.v) T1_0.r T2_11.l T3_6.r T4_2.l T5_5.l suffix4124 = some suffix4124 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_6.r.v).add T4_2.l.v).add T5_5.l.v) T1_0.r T2_11.l T3_6.r T4_2.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4124
  | decide +kernel

theorem ok_root_6_2_5_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_6.r.v).add T4_2.l.v).add T5_5.r.v) T1_0.r T2_11.l T3_6.r T4_2.l T5_5.r suffix4124 = some suffix4124 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_6.r.v).add T4_2.l.v).add T5_5.r.v) T1_0.r T2_11.l T3_6.r T4_2.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4124
  | decide +kernel

theorem ok_root_6_2_5_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_6.r.v).add T4_2.r.v).add T5_5.l.v) T1_0.r T2_11.l T3_6.r T4_2.r T5_5.l suffix4124 = some suffix4124 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_6.r.v).add T4_2.r.v).add T5_5.l.v) T1_0.r T2_11.l T3_6.r T4_2.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4124
  | decide +kernel

theorem ok_root_6_2_5_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_6.r.v).add T4_2.r.v).add T5_5.r.v) T1_0.r T2_11.l T3_6.r T4_2.r T5_5.r suffix4124 = some suffix4124 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_6.r.v).add T4_2.r.v).add T5_5.r.v) T1_0.r T2_11.l T3_6.r T4_2.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4124
  | decide +kernel

theorem ok_root_6_2_5_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_6.l.v).add T4_2.l.v).add T5_5.l.v) T1_0.r T2_11.r T3_6.l T4_2.l T5_5.l suffix4124 = some suffix4131 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_6.l.v).add T4_2.l.v).add T5_5.l.v) T1_0.r T2_11.r T3_6.l T4_2.l T5_5.l ([0, 4160141160376966010, 3408536537746201514, 2435733854355463342, 5, 1877999001828374978, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix4131
  | decide +kernel

theorem ok_root_6_2_5_b25_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_6.l.l.v).add T4_2.l.l.v).add T5_5.r.l.v) T1_0.r.l T2_11.r.l T3_6.l.l T4_2.l.l T5_5.r.l suffix4132 = some suffix4157 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_6.l.l.v).add T4_2.l.l.v).add T5_5.r.l.v) T1_0.r.l T2_11.r.l T3_6.l.l T4_2.l.l T5_5.r.l ([0, 4609542460459801418, 4610484592758141386, 4294923143741541050, 291, 4367149826790397298, 4224199128458597530, 4149789048040332454, 3546096348472285626, 4042335515767520406, 291, 3326070826075166818, 3907614778377526146, 3308918280948815850, 3444078003011721658, 3912716316829553382, 3427237186616031642, 291, 2291865439636034602, 2058143588529443850, 1957433782738884530, 2642556240114227858, 291, 5, 1616325555710334490] ++ tail) = some tail from by
      intro tail
      rfl) suffix4157
  | decide +kernel

theorem ok_root_6_2_5_b25_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_6.l.l.v).add T4_2.l.l.v).add T5_5.r.r.v) T1_0.r.l T2_11.r.l T3_6.l.l T4_2.l.l T5_5.r.r suffix4157 = some suffix4190 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_6.l.l.v).add T4_2.l.l.v).add T5_5.r.r.v) T1_0.r.l T2_11.r.l T3_6.l.l T4_2.l.l T5_5.r.r ([0, 4006214945981149190, 1, 291, 1, 1, 1, 1, 1, 2514622673280841082, 1811920394841973302, 291, 303, 2497276777647928458, 1, 2191929204349252262, 1, 3695980795967074310, 1, 291, 1, 1, 1, 1, 1, 1052157860056101894, 547534800162021686, 291, 7841295935987718, 1201198859968418670, 1, 504156866683990358, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix4190
  | decide +kernel

theorem ok_root_6_2_5_b25_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_6.l.l.v).add T4_2.l.r.v).add T5_5.r.l.v) T1_0.r.l T2_11.r.l T3_6.l.l T4_2.l.r T5_5.r.l suffix4190 = some suffix4216 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_6.l.l.v).add T4_2.l.r.v).add T5_5.r.l.v) T1_0.r.l T2_11.r.l T3_6.l.l T4_2.l.r T5_5.r.l ([0, 3998181954885855802, 303, 3773414887378618826, 3093969289731302938, 3530819591390979362, 3166027411949217170, 3691608280218328026, 303, 3435329187984263994, 303, 3628782434915162858, 3247059172008965962, 9, 2823754905160042266, 2931840506362202306, 331, 1814947568025666898, 1986085229929342098, 2436445758463957706, 303, 2220272280750963146, 327, 2490480424204114338, 1436647089102206402, 1472675190244877794] ++ tail) = some tail from by
      intro tail
      rfl) suffix4216
  | decide +kernel

theorem ok_root_6_2_5_b25_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_6.l.l.v).add T4_2.l.r.v).add T5_5.r.r.v) T1_0.r.l T2_11.r.l T3_6.l.l T4_2.l.r T5_5.r.r suffix4216 = some suffix4249 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_6.l.l.v).add T4_2.l.r.v).add T5_5.r.r.v) T1_0.r.l T2_11.r.l T3_6.l.l T4_2.l.r T5_5.r.r ([0, 303, 1, 2103177622131204590, 1, 1, 1, 1, 1, 303, 303, 303, 307, 1796935750681411694, 1, 1769912834279195238, 1, 331, 1, 1116889798446326406, 1, 1, 1, 1, 1, 303, 8302295991115910, 327, 8679883561787606, 558445364694319614, 1, 765610187093066454, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix4249
  | decide +kernel

theorem ok_root_6_2_5_b25_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_6.l.r.v).add T4_2.l.l.v).add T5_5.r.l.v) T1_0.r.l T2_11.r.l T3_6.l.r T4_2.l.l T5_5.r.l suffix4249 = some suffix4250 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_6.l.r.v).add T4_2.l.l.v).add T5_5.r.l.v) T1_0.r.l T2_11.r.l T3_6.l.r T4_2.l.l T5_5.r.l ([3120580881840870118] ++ tail) = some tail from by
      intro tail
      rfl) suffix4250
  | decide +kernel

theorem ok_root_6_2_5_b25_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_6.l.r.v).add T4_2.l.l.v).add T5_5.r.r.v) T1_0.r.l T2_11.r.l T3_6.l.r T4_2.l.l T5_5.r.r suffix4250 = some suffix4251 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_6.l.r.v).add T4_2.l.l.v).add T5_5.r.r.v) T1_0.r.l T2_11.r.l T3_6.l.r T4_2.l.l T5_5.r.r ([2246121392646176774] ++ tail) = some tail from by
      intro tail
      rfl) suffix4251
  | decide +kernel

theorem ok_root_6_2_5_b25_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_6.l.r.v).add T4_2.l.r.v).add T5_5.r.l.v) T1_0.r.l T2_11.r.l T3_6.l.r T4_2.l.r T5_5.r.l suffix4251 = some suffix4252 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_6.l.r.v).add T4_2.l.r.v).add T5_5.r.l.v) T1_0.r.l T2_11.r.l T3_6.l.r T4_2.l.r T5_5.r.l ([2382403383501616078] ++ tail) = some tail from by
      intro tail
      rfl) suffix4252
  | decide +kernel

theorem ok_root_6_2_5_b25_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_6.l.r.v).add T4_2.l.r.v).add T5_5.r.r.v) T1_0.r.l T2_11.r.l T3_6.l.r T4_2.l.r T5_5.r.r suffix4252 = some suffix4253 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_6.l.r.v).add T4_2.l.r.v).add T5_5.r.r.v) T1_0.r.l T2_11.r.l T3_6.l.r T4_2.l.r T5_5.r.r ([1697187798548389894] ++ tail) = some tail from by
      intro tail
      rfl) suffix4253
  | decide +kernel

theorem ok_root_6_2_5_b25_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_6.l.l.v).add T4_2.l.l.v).add T5_5.r.l.v) T1_0.r.l T2_11.r.r T3_6.l.l T4_2.l.l T5_5.r.l suffix4253 = some suffix4261 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_6.l.l.v).add T4_2.l.l.v).add T5_5.r.l.v) T1_0.r.l T2_11.r.r T3_6.l.l T4_2.l.l T5_5.r.l ([0, 2919858600673286850, 3406941554957360390, 2677218340027505354, 2659714028963633546, 13, 1318098652085885098, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix4261
  | decide +kernel

theorem ok_root_6_2_5_b25_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_6.l.l.v).add T4_2.l.l.v).add T5_5.r.r.v) T1_0.r.l T2_11.r.r T3_6.l.l T4_2.l.l T5_5.r.r suffix4261 = some suffix4287 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_6.l.l.v).add T4_2.l.l.v).add T5_5.r.r.v) T1_0.r.l T2_11.r.r T3_6.l.l T4_2.l.l T5_5.r.r ([0, 13, 13, 1821367397836830506, 1253720331576992802, 13, 13, 1929999146451220034, 13, 13, 13, 13, 13, 13, 1132756460204586634, 754295762355917906, 493869835894584738, 61313166089429774, 5, 13, 728408860007920890, 322891380106859134, 682572419344766826, 349138921634772338, 5, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix4287
  | decide +kernel

theorem ok_root_6_2_5_b25_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_6.l.l.v).add T4_2.l.r.v).add T5_5.r.l.v) T1_0.r.l T2_11.r.r T3_6.l.l T4_2.l.r T5_5.r.l suffix4287 = some suffix4316 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_6.l.l.v).add T4_2.l.r.v).add T5_5.r.l.v) T1_0.r.l T2_11.r.r T3_6.l.l T4_2.l.r T5_5.r.l ([0, 3380535485574176174, 303, 3074773924799167694, 303, 3317784235338636382, 2480308837932865906, 3119981590915603410, 2256302945282840922, 2758608115749362990, 1956871209895345002, 2597023817742163406, 1507223730357566378, 2101390906480400986, 2696331699381345454, 1813785061166684778, 1949072519830969106, 303, 1598662342713809762, 327, 5, 1053349342926083946, 1832832047056427618, 828661470178227978, 755263193995024722, 1345625629206256466, 98445751050311962, 5, 548902384676378714] ++ tail) = some tail from by
      intro tail
      rfl) suffix4316
  | decide +kernel

theorem ok_root_6_2_5_b25_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_6.l.l.v).add T4_2.l.r.v).add T5_5.r.r.v) T1_0.r.l T2_11.r.r T3_6.l.l T4_2.l.r T5_5.r.r suffix4316 = some suffix4349 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_6.l.l.v).add T4_2.l.r.v).add T5_5.r.r.v) T1_0.r.l T2_11.r.r T3_6.l.l T4_2.l.r T5_5.r.r ([0, 303, 303, 303, 303, 3137953405910692526, 2871524147108028474, 882705447223276406, 303, 1263140946385197138, 799059079289054642, 303, 303, 13, 13, 1016498497723643634, 303, 303, 303, 303, 8038438626173758, 35676952228910006, 8127228593496542, 8988892855194542, 8425720063263246, 88625034234910418, 7296100840088818, 7907162501052034, 7603474310554858, 359131282732832306, 7674573307597830, 8303278635431346, 7924763583529990] ++ tail) = some tail from by
      intro tail
      rfl) suffix4349
  | decide +kernel

theorem ok_root_6_2_5_b25_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_6.l.r.v).add T4_2.l.l.v).add T5_5.r.l.v) T1_0.r.l T2_11.r.r T3_6.l.r T4_2.l.l T5_5.r.l suffix4349 = some suffix4350 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_6.l.r.v).add T4_2.l.l.v).add T5_5.r.l.v) T1_0.r.l T2_11.r.r T3_6.l.r T4_2.l.l T5_5.r.l ([2264210806340064914] ++ tail) = some tail from by
      intro tail
      rfl) suffix4350
  | decide +kernel

theorem ok_root_6_2_5_b25_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_6.l.r.v).add T4_2.l.l.v).add T5_5.r.r.v) T1_0.r.l T2_11.r.r T3_6.l.r T4_2.l.l T5_5.r.r suffix4350 = some suffix4351 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_6.l.r.v).add T4_2.l.l.v).add T5_5.r.r.v) T1_0.r.l T2_11.r.r T3_6.l.r T4_2.l.l T5_5.r.r ([1696524449706898046] ++ tail) = some tail from by
      intro tail
      rfl) suffix4351
  | decide +kernel

theorem ok_root_6_2_5_b25_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_6.l.r.v).add T4_2.l.r.v).add T5_5.r.l.v) T1_0.r.l T2_11.r.r T3_6.l.r T4_2.l.r T5_5.r.l suffix4351 = some suffix4352 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_6.l.r.v).add T4_2.l.r.v).add T5_5.r.l.v) T1_0.r.l T2_11.r.r T3_6.l.r T4_2.l.r T5_5.r.l ([1508354028478887490] ++ tail) = some tail from by
      intro tail
      rfl) suffix4352
  | decide +kernel

theorem ok_root_6_2_5_b25_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_6.l.r.v).add T4_2.l.r.v).add T5_5.r.r.v) T1_0.r.l T2_11.r.r T3_6.l.r T4_2.l.r T5_5.r.r suffix4352 = some suffix4353 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_6.l.r.v).add T4_2.l.r.v).add T5_5.r.r.v) T1_0.r.l T2_11.r.r T3_6.l.r T4_2.l.r T5_5.r.r ([989965083391140398] ++ tail) = some tail from by
      intro tail
      rfl) suffix4353
  | decide +kernel

theorem ok_root_6_2_5_b25_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_6.l.l.v).add T4_2.l.l.v).add T5_5.r.l.v) T1_0.r.r T2_11.r.l T3_6.l.l T4_2.l.l T5_5.r.l suffix4353 = some suffix4363 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_6.l.l.v).add T4_2.l.l.v).add T5_5.r.l.v) T1_0.r.r T2_11.r.l T3_6.l.l T4_2.l.l T5_5.r.l ([0, 927740714693989302, 1932042300763314050, 990790194364888130, 1152920029873648630, 270215315143562594, 5, 5, 576459046158070826, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix4363
  | decide +kernel

theorem ok_root_6_2_5_b25_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_6.l.l.v).add T4_2.l.l.v).add T5_5.r.r.v) T1_0.r.r T2_11.r.l T3_6.l.l T4_2.l.l T5_5.r.r suffix4363 = some suffix4389 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_6.l.l.v).add T4_2.l.l.v).add T5_5.r.r.v) T1_0.r.r T2_11.r.l T3_6.l.l T4_2.l.l T5_5.r.r ([0, 35913837803474950, 1, 225178456115552566, 1, 1, 1, 1, 8224260753789710, 7832534151963062, 8513792846500670, 8117822858699278, 5, 1, 8874716060856902, 1, 8839050979914158, 1, 27020021030322686, 1, 5, 8091606386401966, 8539893329355718, 8258341177885406, 8751192793281318, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix4389
  | decide +kernel

theorem ok_root_6_2_5_b25_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_6.l.l.v).add T4_2.l.r.v).add T5_5.r.l.v) T1_0.r.r T2_11.r.l T3_6.l.l T4_2.l.r T5_5.r.l suffix4389 = some suffix4400 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_6.l.l.v).add T4_2.l.r.v).add T5_5.r.l.v) T1_0.r.r T2_11.r.l T3_6.l.l T4_2.l.r T5_5.r.l ([0, 17, 1062847186931811490, 1283524289546770530, 432344106900739458, 17, 567451545798804890, 684545874818995490, 17, 126099306809562386, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix4400
  | decide +kernel

theorem ok_root_6_2_5_b25_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_6.l.l.v).add T4_2.l.r.v).add T5_5.r.r.v) T1_0.r.r T2_11.r.l T3_6.l.l T4_2.l.r T5_5.r.r suffix4400 = some suffix4427 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_6.l.l.v).add T4_2.l.r.v).add T5_5.r.r.v) T1_0.r.r T2_11.r.l T3_6.l.l T4_2.l.r T5_5.r.r ([0, 441350593665942062, 1, 612486924030083798, 171134281352413382, 1, 1, 1, 8759503463228246, 8363645169599038, 8978907455505254, 8574330386555486, 81063637112988310, 1, 261207080824251158, 8838419310313838, 189149117771661974, 1, 17, 8996044744679806, 8680226982077398, 8407522479923966, 8811816106492894, 8547942065423118, 8865151060230966, 1, 8715239623017062] ++ tail) = some tail from by
      intro tail
      rfl) suffix4427
  | decide +kernel

theorem ok_root_6_2_5_b25_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_6.l.r.v).add T4_2.l.l.v).add T5_5.r.l.v) T1_0.r.r T2_11.r.l T3_6.l.r T4_2.l.l T5_5.r.l suffix4427 = some suffix4427 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_6.l.r.v).add T4_2.l.l.v).add T5_5.r.l.v) T1_0.r.r T2_11.r.l T3_6.l.r T4_2.l.l T5_5.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4427
  | decide +kernel

theorem ok_root_6_2_5_b25_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_6.l.r.v).add T4_2.l.l.v).add T5_5.r.r.v) T1_0.r.r T2_11.r.l T3_6.l.r T4_2.l.l T5_5.r.r suffix4427 = some suffix4428 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_6.l.r.v).add T4_2.l.l.v).add T5_5.r.r.v) T1_0.r.r T2_11.r.l T3_6.l.r T4_2.l.l T5_5.r.r ([891439582536290310] ++ tail) = some tail from by
      intro tail
      rfl) suffix4428
  | decide +kernel

theorem ok_root_6_2_5_b25_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_6.l.r.v).add T4_2.l.r.v).add T5_5.r.l.v) T1_0.r.r T2_11.r.l T3_6.l.r T4_2.l.r T5_5.r.l suffix4428 = some suffix4428 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_6.l.r.v).add T4_2.l.r.v).add T5_5.r.l.v) T1_0.r.r T2_11.r.l T3_6.l.r T4_2.l.r T5_5.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4428
  | decide +kernel

theorem ok_root_6_2_5_b25_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_6.l.r.v).add T4_2.l.r.v).add T5_5.r.r.v) T1_0.r.r T2_11.r.l T3_6.l.r T4_2.l.r T5_5.r.r suffix4428 = some suffix4429 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_6.l.r.v).add T4_2.l.r.v).add T5_5.r.r.v) T1_0.r.r T2_11.r.l T3_6.l.r T4_2.l.r T5_5.r.r ([414330382974165110] ++ tail) = some tail from by
      intro tail
      rfl) suffix4429
  | decide +kernel

theorem ok_root_6_2_5_b25_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_6.l.l.v).add T4_2.l.l.v).add T5_5.r.l.v) T1_0.r.r T2_11.r.r T3_6.l.l T4_2.l.l T5_5.r.l suffix4429 = some suffix4430 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_6.l.l.v).add T4_2.l.l.v).add T5_5.r.l.v) T1_0.r.r T2_11.r.r T3_6.l.l T4_2.l.l T5_5.r.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix4430
  | decide +kernel

theorem ok_root_6_2_5_b25_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_6.l.l.v).add T4_2.l.l.v).add T5_5.r.r.v) T1_0.r.r T2_11.r.r T3_6.l.l T4_2.l.l T5_5.r.r suffix4430 = some suffix4431 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_6.l.l.v).add T4_2.l.l.v).add T5_5.r.r.v) T1_0.r.r T2_11.r.r T3_6.l.l T4_2.l.l T5_5.r.r ([8285652680930346] ++ tail) = some tail from by
      intro tail
      rfl) suffix4431
  | decide +kernel

theorem ok_root_6_2_5_b25_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_6.l.l.v).add T4_2.l.r.v).add T5_5.r.l.v) T1_0.r.r T2_11.r.r T3_6.l.l T4_2.l.r T5_5.r.l suffix4431 = some suffix4432 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_6.l.l.v).add T4_2.l.r.v).add T5_5.r.l.v) T1_0.r.r T2_11.r.r T3_6.l.l T4_2.l.r T5_5.r.l ([8848146583353146] ++ tail) = some tail from by
      intro tail
      rfl) suffix4432
  | decide +kernel

theorem ok_root_6_2_5_b25_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_6.l.l.v).add T4_2.l.r.v).add T5_5.r.r.v) T1_0.r.r T2_11.r.r T3_6.l.l T4_2.l.r T5_5.r.r suffix4432 = some suffix4464 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_6.l.l.v).add T4_2.l.r.v).add T5_5.r.r.v) T1_0.r.r T2_11.r.r T3_6.l.l T4_2.l.r T5_5.r.r ([0, 8249815306626314, 7959424196379622, 8425320438154490, 8143785567151086, 8531504981128274, 8223487350317854, 8689417926632522, 8381460442047278, 7889501868037690, 7673834573636890, 8038674563442202, 7831854909981970, 5, 7915881725215866, 8285145514538386, 8047505192576122, 8311160358184202, 8099976950817842, 8416412751521034, 8214059805238330, 8496037208495242, 8276040536646574, 8583701702370442, 8372526910071734, 5, 7875904153101610, 8126442287351274, 7968035429664042, 8047548217582770, 8284905088804226, 8117689261606066] ++ tail) = some tail from by
      intro tail
      rfl) suffix4464
  | decide +kernel

theorem ok_root_6_2_5_b25_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_6.l.r.v).add T4_2.l.l.v).add T5_5.r.l.v) T1_0.r.r T2_11.r.r T3_6.l.r T4_2.l.l T5_5.r.l suffix4464 = some suffix4464 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_6.l.r.v).add T4_2.l.l.v).add T5_5.r.l.v) T1_0.r.r T2_11.r.r T3_6.l.r T4_2.l.l T5_5.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4464
  | decide +kernel

theorem ok_root_6_2_5_b25_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_6.l.r.v).add T4_2.l.l.v).add T5_5.r.r.v) T1_0.r.r T2_11.r.r T3_6.l.r T4_2.l.l T5_5.r.r suffix4464 = some suffix4465 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_6.l.r.v).add T4_2.l.l.v).add T5_5.r.r.v) T1_0.r.r T2_11.r.r T3_6.l.r T4_2.l.l T5_5.r.r ([350884945864151694] ++ tail) = some tail from by
      intro tail
      rfl) suffix4465
  | decide +kernel

theorem ok_root_6_2_5_b25_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_6.l.r.v).add T4_2.l.r.v).add T5_5.r.l.v) T1_0.r.r T2_11.r.r T3_6.l.r T4_2.l.r T5_5.r.l suffix4465 = some suffix4466 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_6.l.r.v).add T4_2.l.r.v).add T5_5.r.l.v) T1_0.r.r T2_11.r.r T3_6.l.r T4_2.l.r T5_5.r.l ([351280417103517146] ++ tail) = some tail from by
      intro tail
      rfl) suffix4466
  | decide +kernel

theorem ok_root_6_2_5_b25_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_6.l.r.v).add T4_2.l.r.v).add T5_5.r.r.v) T1_0.r.r T2_11.r.r T3_6.l.r T4_2.l.r T5_5.r.r suffix4466 = some suffix4467 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_6.l.r.v).add T4_2.l.r.v).add T5_5.r.r.v) T1_0.r.r T2_11.r.r T3_6.l.r T4_2.l.r T5_5.r.r ([8690212390408982] ++ tail) = some tail from by
      intro tail
      rfl) suffix4467
  | decide +kernel

theorem ok_root_6_2_5_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_6.l.v).add T4_2.l.v).add T5_5.r.v) T1_0.r T2_11.r T3_6.l T4_2.l T5_5.r suffix4131 = some suffix4467 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_0.r T2_11.r T3_6.l T4_2.l T5_5.r suffix4132 = some suffix4467
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix4353)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix4253)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix4249)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4190)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4157)
            · exact ok_root_6_2_5_b25_b0
            · exact ok_root_6_2_5_b25_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4216)
            · exact ok_root_6_2_5_b25_b2
            · exact ok_root_6_2_5_b25_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4251)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4250)
            · exact ok_root_6_2_5_b25_b4
            · exact ok_root_6_2_5_b25_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4252)
            · exact ok_root_6_2_5_b25_b6
            · exact ok_root_6_2_5_b25_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix4349)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4287)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4261)
            · exact ok_root_6_2_5_b25_b8
            · exact ok_root_6_2_5_b25_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4316)
            · exact ok_root_6_2_5_b25_b10
            · exact ok_root_6_2_5_b25_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4351)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4350)
            · exact ok_root_6_2_5_b25_b12
            · exact ok_root_6_2_5_b25_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4352)
            · exact ok_root_6_2_5_b25_b14
            · exact ok_root_6_2_5_b25_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix4429)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix4427)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4389)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4363)
            · exact ok_root_6_2_5_b25_b16
            · exact ok_root_6_2_5_b25_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4400)
            · exact ok_root_6_2_5_b25_b18
            · exact ok_root_6_2_5_b25_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4428)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4427)
            · exact ok_root_6_2_5_b25_b20
            · exact ok_root_6_2_5_b25_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4428)
            · exact ok_root_6_2_5_b25_b22
            · exact ok_root_6_2_5_b25_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix4464)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4431)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4430)
            · exact ok_root_6_2_5_b25_b24
            · exact ok_root_6_2_5_b25_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4432)
            · exact ok_root_6_2_5_b25_b26
            · exact ok_root_6_2_5_b25_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4465)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4464)
            · exact ok_root_6_2_5_b25_b28
            · exact ok_root_6_2_5_b25_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4466)
            · exact ok_root_6_2_5_b25_b30
            · exact ok_root_6_2_5_b25_b31

theorem ok_root_6_2_5_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_6.l.v).add T4_2.r.v).add T5_5.l.v) T1_0.r T2_11.r T3_6.l T4_2.r T5_5.l suffix4467 = some suffix4468 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_6.l.v).add T4_2.r.v).add T5_5.l.v) T1_0.r T2_11.r T3_6.l T4_2.r T5_5.l ([1256502956196375506] ++ tail) = some tail from by
      intro tail
      rfl) suffix4468
  | decide +kernel

theorem ok_root_6_2_5_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_6.l.v).add T4_2.r.v).add T5_5.r.v) T1_0.r T2_11.r T3_6.l T4_2.r T5_5.r suffix4468 = some suffix4613 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_6.l.v).add T4_2.r.v).add T5_5.r.v) T1_0.r T2_11.r T3_6.l T4_2.r T5_5.r ([0, 0, 2832760253847365186, 9, 2418429959788930970, 2292328874029500258, 2625595920462227210, 1283523250107549274, 0, 2058141282193134350, 1, 1454659795430237102, 693402140712931334, 1526717020034057290, 864687970264969502, 1796933736208827238, 1, 1238486618858971958, 1, 612487018146120630, 18011988360233222, 774616252384986138, 288227562015654374, 918732041671934830, 405321796530036950, 612486958285357470, 504400952785871742, 1220333719959683078, 0, 2840960105683430414, 1575959170334833266, 9, 1697854715210787026, 2112186713824569506, 9, 2381382881135361454, 855314489606700046, 9, 801639828076460754, 9, 1436410671121046170, 1373597006346033626, 1508704098106178178, 576459079414900578, 711566612877666098, 945754420439713514, 900481689233398690, 8698646883784850, 792632358813055746, 8900480164964394, 216172324683257858, 369294119183153082, 0, 311, 311, 8649150122919330, 8846751006720414, 2152719299542758290, 445561691281305762, 1229480681334121666, 495394054807716126, 311, 311, 335, 311, 386904945326757402, 311, 360287237529929178, 8504935773496030, 327, 8319458202420038, 45033928995620018, 8565353569624910, 243192973940433938, 8689117388735006, 441350867742688354, 8926182294839846, 8152980525442642, 7849373947602138, 8363712987088418, 8046959522653394, 8531478695646610, 8144253466706950, 8724584594769266, 8346207015150590, 153121310323230898, 0, 918731680198952282, 225177381523866174, 738587953439867406, 8944116815578722, 8301874057151546, 21, 21, 594473743751554538, 8838684638118614, 117091780388119302, 234184769597056226, 8776133300962118, 153120157095813750, 8539334099412482, 21, 21, 21, 8900171339015506, 8521828140033014, 21, 963770102208878202, 332940914904768998, 8901377537221238, 558444277514364530, 8864695437902718, 8837980523521122, 8680586773358434, 0, 8583297841636594, 8310593431716854, 8732530695857378, 8459852068275190, 8838582053053506, 8530667530650422, 8679900397429558, 8179115607057922, 7967923685213458, 8293207047235058, 8090836992361738, 8399185398400386, 8170379836687482, 8504476438029682, 8284479862572146, 8512903419913474, 8319363754861634, 21, 8469034766689214, 8196587626341850, 8046994049893674, 21, 21, 8346258629748082, 8187843198887090, 8258022914344114, 8583571876382602, 8214153560704482, 81064155792782858, 8557875615335390] ++ tail) = some tail from by
      intro tail
      rfl) suffix4613
  | decide +kernel


end MUB6Joint.Seed0Native.Slab00_11
