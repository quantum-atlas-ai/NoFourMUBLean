import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell00_06
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay00_06
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_0.v).add T2_6.v).add v.v) T1_0 T2_6 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix10 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([1, 1115196859573813246, 3235642825175280710, 1, 7974793793403898, 1, 1, 7435260829691646, 1358140043278516222, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix10
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix10 = some suffix52 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([2857639523488230370, 1, 3708529582611029102, 0, 0, 5, 3790800419672824026, 0, 0, 3724482933979867234, 0, 5, 0, 3538832087119304986, 3655952228876818474, 3827448362207753858, 3362923936152033554, 3845471557048637482, 0, 3499303931356939594, 0, 5, 5, 0, 3827326878453077482, 4116285866485084526, 0, 5, 5, 4161016089955799734, 5, 0, 2125697948670136910, 1585264967686275494, 0, 7690312037075730, 7983838185037326, 1, 1417123876068564990, 1444136773230796406, 1696264972774772150, 1768094837660020734] ++ tail) = some tail from by
      intro tail
      rfl) suffix52
  | decide +kernel

noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_0.v).add T2_6.v).add T3_2.v).add v.v) T1_0 T2_6 T3_2 v L5

theorem ok_root_2_0 : run_root_2 T4_0 suffix52 = some suffix52 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix52
  | decide +kernel

theorem ok_root_2_1 : run_root_2 T4_1 suffix52 = some suffix53 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_1 ([3136774739765103386] ++ tail) = some tail from by
      intro tail
      rfl) suffix53
  | decide +kernel

theorem ok_root_2_2 : run_root_2 T4_2 suffix53 = some suffix59 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_2 ([0, 3573228079719729170, 0, 3806825922135493114, 3635803485412412050, 3932552878272007050] ++ tail) = some tail from by
      intro tail
      rfl) suffix59
  | decide +kernel

theorem ok_root_2_3 : run_root_2 T4_3 suffix59 = some suffix70 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_3 ([3191444334805260618, 3870667965654559082, 0, 4401032792929919670, 0, 4318956886673827610, 3805547890373092514, 3995638456971675386, 4291934893722298570, 3869652016530532338, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix70
  | decide +kernel

theorem ok_root_2_4 : run_root_2 T4_4 suffix70 = some suffix132 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_4 ([0, 3326895611025824138, 5, 3308397616311573218, 0, 3691989242294049194, 3854233444175321218, 3592891745527138042, 4394928508896287082, 3434909516609357698, 3754781092863809330, 4611048652993991746, 4610687686813578238, 0, 5, 3988572097281529970, 3771986894657689890, 4231739758176377058, 5, 4051368023590705114, 3555364919958313594, 5, 3672176820691671866, 5, 0, 3493491496652580730, 3344696786925701082, 4610358125290296874, 3199552456733346538, 4113722536032737650, 0, 3934063635847977330, 4610041620035852642, 4609926969986431386, 4240439948571842546, 3617993814762855146, 3924026221289020446, 4382878215140547942, 3852268664535390666, 4059126289758427674, 0, 3272498455223552026, 13, 4610199580784023138, 13, 4474897983264040610, 3136352528167856858, 13, 3118241372450917034, 4455591041109596666, 3190659606504065130, 4608334844387498546, 13, 3529311072328620106, 4123978771411769042, 3709147159925364842, 4609760017187591778, 0, 13, 3726966194026890682, 3643418784807085162, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix132
  | decide +kernel

noncomputable def run_root_2_5 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_6.v).add T3_2.v).add T4_5.v).add v.v) T1_0 T2_6 T3_2 T4_5 v

theorem ok_root_2_5_0 : run_root_2_5 T5_0 suffix132 = some suffix132 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_5 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix132
  | decide +kernel

theorem ok_root_2_5_1 : run_root_2_5 T5_1 suffix132 = some suffix132 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_5 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix132
  | decide +kernel

theorem ok_root_2_5_2 : run_root_2_5 T5_2 suffix132 = some suffix132 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_5 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix132
  | decide +kernel

theorem ok_root_2_5_3 : run_root_2_5 T5_3 suffix132 = some suffix142 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_5 T5_3 ([0, 3475637947246582002, 3911506978148456562, 3137789480027560266, 0, 3997819095226521458, 3519328777328925146, 3609832125722794234, 3798957067432106330, 3390070501950085810] ++ tail) = some tail from by
      intro tail
      rfl) suffix142
  | decide +kernel

theorem ok_root_2_5_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_2.l.v).add T4_5.l.v).add T5_4.l.v) T1_0.l T2_6.l T3_2.l T4_5.l T5_4.l suffix143 = some suffix152 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_2.l.v).add T4_5.l.v).add T5_4.l.v) T1_0.l T2_6.l T3_2.l T4_5.l T5_4.l ([0, 4187369407560816050, 4611665370112438982, 4107280533632876830, 4430766122937095586, 4566646845396980534, 4611543984207278854, 4053237286191841718, 4610988775257150286] ++ tail) = some tail from by
      intro tail
      rfl) suffix152
  | decide +kernel

theorem ok_root_2_5_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_2.l.v).add T4_5.l.v).add T5_4.r.v) T1_0.l T2_6.l T3_2.l T4_5.l T5_4.r suffix152 = some suffix153 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_2.l.v).add T4_5.l.v).add T5_4.r.v) T1_0.l T2_6.l T3_2.l T4_5.l T5_4.r ([4035044953424331286] ++ tail) = some tail from by
      intro tail
      rfl) suffix153
  | decide +kernel

theorem ok_root_2_5_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_2.l.v).add T4_5.r.v).add T5_4.l.v) T1_0.l T2_6.l T3_2.l T4_5.r T5_4.l suffix153 = some suffix154 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_2.l.v).add T4_5.r.v).add T5_4.l.v) T1_0.l T2_6.l T3_2.l T4_5.r T5_4.l ([4179338660011602142] ++ tail) = some tail from by
      intro tail
      rfl) suffix154
  | decide +kernel

theorem ok_root_2_5_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_2.l.v).add T4_5.r.v).add T5_4.r.v) T1_0.l T2_6.l T3_2.l T4_5.r T5_4.r suffix154 = some suffix155 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_2.l.v).add T4_5.r.v).add T5_4.r.v) T1_0.l T2_6.l T3_2.l T4_5.r T5_4.r ([3300414552228921350] ++ tail) = some tail from by
      intro tail
      rfl) suffix155
  | decide +kernel

theorem ok_root_2_5_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_2.r.v).add T4_5.l.v).add T5_4.l.v) T1_0.l T2_6.l T3_2.r T4_5.l T5_4.l suffix155 = some suffix160 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_2.r.v).add T4_5.l.v).add T5_4.l.v) T1_0.l T2_6.l T3_2.r T4_5.l T5_4.l ([0, 4611094799733372338, 4539625114111673270, 4035222818585682518, 4611006332798497654] ++ tail) = some tail from by
      intro tail
      rfl) suffix160
  | decide +kernel

theorem ok_root_2_5_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_2.r.v).add T4_5.l.v).add T5_4.r.v) T1_0.l T2_6.l T3_2.r T4_5.l T5_4.r suffix160 = some suffix161 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_2.r.v).add T4_5.l.v).add T5_4.r.v) T1_0.l T2_6.l T3_2.r T4_5.l T5_4.r ([3890525144549991310] ++ tail) = some tail from by
      intro tail
      rfl) suffix161
  | decide +kernel

theorem ok_root_2_5_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_2.r.v).add T4_5.r.v).add T5_4.l.v) T1_0.l T2_6.l T3_2.r T4_5.r T5_4.l suffix161 = some suffix162 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_2.r.v).add T4_5.r.v).add T5_4.l.v) T1_0.l T2_6.l T3_2.r T4_5.r T5_4.l ([4034977120099304294] ++ tail) = some tail from by
      intro tail
      rfl) suffix162
  | decide +kernel

theorem ok_root_2_5_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_2.r.v).add T4_5.r.v).add T5_4.r.v) T1_0.l T2_6.l T3_2.r T4_5.r T5_4.r suffix162 = some suffix163 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_2.r.v).add T4_5.r.v).add T5_4.r.v) T1_0.l T2_6.l T3_2.r T4_5.r T5_4.r ([3584317018031587334] ++ tail) = some tail from by
      intro tail
      rfl) suffix163
  | decide +kernel

theorem ok_root_2_5_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_2.l.v).add T4_5.l.v).add T5_4.l.v) T1_0.l T2_6.r T3_2.l T4_5.l T5_4.l suffix163 = some suffix164 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_2.l.v).add T4_5.l.v).add T5_4.l.v) T1_0.l T2_6.r T3_2.l T4_5.l T5_4.l ([4124213005351130218] ++ tail) = some tail from by
      intro tail
      rfl) suffix164
  | decide +kernel

theorem ok_root_2_5_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_2.l.v).add T4_5.l.v).add T5_4.r.v) T1_0.l T2_6.r T3_2.l T4_5.l T5_4.r suffix164 = some suffix165 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_2.l.v).add T4_5.l.v).add T5_4.r.v) T1_0.l T2_6.r T3_2.l T4_5.l T5_4.r ([4403760856526802950] ++ tail) = some tail from by
      intro tail
      rfl) suffix165
  | decide +kernel

theorem ok_root_2_5_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_2.l.v).add T4_5.r.v).add T5_4.l.v) T1_0.l T2_6.r T3_2.l T4_5.r T5_4.l suffix165 = some suffix165 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_2.l.v).add T4_5.r.v).add T5_4.l.v) T1_0.l T2_6.r T3_2.l T4_5.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix165
  | decide +kernel

theorem ok_root_2_5_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_2.l.v).add T4_5.r.v).add T5_4.r.v) T1_0.l T2_6.r T3_2.l T4_5.r T5_4.r suffix165 = some suffix165 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_2.l.v).add T4_5.r.v).add T5_4.r.v) T1_0.l T2_6.r T3_2.l T4_5.r T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix165
  | decide +kernel

theorem ok_root_2_5_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_2.r.v).add T4_5.l.v).add T5_4.l.v) T1_0.l T2_6.r T3_2.r T4_5.l T5_4.l suffix165 = some suffix165 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_2.r.v).add T4_5.l.v).add T5_4.l.v) T1_0.l T2_6.r T3_2.r T4_5.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix165
  | decide +kernel

theorem ok_root_2_5_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_2.r.v).add T4_5.l.v).add T5_4.r.v) T1_0.l T2_6.r T3_2.r T4_5.l T5_4.r suffix165 = some suffix166 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_2.r.v).add T4_5.l.v).add T5_4.r.v) T1_0.l T2_6.r T3_2.r T4_5.l T5_4.r ([4313486459099537414] ++ tail) = some tail from by
      intro tail
      rfl) suffix166
  | decide +kernel

theorem ok_root_2_5_4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_2.r.v).add T4_5.r.v).add T5_4.l.v) T1_0.l T2_6.r T3_2.r T4_5.r T5_4.l suffix166 = some suffix166 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_2.r.v).add T4_5.r.v).add T5_4.l.v) T1_0.l T2_6.r T3_2.r T4_5.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix166
  | decide +kernel

theorem ok_root_2_5_4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_2.r.v).add T4_5.r.v).add T5_4.r.v) T1_0.l T2_6.r T3_2.r T4_5.r T5_4.r suffix166 = some suffix166 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_2.r.v).add T4_5.r.v).add T5_4.r.v) T1_0.l T2_6.r T3_2.r T4_5.r T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix166
  | decide +kernel

theorem ok_root_2_5_4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.l.v).add T3_2.l.v).add T4_5.l.v).add T5_4.l.v) T1_0.r T2_6.l T3_2.l T4_5.l T5_4.l suffix166 = some suffix369 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.l.v).add T3_2.l.v).add T4_5.l.v).add T5_4.l.v) T1_0.r T2_6.l T3_2.l T4_5.l T5_4.l ([0, 5, 4133281373379106346, 3898968014309037530, 4368489484136804950, 3889467847599986658, 4138285336973285138, 4106270047842866658, 0, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 5, 4340483136606442326, 5, 4240888978493937154, 5, 4556770353526870790, 5, 0, 787, 787, 787, 787, 787, 787, 787, 787, 5, 0, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 539, 787, 539, 787, 539, 539, 787, 539, 787, 3519477881765894546, 0, 787, 787, 787, 787, 787, 787, 531, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 539, 787, 787, 787, 531, 787, 787, 787, 787, 787, 787, 787, 787, 0, 787, 787, 787, 539, 787, 531, 5, 787, 787, 787, 787, 787, 5, 787, 539, 539, 539, 539, 531, 539, 539, 539, 539, 539, 539, 0, 787, 787, 787, 787, 531, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 539, 539, 539, 539, 531, 531, 531, 539, 539, 787, 539, 539, 539, 787, 539, 539, 5, 5, 5, 3807778334914385986, 5, 0, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787] ++ tail) = some tail from by
      intro tail
      rfl) suffix369
  | decide +kernel

theorem ok_root_2_5_4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.l.v).add T3_2.l.v).add T4_5.l.v).add T5_4.r.v) T1_0.r T2_6.l T3_2.l T4_5.l T5_4.r suffix369 = some suffix540 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.l.v).add T3_2.l.v).add T4_5.l.v).add T5_4.r.v) T1_0.r T2_6.l T3_2.l T4_5.l T5_4.r ([0, 3647489094991529050, 3328156669461651870, 3485113217525155130, 2570477872966419906, 0, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 2499264703540286102, 4610996563190436558, 4305121915322511366, 4610908447490700046, 3530061253196178110, 4368225000504684550, 3399888584996880390, 3362746370640935018, 0, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 1931415327039284330, 0, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 2227601769379661818, 0, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 0, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 4033423564987176634, 4232396024909402862, 4240377818426382082, 3317508064035890610, 0, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 3485412285506076694] ++ tail) = some tail from by
      intro tail
      rfl) suffix540
  | decide +kernel

theorem ok_root_2_5_4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.l.v).add T3_2.l.v).add T4_5.r.v).add T5_4.l.v) T1_0.r T2_6.l T3_2.l T4_5.r T5_4.l suffix540 = some suffix599 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.l.v).add T3_2.l.v).add T4_5.r.v).add T5_4.l.v) T1_0.r T2_6.l T3_2.l T4_5.r T5_4.l ([0, 4160973486828819166, 3701957297070665966, 4350371124287255246, 3683942846598259086, 4539319428290367494, 3538645362115876330, 0, 787, 787, 787, 787, 539, 539, 539, 17, 539, 787, 3057943250205778198, 3718899495451235850, 0, 787, 787, 3765008554114949214, 787, 787, 787, 3665876474018578654, 787, 787, 787, 4395205068321247238, 787, 787, 787, 787, 787, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 3602554061775672190, 3057943198196720070, 3998078181759259502, 5, 4178275101998846790, 4124927321071628294] ++ tail) = some tail from by
      intro tail
      rfl) suffix599
  | decide +kernel

theorem ok_root_2_5_4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.l.v).add T3_2.l.v).add T4_5.r.v).add T5_4.r.v) T1_0.r T2_6.l T3_2.l T4_5.r T5_4.r suffix599 = some suffix691 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.l.v).add T3_2.l.v).add T4_5.r.v).add T5_4.r.v) T1_0.r T2_6.l T3_2.l T4_5.r T5_4.r ([0, 2976876778399866958, 2976876692173586670, 2382400704430108846, 3656463414862675974, 3048415214331953158, 0, 787, 787, 787, 787, 787, 787, 1688846285159846222, 0, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 539, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 0, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 2310344685797179686, 1661825506853794006, 3836598853550428166, 0, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 0, 787, 787, 787, 787, 787, 787, 787, 3273614058583629830, 2634040626343534598] ++ tail) = some tail from by
      intro tail
      rfl) suffix691
  | decide +kernel

theorem ok_root_2_5_4_b20_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_0.r.l T2_6.l.l T3_2.r.l T4_5.l.l T5_4.l.l suffix692 = some suffix693 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_0.r.l T2_6.l.l T3_2.r.l T4_5.l.l T5_4.l.l ([4105684609876891682] ++ tail) = some tail from by
      intro tail
      rfl) suffix693
  | decide +kernel

theorem ok_root_2_5_4_b20_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_0.r.l T2_6.l.l T3_2.r.l T4_5.l.l T5_4.l.r suffix693 = some suffix725 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_0.r.l T2_6.l.l T3_2.r.l T4_5.l.l T5_4.l.r ([0, 787, 787, 787, 787, 1079, 1079, 531, 787, 787, 787, 787, 787, 1079, 4610814196542894926, 787, 531, 787, 531, 531, 531, 531, 531, 531, 787, 787, 787, 787, 787, 787, 787, 787] ++ tail) = some tail from by
      intro tail
      rfl) suffix725
  | decide +kernel

theorem ok_root_2_5_4_b20_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_0.r.l T2_6.l.l T3_2.r.l T4_5.l.r T5_4.l.l suffix725 = some suffix726 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_0.r.l T2_6.l.l T3_2.r.l T4_5.l.r T5_4.l.l ([4412734835873813994] ++ tail) = some tail from by
      intro tail
      rfl) suffix726
  | decide +kernel

theorem ok_root_2_5_4_b20_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_0.r.l T2_6.l.l T3_2.r.l T4_5.l.r T5_4.l.r suffix726 = some suffix758 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_0.r.l T2_6.l.l T3_2.r.l T4_5.l.r T5_4.l.r ([0, 787, 787, 787, 787, 531, 787, 3773935948515647918, 3283122084282360286, 787, 787, 787, 787, 4611315736550912414, 787, 3855079752219689158, 531, 531, 531, 531, 531, 531, 531, 531, 787, 787, 787, 787, 531, 787, 787, 787] ++ tail) = some tail from by
      intro tail
      rfl) suffix758
  | decide +kernel

theorem ok_root_2_5_4_b20_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_0.r.l T2_6.l.l T3_2.r.r T4_5.l.l T5_4.l.l suffix758 = some suffix759 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_0.r.l T2_6.l.l T3_2.r.r T4_5.l.l T5_4.l.l ([4421024509943879786] ++ tail) = some tail from by
      intro tail
      rfl) suffix759
  | decide +kernel

theorem ok_root_2_5_4_b20_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_0.r.l T2_6.l.l T3_2.r.r T4_5.l.l T5_4.l.r suffix759 = some suffix770 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_0.r.l T2_6.l.l T3_2.r.r T4_5.l.l T5_4.l.r ([0, 1079, 531, 531, 531, 531, 531, 1079, 531, 1079, 1079] ++ tail) = some tail from by
      intro tail
      rfl) suffix770
  | decide +kernel

theorem ok_root_2_5_4_b20_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_0.r.l T2_6.l.l T3_2.r.r T4_5.l.r T5_4.l.l suffix770 = some suffix771 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_0.r.l T2_6.l.l T3_2.r.r T4_5.l.r T5_4.l.l ([4448816331672090194] ++ tail) = some tail from by
      intro tail
      rfl) suffix771
  | decide +kernel

theorem ok_root_2_5_4_b20_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_0.r.l T2_6.l.l T3_2.r.r T4_5.l.r T5_4.l.r suffix771 = some suffix789 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_0.r.l T2_6.l.l T3_2.r.r T4_5.l.r T5_4.l.r ([0, 531, 3283122058428727830, 1079, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531] ++ tail) = some tail from by
      intro tail
      rfl) suffix789
  | decide +kernel

theorem ok_root_2_5_4_b20_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_0.r.l T2_6.l.r T3_2.r.l T4_5.l.l T5_4.l.l suffix789 = some suffix790 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_0.r.l T2_6.l.r T3_2.r.l T4_5.l.l T5_4.l.l ([3979302594752288642] ++ tail) = some tail from by
      intro tail
      rfl) suffix790
  | decide +kernel

theorem ok_root_2_5_4_b20_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_0.r.l T2_6.l.r T3_2.r.l T4_5.l.l T5_4.l.r suffix790 = some suffix791 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_0.r.l T2_6.l.r T3_2.r.l T4_5.l.l T5_4.l.r ([4475076133162849778] ++ tail) = some tail from by
      intro tail
      rfl) suffix791
  | decide +kernel

theorem ok_root_2_5_4_b20_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_0.r.l T2_6.l.r T3_2.r.l T4_5.l.r T5_4.l.l suffix791 = some suffix792 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_0.r.l T2_6.l.r T3_2.r.l T4_5.l.r T5_4.l.l ([4213921187090142666] ++ tail) = some tail from by
      intro tail
      rfl) suffix792
  | decide +kernel

theorem ok_root_2_5_4_b20_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_0.r.l T2_6.l.r T3_2.r.l T4_5.l.r T5_4.l.r suffix792 = some suffix793 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_0.r.l T2_6.l.r T3_2.r.l T4_5.l.r T5_4.l.r ([4610804761208525622] ++ tail) = some tail from by
      intro tail
      rfl) suffix793
  | decide +kernel

theorem ok_root_2_5_4_b20_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_0.r.l T2_6.l.r T3_2.r.r T4_5.l.l T5_4.l.l suffix793 = some suffix793 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_0.r.l T2_6.l.r T3_2.r.r T4_5.l.l T5_4.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix793
  | decide +kernel

theorem ok_root_2_5_4_b20_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_0.r.l T2_6.l.r T3_2.r.r T4_5.l.l T5_4.l.r suffix793 = some suffix794 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_0.r.l T2_6.l.r T3_2.r.r T4_5.l.l T5_4.l.r ([4610148868666086914] ++ tail) = some tail from by
      intro tail
      rfl) suffix794
  | decide +kernel

theorem ok_root_2_5_4_b20_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_0.r.l T2_6.l.r T3_2.r.r T4_5.l.r T5_4.l.l suffix794 = some suffix794 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_0.r.l T2_6.l.r T3_2.r.r T4_5.l.r T5_4.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix794
  | decide +kernel

theorem ok_root_2_5_4_b20_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_0.r.l T2_6.l.r T3_2.r.r T4_5.l.r T5_4.l.r suffix794 = some suffix795 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_0.r.l T2_6.l.r T3_2.r.r T4_5.l.r T5_4.l.r ([4610778329648739222] ++ tail) = some tail from by
      intro tail
      rfl) suffix795
  | decide +kernel

theorem ok_root_2_5_4_b20_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_0.r.r T2_6.l.l T3_2.r.l T4_5.l.l T5_4.l.l suffix795 = some suffix796 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_0.r.r T2_6.l.l T3_2.r.l T4_5.l.l T5_4.l.l ([3663443553322801666] ++ tail) = some tail from by
      intro tail
      rfl) suffix796
  | decide +kernel

theorem ok_root_2_5_4_b20_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_0.r.r T2_6.l.l T3_2.r.l T4_5.l.l T5_4.l.r suffix796 = some suffix829 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_0.r.r T2_6.l.l T3_2.r.l T4_5.l.l T5_4.l.r ([0, 531, 531, 531, 531, 531, 531, 531, 531, 787, 787, 787, 787, 787, 787, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 787, 787, 531, 787, 531, 787, 531, 531] ++ tail) = some tail from by
      intro tail
      rfl) suffix829
  | decide +kernel

theorem ok_root_2_5_4_b20_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_0.r.r T2_6.l.l T3_2.r.l T4_5.l.r T5_4.l.l suffix829 = some suffix862 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_0.r.r T2_6.l.l T3_2.r.l T4_5.l.r T5_4.l.l ([0, 531, 531, 531, 531, 531, 531, 531, 531, 5, 787, 5, 787, 5, 531, 4195450143169844602, 531, 531, 531, 531, 531, 531, 531, 531, 531, 5, 531, 5, 539, 531, 531, 5, 531] ++ tail) = some tail from by
      intro tail
      rfl) suffix862
  | decide +kernel

theorem ok_root_2_5_4_b20_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_0.r.r T2_6.l.l T3_2.r.l T4_5.l.r T5_4.l.r suffix862 = some suffix895 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_0.r.r T2_6.l.l T3_2.r.l T4_5.l.r T5_4.l.r ([0, 531, 531, 531, 531, 531, 531, 531, 531, 531, 787, 787, 787, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531] ++ tail) = some tail from by
      intro tail
      rfl) suffix895
  | decide +kernel

theorem ok_root_2_5_4_b20_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_0.r.r T2_6.l.l T3_2.r.r T4_5.l.l T5_4.l.l suffix895 = some suffix896 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_0.r.r T2_6.l.l T3_2.r.r T4_5.l.l T5_4.l.l ([3879431591553931922] ++ tail) = some tail from by
      intro tail
      rfl) suffix896
  | decide +kernel

theorem ok_root_2_5_4_b20_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_0.r.r T2_6.l.l T3_2.r.r T4_5.l.l T5_4.l.r suffix896 = some suffix925 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_0.r.r T2_6.l.l T3_2.r.r T4_5.l.l T5_4.l.r ([0, 531, 531, 531, 531, 531, 531, 531, 531, 1079, 531, 531, 1079, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531] ++ tail) = some tail from by
      intro tail
      rfl) suffix925
  | decide +kernel

theorem ok_root_2_5_4_b20_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_0.r.r T2_6.l.l T3_2.r.r T4_5.l.r T5_4.l.l suffix925 = some suffix947 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_0.r.r T2_6.l.l T3_2.r.r T4_5.l.r T5_4.l.l ([0, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531] ++ tail) = some tail from by
      intro tail
      rfl) suffix947
  | decide +kernel

theorem ok_root_2_5_4_b20_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_0.r.r T2_6.l.l T3_2.r.r T4_5.l.r T5_4.l.r suffix947 = some suffix980 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_0.r.r T2_6.l.l T3_2.r.r T4_5.l.r T5_4.l.r ([0, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531] ++ tail) = some tail from by
      intro tail
      rfl) suffix980
  | decide +kernel

theorem ok_root_2_5_4_b20_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_0.r.r T2_6.l.r T3_2.r.l T4_5.l.l T5_4.l.l suffix980 = some suffix981 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_0.r.r T2_6.l.r T3_2.r.l T4_5.l.l T5_4.l.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix981
  | decide +kernel

theorem ok_root_2_5_4_b20_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_0.r.r T2_6.l.r T3_2.r.l T4_5.l.l T5_4.l.r suffix981 = some suffix982 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_0.r.r T2_6.l.r T3_2.r.l T4_5.l.l T5_4.l.r ([3951708813593155714] ++ tail) = some tail from by
      intro tail
      rfl) suffix982
  | decide +kernel

theorem ok_root_2_5_4_b20_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_0.r.r T2_6.l.r T3_2.r.l T4_5.l.r T5_4.l.l suffix982 = some suffix983 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_0.r.r T2_6.l.r T3_2.r.l T4_5.l.r T5_4.l.l ([3816953466585094066] ++ tail) = some tail from by
      intro tail
      rfl) suffix983
  | decide +kernel

theorem ok_root_2_5_4_b20_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_0.r.r T2_6.l.r T3_2.r.l T4_5.l.r T5_4.l.r suffix983 = some suffix1016 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_0.r.r T2_6.l.r T3_2.r.l T4_5.l.r T5_4.l.r ([0, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787] ++ tail) = some tail from by
      intro tail
      rfl) suffix1016
  | decide +kernel

theorem ok_root_2_5_4_b20_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_0.r.r T2_6.l.r T3_2.r.r T4_5.l.l T5_4.l.l suffix1016 = some suffix1017 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_0.r.r T2_6.l.r T3_2.r.r T4_5.l.l T5_4.l.l ([3807427057676196122] ++ tail) = some tail from by
      intro tail
      rfl) suffix1017
  | decide +kernel

theorem ok_root_2_5_4_b20_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_0.r.r T2_6.l.r T3_2.r.r T4_5.l.l T5_4.l.r suffix1017 = some suffix1018 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_0.r.r T2_6.l.r T3_2.r.r T4_5.l.l T5_4.l.r ([4176668866824378562] ++ tail) = some tail from by
      intro tail
      rfl) suffix1018
  | decide +kernel

theorem ok_root_2_5_4_b20_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_0.r.r T2_6.l.r T3_2.r.r T4_5.l.r T5_4.l.l suffix1018 = some suffix1019 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_0.r.r T2_6.l.r T3_2.r.r T4_5.l.r T5_4.l.l ([3969996804807727066] ++ tail) = some tail from by
      intro tail
      rfl) suffix1019
  | decide +kernel

theorem ok_root_2_5_4_b20_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_0.r.r T2_6.l.r T3_2.r.r T4_5.l.r T5_4.l.r suffix1019 = some suffix1046 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_0.r.r T2_6.l.r T3_2.r.r T4_5.l.r T5_4.l.r ([0, 1079, 787, 4483970721516622922, 787, 1079, 1079, 531, 787, 21, 787, 1079, 531, 531, 531, 531, 531, 531, 531, 531, 1079, 787, 4077863671588460178, 787, 1079, 1079, 1079] ++ tail) = some tail from by
      intro tail
      rfl) suffix1046
  | decide +kernel

theorem ok_root_2_5_4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.l.v).add T3_2.r.v).add T4_5.l.v).add T5_4.l.v) T1_0.r T2_6.l T3_2.r T4_5.l T5_4.l suffix691 = some suffix1046 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_6.l T3_2.r T4_5.l T5_4.l suffix692 = some suffix1046
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix795)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix789)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix758)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix725)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix693)
            · exact ok_root_2_5_4_b20_b0
            · exact ok_root_2_5_4_b20_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix726)
            · exact ok_root_2_5_4_b20_b2
            · exact ok_root_2_5_4_b20_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix770)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix759)
            · exact ok_root_2_5_4_b20_b4
            · exact ok_root_2_5_4_b20_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix771)
            · exact ok_root_2_5_4_b20_b6
            · exact ok_root_2_5_4_b20_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix793)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix791)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix790)
            · exact ok_root_2_5_4_b20_b8
            · exact ok_root_2_5_4_b20_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix792)
            · exact ok_root_2_5_4_b20_b10
            · exact ok_root_2_5_4_b20_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix794)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix793)
            · exact ok_root_2_5_4_b20_b12
            · exact ok_root_2_5_4_b20_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix794)
            · exact ok_root_2_5_4_b20_b14
            · exact ok_root_2_5_4_b20_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix980)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix895)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix829)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix796)
            · exact ok_root_2_5_4_b20_b16
            · exact ok_root_2_5_4_b20_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix862)
            · exact ok_root_2_5_4_b20_b18
            · exact ok_root_2_5_4_b20_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix925)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix896)
            · exact ok_root_2_5_4_b20_b20
            · exact ok_root_2_5_4_b20_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix947)
            · exact ok_root_2_5_4_b20_b22
            · exact ok_root_2_5_4_b20_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1016)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix982)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix981)
            · exact ok_root_2_5_4_b20_b24
            · exact ok_root_2_5_4_b20_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix983)
            · exact ok_root_2_5_4_b20_b26
            · exact ok_root_2_5_4_b20_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1018)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1017)
            · exact ok_root_2_5_4_b20_b28
            · exact ok_root_2_5_4_b20_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1019)
            · exact ok_root_2_5_4_b20_b30
            · exact ok_root_2_5_4_b20_b31

theorem ok_root_2_5_4_b21_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.r.l.v) T1_0.r.l T2_6.l.l T3_2.r.l T4_5.l.l T5_4.r.l suffix1047 = some suffix1048 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.r.l.v) T1_0.r.l T2_6.l.l T3_2.r.l T4_5.l.l T5_4.r.l ([3435371311224841706] ++ tail) = some tail from by
      intro tail
      rfl) suffix1048
  | decide +kernel

theorem ok_root_2_5_4_b21_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.r.r.v) T1_0.r.l T2_6.l.l T3_2.r.l T4_5.l.l T5_4.r.r suffix1048 = some suffix1049 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.r.r.v) T1_0.r.l T2_6.l.l T3_2.r.l T4_5.l.l T5_4.r.r ([2615403917934831162] ++ tail) = some tail from by
      intro tail
      rfl) suffix1049
  | decide +kernel

theorem ok_root_2_5_4_b21_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.r.l.v) T1_0.r.l T2_6.l.l T3_2.r.l T4_5.l.r T5_4.r.l suffix1049 = some suffix1050 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.r.l.v) T1_0.r.l T2_6.l.l T3_2.r.l T4_5.l.r T5_4.r.l ([3598372148480767034] ++ tail) = some tail from by
      intro tail
      rfl) suffix1050
  | decide +kernel

theorem ok_root_2_5_4_b21_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.r.r.v) T1_0.r.l T2_6.l.l T3_2.r.l T4_5.l.r T5_4.r.r suffix1050 = some suffix1051 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.r.r.v) T1_0.r.l T2_6.l.l T3_2.r.l T4_5.l.r T5_4.r.r ([2589169570085458806] ++ tail) = some tail from by
      intro tail
      rfl) suffix1051
  | decide +kernel

theorem ok_root_2_5_4_b21_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.r.l.v) T1_0.r.l T2_6.l.l T3_2.r.r T4_5.l.l T5_4.r.l suffix1051 = some suffix1052 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.r.l.v) T1_0.r.l T2_6.l.l T3_2.r.r T4_5.l.l T5_4.r.l ([3417180990628685426] ++ tail) = some tail from by
      intro tail
      rfl) suffix1052
  | decide +kernel

theorem ok_root_2_5_4_b21_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.r.r.v) T1_0.r.l T2_6.l.l T3_2.r.r T4_5.l.l T5_4.r.r suffix1052 = some suffix1053 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.r.r.v) T1_0.r.l T2_6.l.l T3_2.r.r T4_5.l.l T5_4.r.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1053
  | decide +kernel

theorem ok_root_2_5_4_b21_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.r.l.v) T1_0.r.l T2_6.l.l T3_2.r.r T4_5.l.r T5_4.r.l suffix1053 = some suffix1054 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.r.l.v) T1_0.r.l T2_6.l.l T3_2.r.r T4_5.l.r T5_4.r.l ([3575854106770219846] ++ tail) = some tail from by
      intro tail
      rfl) suffix1054
  | decide +kernel

theorem ok_root_2_5_4_b21_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.r.r.v) T1_0.r.l T2_6.l.l T3_2.r.r T4_5.l.r T5_4.r.r suffix1054 = some suffix1055 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.r.r.v) T1_0.r.l T2_6.l.l T3_2.r.r T4_5.l.r T5_4.r.r ([2715120825860781106] ++ tail) = some tail from by
      intro tail
      rfl) suffix1055
  | decide +kernel

theorem ok_root_2_5_4_b21_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.r.l.v) T1_0.r.l T2_6.l.r T3_2.r.l T4_5.l.l T5_4.r.l suffix1055 = some suffix1056 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.r.l.v) T1_0.r.l T2_6.l.r T3_2.r.l T4_5.l.l T5_4.r.l ([4610793960633103206] ++ tail) = some tail from by
      intro tail
      rfl) suffix1056
  | decide +kernel

theorem ok_root_2_5_4_b21_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.r.r.v) T1_0.r.l T2_6.l.r T3_2.r.l T4_5.l.l T5_4.r.r suffix1056 = some suffix1057 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.r.r.v) T1_0.r.l T2_6.l.r T3_2.r.l T4_5.l.l T5_4.r.r ([3462313744554812286] ++ tail) = some tail from by
      intro tail
      rfl) suffix1057
  | decide +kernel

theorem ok_root_2_5_4_b21_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.r.l.v) T1_0.r.l T2_6.l.r T3_2.r.l T4_5.l.r T5_4.r.l suffix1057 = some suffix1058 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.r.l.v) T1_0.r.l T2_6.l.r T3_2.r.l T4_5.l.r T5_4.r.l ([4503394432784252934] ++ tail) = some tail from by
      intro tail
      rfl) suffix1058
  | decide +kernel

theorem ok_root_2_5_4_b21_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.r.r.v) T1_0.r.l T2_6.l.r T3_2.r.l T4_5.l.r T5_4.r.r suffix1058 = some suffix1059 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.r.r.v) T1_0.r.l T2_6.l.r T3_2.r.l T4_5.l.r T5_4.r.r ([3503541513041264646] ++ tail) = some tail from by
      intro tail
      rfl) suffix1059
  | decide +kernel

theorem ok_root_2_5_4_b21_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.r.l.v) T1_0.r.l T2_6.l.r T3_2.r.r T4_5.l.l T5_4.r.l suffix1059 = some suffix1060 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.r.l.v) T1_0.r.l T2_6.l.r T3_2.r.r T4_5.l.l T5_4.r.l ([4610670651895923662] ++ tail) = some tail from by
      intro tail
      rfl) suffix1060
  | decide +kernel

theorem ok_root_2_5_4_b21_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.r.r.v) T1_0.r.l T2_6.l.r T3_2.r.r T4_5.l.l T5_4.r.r suffix1060 = some suffix1061 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.r.r.v) T1_0.r.l T2_6.l.r T3_2.r.r T4_5.l.l T5_4.r.r ([3435125020847186978] ++ tail) = some tail from by
      intro tail
      rfl) suffix1061
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay00_06
