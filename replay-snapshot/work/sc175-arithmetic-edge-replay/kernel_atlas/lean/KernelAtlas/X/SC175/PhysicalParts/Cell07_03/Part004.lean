import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell07_03.Part003

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay07_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_3_3_1 : run_root_3_3 T5_1 suffix3258 = some suffix3258 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_3 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3258
  | decide +kernel

theorem ok_root_3_3_2 : run_root_3_3 T5_2 suffix3258 = some suffix3258 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_3 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3258
  | decide +kernel

theorem ok_root_3_3_3 : run_root_3_3 T5_3 suffix3258 = some suffix3258 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_3 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3258
  | decide +kernel

theorem ok_root_3_3_4 : run_root_3_3 T5_4 suffix3258 = some suffix3258 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_3 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3258
  | decide +kernel

theorem ok_root_3_3_5 : run_root_3_3 T5_5 suffix3258 = some suffix3260 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_3 T5_5 ([0, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix3260
  | decide +kernel

theorem ok_root_3_3_6 : run_root_3_3 T5_6 suffix3260 = some suffix3444 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_3 T5_6 ([0, 701113549487475714, 0, 9, 1974401289226684698, 691869061879720842, 1488575221726189882, 0, 610233252684033806, 0, 1632022456487529362, 2810949850809059538, 1982793294871923742, 3440846868892936290, 9, 3806526422352532302, 0, 9, 7603307873250694, 9, 7339794382163774, 9, 7603106403708438, 9, 9, 9, 9, 0, 1024625604506938382, 2136170519465830730, 421679575595633790, 1452432187167025554, 9, 1704281931168664202, 0, 267, 267, 267, 751, 9, 751, 751, 751, 267, 267, 267, 219, 267, 267, 751, 751, 267, 267, 267, 267, 9, 751, 267, 267, 267, 267, 267, 267, 267, 267, 0, 751, 219, 219, 219, 751, 751, 751, 751, 219, 219, 219, 219, 751, 751, 751, 751, 267, 751, 219, 219, 751, 751, 751, 751, 267, 219, 219, 219, 267, 751, 751, 751, 0, 751, 219, 7541542384496094, 751, 751, 751, 7365890838597206, 751, 751, 219, 751, 219, 751, 751, 751, 751, 9, 751, 7726289992150238, 268856032089754586, 9, 751, 9, 751, 147, 219, 7778847842299134, 219, 9, 751, 9, 751, 0, 219, 219, 219, 219, 751, 751, 751, 751, 219, 219, 219, 219, 751, 219, 751, 219, 219, 219, 219, 219, 751, 751, 751, 751, 219, 219, 219, 219, 751, 219, 751, 219, 1478741748072238454, 2702634761333312274, 736386363542572526, 1829925615955405730, 9, 2470043203834992202, 9, 1966141186648643282, 1740908570455533738, 3046231303024743514, 1079406954590296474, 2308423382623393082, 9, 9, 2235855902952519690, 9, 2496668586570591058, 3245066414560617786, 9, 2668895795888076362] ++ tail) = some tail from by
      intro tail
      rfl) suffix3444
  | decide +kernel

theorem ok_root_3_3_7 : run_root_3_3 T5_7 suffix3444 = some suffix3562 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_3 T5_7 ([0, 3117664752415585166, 4373003567236858766, 0, 3724714382277719178, 4427046539570180470, 0, 2739468014141576794, 263, 263, 263, 2649255370004944818, 2316516462513272722, 3126636741528122610, 219, 263, 219, 263, 751, 3823626448304075954, 751, 263, 2847958664700540082, 3743682486647894350, 2542179808091722930, 3352467049774313870, 2442889673265526330, 219, 4085758026252808230, 219, 3609075295702741150, 2910622271908722106, 3833240216990904990, 2559860178404455882, 3442073201469665950, 4238625026992713734, 2784288428826728362, 4111794856810632038, 0, 751, 4084772908103599282, 219, 219, 751, 751, 751, 219, 751, 219, 219, 751, 751, 751, 751, 4282931823223558838, 4589176143209558350, 219, 219, 751, 751, 219, 4607304487771472270, 219, 219, 751, 751, 751, 4553146913228866014, 0, 219, 219, 219, 219, 751, 751, 751, 751, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 751, 751, 219, 751, 219, 219, 219, 219, 219, 219, 219, 219, 4535738972549427206, 3643420427497678762, 3508321697628469138, 4183851979294884874, 3743814410863210870, 3190610111898792414, 3807233344945172486, 4265998468142256134, 4229977974204846086, 3762417259125862406, 3942314550891032582, 4166207487893640038, 3442064259347518474, 4499745895570370566, 4292342282817261574, 3760513527177296218, 3915838713426055174] ++ tail) = some tail from by
      intro tail
      rfl) suffix3562
  | decide +kernel

theorem ok_root_3_3_8 : run_root_3_3 T5_8 suffix3562 = some suffix3562 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_3 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3562
  | decide +kernel

theorem ok_root_3_3_9 : run_root_3_3 T5_9 suffix3562 = some suffix3562 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_3 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3562
  | decide +kernel

theorem ok_root_3_3_10 : run_root_3_3 T5_10 suffix3562 = some suffix3562 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_3 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3562
  | decide +kernel

theorem ok_root_3_3_11 : run_root_3_3 T5_11 suffix3562 = some suffix3562 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_3 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3562
  | decide +kernel

theorem ok_root_3_3 : run_root_3 T4_3 suffix3258 = some suffix3562 := by
  have h12 : allH [] run_root_3_3 suffix3562 = some suffix3562 := rfl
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
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_3.v).add T3_3.v).add T4_4.v).add v.v) T1_7 T2_3 T3_3 T4_4 v

theorem ok_root_3_4_0 : run_root_3_4 T5_0 suffix3562 = some suffix3562 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_4 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3562
  | decide +kernel

theorem ok_root_3_4_1 : run_root_3_4 T5_1 suffix3562 = some suffix3562 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_4 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3562
  | decide +kernel

theorem ok_root_3_4_2 : run_root_3_4 T5_2 suffix3562 = some suffix3562 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_4 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3562
  | decide +kernel

theorem ok_root_3_4_3 : run_root_3_4 T5_3 suffix3562 = some suffix3562 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_4 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3562
  | decide +kernel

theorem ok_root_3_4_4 : run_root_3_4 T5_4 suffix3562 = some suffix3562 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_4 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3562
  | decide +kernel

theorem ok_root_3_4_5 : run_root_3_4 T5_5 suffix3562 = some suffix3563 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_4 T5_5 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3563
  | decide +kernel

theorem ok_root_3_4_6 : run_root_3_4 T5_6 suffix3563 = some suffix3714 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_4 T5_6 ([0, 7770313239317654, 430950451483122258, 7813963487230578, 7897560184909310, 0, 7770296076217494, 800139913192462810, 7897440404122646, 89234869069494858, 421732145995443366, 1173446229903755954, 7743834707315934, 638045386425113322, 7822742391319838, 0, 219, 219, 859, 859, 751, 751, 859, 751, 219, 219, 751, 219, 751, 219, 751, 751, 219, 219, 859, 219, 751, 751, 859, 859, 219, 219, 219, 219, 751, 219, 751, 751, 7985032377977974, 0, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 43465047567535718, 0, 751, 751, 859, 751, 751, 751, 538544458898779358, 859, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 628950402333657906, 859, 9, 751, 9, 9, 751, 751, 751, 751, 751, 751, 751, 751, 7717214893993326, 277898042054622278, 602236500321573498, 1453205569043625818, 908722763814492146, 9, 1142439611158747458, 404363740632513170, 1561555473524332050, 8310538655431466, 783140351039764226, 9, 1641952227603224746, 9, 1061497782779877714, 0, 8336695283251778, 62063754903640922, 8538370262391442, 7848813027519694, 8072958395407362, 189069356951402546, 431481743233006106, 9, 0, 1024985612961172266, 9, 1425093852744305718, 9, 835755311018921062, 9, 9, 791035385683786862, 1570615294727026030, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix3714
  | decide +kernel

theorem ok_root_3_4_7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_3.l.v).add T4_4.l.v).add T5_7.l.v) T1_7.l T2_3.l T3_3.l T4_4.l T5_7.l suffix3715 = some suffix3720 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_3.l.v).add T4_4.l.v).add T5_7.l.v) T1_7.l T2_3.l T3_3.l T4_4.l T5_7.l ([0, 2056125218266207594, 3316552263123595478, 1480350140311983482, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix3720
  | decide +kernel

theorem ok_root_3_4_7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_3.l.v).add T4_4.l.v).add T5_7.r.v) T1_7.l T2_3.l T3_3.l T4_4.l T5_7.r suffix3720 = some suffix3721 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_3.l.v).add T4_4.l.v).add T5_7.r.v) T1_7.l T2_3.l T3_3.l T4_4.l T5_7.r ([3451343207109718022] ++ tail) = some tail from by
      intro tail
      rfl) suffix3721
  | decide +kernel

theorem ok_root_3_4_7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_3.l.v).add T4_4.r.v).add T5_7.l.v) T1_7.l T2_3.l T3_3.l T4_4.r T5_7.l suffix3721 = some suffix3722 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_3.l.v).add T4_4.r.v).add T5_7.l.v) T1_7.l T2_3.l T3_3.l T4_4.r T5_7.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3722
  | decide +kernel

theorem ok_root_3_4_7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_3.l.v).add T4_4.r.v).add T5_7.r.v) T1_7.l T2_3.l T3_3.l T4_4.r T5_7.r suffix3722 = some suffix3723 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_3.l.v).add T4_4.r.v).add T5_7.r.v) T1_7.l T2_3.l T3_3.l T4_4.r T5_7.r ([2983768697555906582] ++ tail) = some tail from by
      intro tail
      rfl) suffix3723
  | decide +kernel

theorem ok_root_3_4_7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_3.r.v).add T4_4.l.v).add T5_7.l.v) T1_7.l T2_3.l T3_3.r T4_4.l T5_7.l suffix3723 = some suffix3723 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_3.r.v).add T4_4.l.v).add T5_7.l.v) T1_7.l T2_3.l T3_3.r T4_4.l T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3723
  | decide +kernel

theorem ok_root_3_4_7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_3.r.v).add T4_4.l.v).add T5_7.r.v) T1_7.l T2_3.l T3_3.r T4_4.l T5_7.r suffix3723 = some suffix3723 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_3.r.v).add T4_4.l.v).add T5_7.r.v) T1_7.l T2_3.l T3_3.r T4_4.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3723
  | decide +kernel

theorem ok_root_3_4_7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_3.r.v).add T4_4.r.v).add T5_7.l.v) T1_7.l T2_3.l T3_3.r T4_4.r T5_7.l suffix3723 = some suffix3724 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_3.r.v).add T4_4.r.v).add T5_7.l.v) T1_7.l T2_3.l T3_3.r T4_4.r T5_7.l ([1443758427699165210] ++ tail) = some tail from by
      intro tail
      rfl) suffix3724
  | decide +kernel

theorem ok_root_3_4_7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_3.r.v).add T4_4.r.v).add T5_7.r.v) T1_7.l T2_3.l T3_3.r T4_4.r T5_7.r suffix3724 = some suffix3724 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_3.r.v).add T4_4.r.v).add T5_7.r.v) T1_7.l T2_3.l T3_3.r T4_4.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3724
  | decide +kernel

theorem ok_root_3_4_7_b8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.l T2_3.r.l T3_3.l.l T4_4.l.l T5_7.l.l suffix3725 = some suffix3758 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.l T2_3.r.l T3_3.l.l T4_4.l.l T5_7.l.l ([0, 263, 263, 859, 263, 1992749578494203762, 263, 859, 859, 263, 263, 263, 263, 859, 263, 859, 263, 2236374576088757434, 2983681680180507118, 1903530149840557266, 2641847586851385942, 2173069296471086650, 2839302974159516590, 1885208145773016650, 5, 859, 859, 859, 859, 859, 3055361407064191646, 859, 859] ++ tail) = some tail from by
      intro tail
      rfl) suffix3758
  | decide +kernel

theorem ok_root_3_4_7_b8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.l T2_3.r.l T3_3.l.l T4_4.l.l T5_7.l.r suffix3758 = some suffix3759 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.l T2_3.r.l T3_3.l.l T4_4.l.l T5_7.l.r ([3636175543537160198] ++ tail) = some tail from by
      intro tail
      rfl) suffix3759
  | decide +kernel

theorem ok_root_3_4_7_b8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.l T2_3.r.l T3_3.l.l T4_4.l.r T5_7.l.l suffix3759 = some suffix3788 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.l T2_3.r.l T3_3.l.l T4_4.l.r T5_7.l.l ([0, 859, 859, 859, 859, 859, 859, 859, 859, 859, 263, 859, 859, 859, 859, 859, 859, 859, 5, 5, 5, 859, 859, 859, 859, 859, 859, 859, 859] ++ tail) = some tail from by
      intro tail
      rfl) suffix3788
  | decide +kernel

theorem ok_root_3_4_7_b8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.l T2_3.r.l T3_3.l.l T4_4.l.r T5_7.l.r suffix3788 = some suffix3789 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.l T2_3.r.l T3_3.l.l T4_4.l.r T5_7.l.r ([3011027789387133134] ++ tail) = some tail from by
      intro tail
      rfl) suffix3789
  | decide +kernel

theorem ok_root_3_4_7_b8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.l T2_3.r.l T3_3.l.r T4_4.l.l T5_7.l.l suffix3789 = some suffix3790 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.l T2_3.r.l T3_3.l.r T4_4.l.l T5_7.l.l ([2163666419059095458] ++ tail) = some tail from by
      intro tail
      rfl) suffix3790
  | decide +kernel

theorem ok_root_3_4_7_b8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.l T2_3.r.l T3_3.l.r T4_4.l.l T5_7.l.r suffix3790 = some suffix3791 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.l T2_3.r.l T3_3.l.r T4_4.l.l T5_7.l.r ([3545396327892382406] ++ tail) = some tail from by
      intro tail
      rfl) suffix3791
  | decide +kernel

theorem ok_root_3_4_7_b8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.l T2_3.r.l T3_3.l.r T4_4.l.r T5_7.l.l suffix3791 = some suffix3792 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.l T2_3.r.l T3_3.l.r T4_4.l.r T5_7.l.l ([1578936922703198138] ++ tail) = some tail from by
      intro tail
      rfl) suffix3792
  | decide +kernel

theorem ok_root_3_4_7_b8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.l T2_3.r.l T3_3.l.r T4_4.l.r T5_7.l.r suffix3792 = some suffix3793 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.l T2_3.r.l T3_3.l.r T4_4.l.r T5_7.l.r ([2803370414800106326] ++ tail) = some tail from by
      intro tail
      rfl) suffix3793
  | decide +kernel

theorem ok_root_3_4_7_b8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.l T2_3.r.r T3_3.l.l T4_4.l.l T5_7.l.l suffix3793 = some suffix3826 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.l T2_3.r.r T3_3.l.l T4_4.l.l T5_7.l.l ([0, 219, 219, 219, 263, 751, 263, 751, 263, 219, 219, 219, 219, 219, 219, 751, 751, 219, 219, 219, 219, 751, 751, 859, 859, 219, 219, 219, 219, 219, 219, 219, 219] ++ tail) = some tail from by
      intro tail
      rfl) suffix3826
  | decide +kernel

theorem ok_root_3_4_7_b8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.l T2_3.r.r T3_3.l.l T4_4.l.l T5_7.l.r suffix3826 = some suffix3859 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.l T2_3.r.r T3_3.l.l T4_4.l.l T5_7.l.r ([0, 263, 263, 263, 263, 263, 263, 263, 263, 219, 263, 219, 263, 263, 263, 263, 263, 219, 263, 263, 263, 859, 3996164386849337350, 859, 263, 219, 219, 219, 263, 219, 4095225763496030214, 751, 859] ++ tail) = some tail from by
      intro tail
      rfl) suffix3859
  | decide +kernel

theorem ok_root_3_4_7_b8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.l T2_3.r.r T3_3.l.l T4_4.l.r T5_7.l.l suffix3859 = some suffix3892 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.l T2_3.r.r T3_3.l.l T4_4.l.r T5_7.l.l ([0, 859, 263, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 751, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 219, 219, 859, 859, 859, 859, 859, 859] ++ tail) = some tail from by
      intro tail
      rfl) suffix3892
  | decide +kernel

theorem ok_root_3_4_7_b8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.l T2_3.r.r T3_3.l.l T4_4.l.r T5_7.l.r suffix3892 = some suffix3925 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.l T2_3.r.r T3_3.l.l T4_4.l.r T5_7.l.r ([0, 263, 263, 859, 263, 263, 263, 859, 859, 263, 263, 859, 859, 263, 263, 859, 859, 859, 263, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859] ++ tail) = some tail from by
      intro tail
      rfl) suffix3925
  | decide +kernel

theorem ok_root_3_4_7_b8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.l T2_3.r.r T3_3.l.r T4_4.l.l T5_7.l.l suffix3925 = some suffix3958 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.l T2_3.r.r T3_3.l.r T4_4.l.l T5_7.l.l ([0, 751, 751, 751, 751, 751, 751, 751, 859, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 859, 751, 751, 859, 859, 751, 751, 751, 751, 751, 751, 751, 751] ++ tail) = some tail from by
      intro tail
      rfl) suffix3958
  | decide +kernel

theorem ok_root_3_4_7_b8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.l T2_3.r.r T3_3.l.r T4_4.l.l T5_7.l.r suffix3958 = some suffix3989 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.l T2_3.r.r T3_3.l.r T4_4.l.l T5_7.l.r ([0, 751, 4607339894782120062, 859, 263, 3859593621040125162, 859, 1107, 751, 751, 751, 859, 751, 751, 751, 859, 3995659602443104478, 4256788843002081286, 859, 859, 3743159359630979918, 859, 1107, 751, 751, 751, 859, 751, 751, 751, 859] ++ tail) = some tail from by
      intro tail
      rfl) suffix3989
  | decide +kernel

theorem ok_root_3_4_7_b8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.l T2_3.r.r T3_3.l.r T4_4.l.r T5_7.l.l suffix3989 = some suffix4022 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.l T2_3.r.r T3_3.l.r T4_4.l.r T5_7.l.l ([0, 859, 859, 859, 859, 859, 859, 859, 859, 751, 751, 859, 859, 751, 751, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 751, 751, 859, 859, 751, 751, 859, 859] ++ tail) = some tail from by
      intro tail
      rfl) suffix4022
  | decide +kernel

theorem ok_root_3_4_7_b8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.l T2_3.r.r T3_3.l.r T4_4.l.r T5_7.l.r suffix4022 = some suffix4055 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.l T2_3.r.r T3_3.l.r T4_4.l.r T5_7.l.r ([0, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859] ++ tail) = some tail from by
      intro tail
      rfl) suffix4055
  | decide +kernel

theorem ok_root_3_4_7_b8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.r T2_3.r.l T3_3.l.l T4_4.l.l T5_7.l.l suffix4055 = some suffix4056 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.r T2_3.r.l T3_3.l.l T4_4.l.l T5_7.l.l ([2623824606762365574] ++ tail) = some tail from by
      intro tail
      rfl) suffix4056
  | decide +kernel

theorem ok_root_3_4_7_b8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.r T2_3.r.l T3_3.l.l T4_4.l.l T5_7.l.r suffix4056 = some suffix4057 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.r T2_3.r.l T3_3.l.l T4_4.l.l T5_7.l.r ([3483536743754158086] ++ tail) = some tail from by
      intro tail
      rfl) suffix4057
  | decide +kernel

theorem ok_root_3_4_7_b8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.r T2_3.r.l T3_3.l.l T4_4.l.r T5_7.l.l suffix4057 = some suffix4058 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.r T2_3.r.l T3_3.l.l T4_4.l.r T5_7.l.l ([2092927178411864934] ++ tail) = some tail from by
      intro tail
      rfl) suffix4058
  | decide +kernel

theorem ok_root_3_4_7_b8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.r T2_3.r.l T3_3.l.l T4_4.l.r T5_7.l.r suffix4058 = some suffix4059 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.r T2_3.r.l T3_3.l.l T4_4.l.r T5_7.l.r ([3164317328150089734] ++ tail) = some tail from by
      intro tail
      rfl) suffix4059
  | decide +kernel

theorem ok_root_3_4_7_b8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.r T2_3.r.l T3_3.l.r T4_4.l.l T5_7.l.l suffix4059 = some suffix4060 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.r T2_3.r.l T3_3.l.r T4_4.l.l T5_7.l.l ([2416228367423002066] ++ tail) = some tail from by
      intro tail
      rfl) suffix4060
  | decide +kernel

theorem ok_root_3_4_7_b8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.r T2_3.r.l T3_3.l.r T4_4.l.l T5_7.l.r suffix4060 = some suffix4060 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.r T2_3.r.l T3_3.l.r T4_4.l.l T5_7.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4060
  | decide +kernel

theorem ok_root_3_4_7_b8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.r T2_3.r.l T3_3.l.r T4_4.l.r T5_7.l.l suffix4060 = some suffix4061 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.r T2_3.r.l T3_3.l.r T4_4.l.r T5_7.l.l ([1948355108600952362] ++ tail) = some tail from by
      intro tail
      rfl) suffix4061
  | decide +kernel

theorem ok_root_3_4_7_b8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.r T2_3.r.l T3_3.l.r T4_4.l.r T5_7.l.r suffix4061 = some suffix4062 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.r T2_3.r.l T3_3.l.r T4_4.l.r T5_7.l.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix4062
  | decide +kernel

theorem ok_root_3_4_7_b8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.r T2_3.r.r T3_3.l.l T4_4.l.l T5_7.l.l suffix4062 = some suffix4063 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.r T2_3.r.r T3_3.l.l T4_4.l.l T5_7.l.l ([3074175172689785094] ++ tail) = some tail from by
      intro tail
      rfl) suffix4063
  | decide +kernel

theorem ok_root_3_4_7_b8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.r T2_3.r.r T3_3.l.l T4_4.l.l T5_7.l.r suffix4063 = some suffix4064 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.r T2_3.r.r T3_3.l.l T4_4.l.l T5_7.l.r ([3645639495941427206] ++ tail) = some tail from by
      intro tail
      rfl) suffix4064
  | decide +kernel

theorem ok_root_3_4_7_b8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.r T2_3.r.r T3_3.l.l T4_4.l.r T5_7.l.l suffix4064 = some suffix4065 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.r T2_3.r.r T3_3.l.l T4_4.l.r T5_7.l.l ([2453293626822750774] ++ tail) = some tail from by
      intro tail
      rfl) suffix4065
  | decide +kernel

theorem ok_root_3_4_7_b8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.r T2_3.r.r T3_3.l.l T4_4.l.r T5_7.l.r suffix4065 = some suffix4066 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.r T2_3.r.r T3_3.l.l T4_4.l.r T5_7.l.r ([3353441626578751494] ++ tail) = some tail from by
      intro tail
      rfl) suffix4066
  | decide +kernel

theorem ok_root_3_4_7_b8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.r T2_3.r.r T3_3.l.r T4_4.l.l T5_7.l.l suffix4066 = some suffix4067 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.r T2_3.r.r T3_3.l.r T4_4.l.l T5_7.l.l ([2767350697014596762] ++ tail) = some tail from by
      intro tail
      rfl) suffix4067
  | decide +kernel

theorem ok_root_3_4_7_b8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.r T2_3.r.r T3_3.l.r T4_4.l.l T5_7.l.r suffix4067 = some suffix4068 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.r T2_3.r.r T3_3.l.r T4_4.l.l T5_7.l.r ([3879185376841035902] ++ tail) = some tail from by
      intro tail
      rfl) suffix4068
  | decide +kernel

theorem ok_root_3_4_7_b8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.r T2_3.r.r T3_3.l.r T4_4.l.r T5_7.l.l suffix4068 = some suffix4069 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.r T2_3.r.r T3_3.l.r T4_4.l.r T5_7.l.l ([2119570784400626986] ++ tail) = some tail from by
      intro tail
      rfl) suffix4069
  | decide +kernel

theorem ok_root_3_4_7_b8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.r T2_3.r.r T3_3.l.r T4_4.l.r T5_7.l.r suffix4069 = some suffix4070 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.r T2_3.r.r T3_3.l.r T4_4.l.r T5_7.l.r ([3244960166373749094] ++ tail) = some tail from by
      intro tail
      rfl) suffix4070
  | decide +kernel

theorem ok_root_3_4_7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.r.v).add T3_3.l.v).add T4_4.l.v).add T5_7.l.v) T1_7.l T2_3.r T3_3.l T4_4.l T5_7.l suffix3724 = some suffix4070 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_3.r T3_3.l T4_4.l T5_7.l suffix3725 = some suffix4070
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4055)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3793)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3789)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3759)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3758)
            · exact ok_root_3_4_7_b8_b0
            · exact ok_root_3_4_7_b8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3788)
            · exact ok_root_3_4_7_b8_b2
            · exact ok_root_3_4_7_b8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3791)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3790)
            · exact ok_root_3_4_7_b8_b4
            · exact ok_root_3_4_7_b8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3792)
            · exact ok_root_3_4_7_b8_b6
            · exact ok_root_3_4_7_b8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3925)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3859)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3826)
            · exact ok_root_3_4_7_b8_b8
            · exact ok_root_3_4_7_b8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3892)
            · exact ok_root_3_4_7_b8_b10
            · exact ok_root_3_4_7_b8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3989)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3958)
            · exact ok_root_3_4_7_b8_b12
            · exact ok_root_3_4_7_b8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4022)
            · exact ok_root_3_4_7_b8_b14
            · exact ok_root_3_4_7_b8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4062)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4059)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4057)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4056)
            · exact ok_root_3_4_7_b8_b16
            · exact ok_root_3_4_7_b8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4058)
            · exact ok_root_3_4_7_b8_b18
            · exact ok_root_3_4_7_b8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4060)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4060)
            · exact ok_root_3_4_7_b8_b20
            · exact ok_root_3_4_7_b8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4061)
            · exact ok_root_3_4_7_b8_b22
            · exact ok_root_3_4_7_b8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4066)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4064)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4063)
            · exact ok_root_3_4_7_b8_b24
            · exact ok_root_3_4_7_b8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4065)
            · exact ok_root_3_4_7_b8_b26
            · exact ok_root_3_4_7_b8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4068)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4067)
            · exact ok_root_3_4_7_b8_b28
            · exact ok_root_3_4_7_b8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4069)
            · exact ok_root_3_4_7_b8_b30
            · exact ok_root_3_4_7_b8_b31

theorem ok_root_3_4_7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.r.v).add T3_3.l.v).add T4_4.l.v).add T5_7.r.v) T1_7.l T2_3.r T3_3.l T4_4.l T5_7.r suffix4070 = some suffix4086 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.r.v).add T3_3.l.v).add T4_4.l.v).add T5_7.r.v) T1_7.l T2_3.r T3_3.l T4_4.l T5_7.r ([0, 3843173666413572102, 3537509004370104326, 3681105832117792854, 3996269322270175238, 3942190925382627334, 3699646992313962502, 3744507169990840326, 4526626134103273478, 3960196690152878086, 3978140634496659462, 3465680160189616134, 3744516317910470662, 3564767813412769798, 4023150714384117766, 3717503670279720966] ++ tail) = some tail from by
      intro tail
      rfl) suffix4086
  | decide +kernel

theorem ok_root_3_4_7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.r.v).add T3_3.l.v).add T4_4.r.v).add T5_7.l.v) T1_7.l T2_3.r T3_3.l T4_4.r T5_7.l suffix4086 = some suffix4201 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.r.v).add T3_3.l.v).add T4_4.r.v).add T5_7.l.v) T1_7.l T2_3.r T3_3.l T4_4.r T5_7.l ([0, 999136876889634274, 2453179063271944662, 5, 962603077003450370, 5, 5, 1161547007060342114, 0, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 621492794451531434, 2192580381406917230, 0, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 0, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 197803679963674890, 1822934325172106402, 5, 5, 5, 1904307016000598894, 3029727291518218246, 5, 1498658529475556866, 2696118699609289302, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix4201
  | decide +kernel

theorem ok_root_3_4_7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.r.v).add T3_3.l.v).add T4_4.r.v).add T5_7.r.v) T1_7.l T2_3.r T3_3.l T4_4.r T5_7.r suffix4201 = some suffix4218 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.r.v).add T3_3.l.v).add T4_4.r.v).add T5_7.r.v) T1_7.l T2_3.r T3_3.l T4_4.r T5_7.r ([0, 5, 5, 3425463482814468102, 3573765838952935430, 3119763464692609030, 5, 3416087409614385278, 3681491984930508806, 5, 5, 3398512481268199430, 1, 5, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix4218
  | decide +kernel

theorem ok_root_3_4_7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.r.v).add T3_3.r.v).add T4_4.l.v).add T5_7.l.v) T1_7.l T2_3.r T3_3.r T4_4.l T5_7.l suffix4218 = some suffix4231 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.r.v).add T3_3.r.v).add T4_4.l.v).add T5_7.l.v) T1_7.l T2_3.r T3_3.r T4_4.l T5_7.l ([0, 1731672479508986138, 2640845458967836194, 2415103038746241514, 3760514016921228866, 1740468615480809954, 2973654468915951106, 1902272896947956418, 2757257614062868626, 2568823139495868290, 3635433101581931510, 2056001841035352026, 3037302731736781882] ++ tail) = some tail from by
      intro tail
      rfl) suffix4231
  | decide +kernel

theorem ok_root_3_4_7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.r.v).add T3_3.r.v).add T4_4.l.v).add T5_7.r.v) T1_7.l T2_3.r T3_3.r T4_4.l T5_7.r suffix4231 = some suffix4234 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.r.v).add T3_3.r.v).add T4_4.l.v).add T5_7.r.v) T1_7.l T2_3.r T3_3.r T4_4.l T5_7.r ([0, 4022399137298248230, 3815985422740222262] ++ tail) = some tail from by
      intro tail
      rfl) suffix4234
  | decide +kernel

theorem ok_root_3_4_7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.r.v).add T3_3.r.v).add T4_4.r.v).add T5_7.l.v) T1_7.l T2_3.r T3_3.r T4_4.r T5_7.l suffix4234 = some suffix4247 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.r.v).add T3_3.r.v).add T4_4.r.v).add T5_7.l.v) T1_7.l T2_3.r T3_3.r T4_4.r T5_7.l ([0, 5, 5, 1106199518928894482, 2227111817765713442, 404301661175757450, 5, 1407492368096189114, 2190652458789263458, 5, 1543110178125649994, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix4247
  | decide +kernel

theorem ok_root_3_4_7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.r.v).add T3_3.r.v).add T4_4.r.v).add T5_7.r.v) T1_7.l T2_3.r T3_3.r T4_4.r T5_7.r suffix4247 = some suffix4255 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.r.v).add T3_3.r.v).add T4_4.r.v).add T5_7.r.v) T1_7.l T2_3.r T3_3.r T4_4.r T5_7.r ([0, 3244423647749731022, 5, 5, 5, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix4255
  | decide +kernel

theorem ok_root_3_4_7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.l.v).add T3_3.l.v).add T4_4.l.v).add T5_7.l.v) T1_7.r T2_3.l T3_3.l T4_4.l T5_7.l suffix4255 = some suffix4255 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.l.v).add T3_3.l.v).add T4_4.l.v).add T5_7.l.v) T1_7.r T2_3.l T3_3.l T4_4.l T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4255
  | decide +kernel

theorem ok_root_3_4_7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.l.v).add T3_3.l.v).add T4_4.l.v).add T5_7.r.v) T1_7.r T2_3.l T3_3.l T4_4.l T5_7.r suffix4255 = some suffix4255 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.l.v).add T3_3.l.v).add T4_4.l.v).add T5_7.r.v) T1_7.r T2_3.l T3_3.l T4_4.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4255
  | decide +kernel

theorem ok_root_3_4_7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.l.v).add T3_3.l.v).add T4_4.r.v).add T5_7.l.v) T1_7.r T2_3.l T3_3.l T4_4.r T5_7.l suffix4255 = some suffix4255 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.l.v).add T3_3.l.v).add T4_4.r.v).add T5_7.l.v) T1_7.r T2_3.l T3_3.l T4_4.r T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4255
  | decide +kernel

theorem ok_root_3_4_7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.l.v).add T3_3.l.v).add T4_4.r.v).add T5_7.r.v) T1_7.r T2_3.l T3_3.l T4_4.r T5_7.r suffix4255 = some suffix4255 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.l.v).add T3_3.l.v).add T4_4.r.v).add T5_7.r.v) T1_7.r T2_3.l T3_3.l T4_4.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4255
  | decide +kernel

theorem ok_root_3_4_7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.l.v).add T3_3.r.v).add T4_4.l.v).add T5_7.l.v) T1_7.r T2_3.l T3_3.r T4_4.l T5_7.l suffix4255 = some suffix4255 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.l.v).add T3_3.r.v).add T4_4.l.v).add T5_7.l.v) T1_7.r T2_3.l T3_3.r T4_4.l T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4255
  | decide +kernel

theorem ok_root_3_4_7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.l.v).add T3_3.r.v).add T4_4.l.v).add T5_7.r.v) T1_7.r T2_3.l T3_3.r T4_4.l T5_7.r suffix4255 = some suffix4255 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.l.v).add T3_3.r.v).add T4_4.l.v).add T5_7.r.v) T1_7.r T2_3.l T3_3.r T4_4.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4255
  | decide +kernel

theorem ok_root_3_4_7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.l.v).add T3_3.r.v).add T4_4.r.v).add T5_7.l.v) T1_7.r T2_3.l T3_3.r T4_4.r T5_7.l suffix4255 = some suffix4255 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.l.v).add T3_3.r.v).add T4_4.r.v).add T5_7.l.v) T1_7.r T2_3.l T3_3.r T4_4.r T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4255
  | decide +kernel

theorem ok_root_3_4_7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.l.v).add T3_3.r.v).add T4_4.r.v).add T5_7.r.v) T1_7.r T2_3.l T3_3.r T4_4.r T5_7.r suffix4255 = some suffix4255 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.l.v).add T3_3.r.v).add T4_4.r.v).add T5_7.r.v) T1_7.r T2_3.l T3_3.r T4_4.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4255
  | decide +kernel

theorem ok_root_3_4_7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.r.v).add T3_3.l.v).add T4_4.l.v).add T5_7.l.v) T1_7.r T2_3.r T3_3.l T4_4.l T5_7.l suffix4255 = some suffix4256 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.r.v).add T3_3.l.v).add T4_4.l.v).add T5_7.l.v) T1_7.r T2_3.r T3_3.l T4_4.l T5_7.l ([3434559933901697198] ++ tail) = some tail from by
      intro tail
      rfl) suffix4256
  | decide +kernel

theorem ok_root_3_4_7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.r.v).add T3_3.l.v).add T4_4.l.v).add T5_7.r.v) T1_7.r T2_3.r T3_3.l T4_4.l T5_7.r suffix4256 = some suffix4257 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.r.v).add T3_3.l.v).add T4_4.l.v).add T5_7.r.v) T1_7.r T2_3.r T3_3.l T4_4.l T5_7.r ([3618653125666533382] ++ tail) = some tail from by
      intro tail
      rfl) suffix4257
  | decide +kernel

theorem ok_root_3_4_7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.r.v).add T3_3.l.v).add T4_4.r.v).add T5_7.l.v) T1_7.r T2_3.r T3_3.l T4_4.r T5_7.l suffix4257 = some suffix4258 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.r.v).add T3_3.l.v).add T4_4.r.v).add T5_7.l.v) T1_7.r T2_3.r T3_3.l T4_4.r T5_7.l ([2705442360426230454] ++ tail) = some tail from by
      intro tail
      rfl) suffix4258
  | decide +kernel

theorem ok_root_3_4_7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.r.v).add T3_3.l.v).add T4_4.r.v).add T5_7.r.v) T1_7.r T2_3.r T3_3.l T4_4.r T5_7.r suffix4258 = some suffix4259 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.r.v).add T3_3.l.v).add T4_4.r.v).add T5_7.r.v) T1_7.r T2_3.r T3_3.l T4_4.r T5_7.r ([3547017134183428102] ++ tail) = some tail from by
      intro tail
      rfl) suffix4259
  | decide +kernel

theorem ok_root_3_4_7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.r.v).add T3_3.r.v).add T4_4.l.v).add T5_7.l.v) T1_7.r T2_3.r T3_3.r T4_4.l T5_7.l suffix4259 = some suffix4260 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.r.v).add T3_3.r.v).add T4_4.l.v).add T5_7.l.v) T1_7.r T2_3.r T3_3.r T4_4.l T5_7.l ([2956510308089550578] ++ tail) = some tail from by
      intro tail
      rfl) suffix4260
  | decide +kernel

theorem ok_root_3_4_7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.r.v).add T3_3.r.v).add T4_4.l.v).add T5_7.r.v) T1_7.r T2_3.r T3_3.r T4_4.l T5_7.r suffix4260 = some suffix4260 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.r.v).add T3_3.r.v).add T4_4.l.v).add T5_7.r.v) T1_7.r T2_3.r T3_3.r T4_4.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4260
  | decide +kernel

theorem ok_root_3_4_7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.r.v).add T3_3.r.v).add T4_4.r.v).add T5_7.l.v) T1_7.r T2_3.r T3_3.r T4_4.r T5_7.l suffix4260 = some suffix4261 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.r.v).add T3_3.r.v).add T4_4.r.v).add T5_7.l.v) T1_7.r T2_3.r T3_3.r T4_4.r T5_7.l ([2353537890899163018] ++ tail) = some tail from by
      intro tail
      rfl) suffix4261
  | decide +kernel

theorem ok_root_3_4_7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.r.v).add T3_3.r.v).add T4_4.r.v).add T5_7.r.v) T1_7.r T2_3.r T3_3.r T4_4.r T5_7.r suffix4261 = some suffix4262 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.r.v).add T3_3.r.v).add T4_4.r.v).add T5_7.r.v) T1_7.r T2_3.r T3_3.r T4_4.r T5_7.r ([3460956854568350438] ++ tail) = some tail from by
      intro tail
      rfl) suffix4262
  | decide +kernel

theorem ok_root_3_4_7 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_3.v).add T3_3.v).add T4_4.v).add T5_7.v) T1_7 T2_3 T3_3 T4_4 T5_7 suffix3714 = some suffix4262 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_7 T2_3 T3_3 T4_4 T5_7 suffix3715 = some suffix4262
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4255)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3724)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3723)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3721)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3720)
            · exact ok_root_3_4_7_b0
            · exact ok_root_3_4_7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3722)
            · exact ok_root_3_4_7_b2
            · exact ok_root_3_4_7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3723)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3723)
            · exact ok_root_3_4_7_b4
            · exact ok_root_3_4_7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3724)
            · exact ok_root_3_4_7_b6
            · exact ok_root_3_4_7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4218)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4086)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4070)
            · exact ok_root_3_4_7_b8
            · exact ok_root_3_4_7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4201)
            · exact ok_root_3_4_7_b10
            · exact ok_root_3_4_7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4234)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4231)
            · exact ok_root_3_4_7_b12
            · exact ok_root_3_4_7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4247)
            · exact ok_root_3_4_7_b14
            · exact ok_root_3_4_7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4255)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4255)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4255)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4255)
            · exact ok_root_3_4_7_b16
            · exact ok_root_3_4_7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4255)
            · exact ok_root_3_4_7_b18
            · exact ok_root_3_4_7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4255)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4255)
            · exact ok_root_3_4_7_b20
            · exact ok_root_3_4_7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4255)
            · exact ok_root_3_4_7_b22
            · exact ok_root_3_4_7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4259)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4257)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4256)
            · exact ok_root_3_4_7_b24
            · exact ok_root_3_4_7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4258)
            · exact ok_root_3_4_7_b26
            · exact ok_root_3_4_7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4260)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4260)
            · exact ok_root_3_4_7_b28
            · exact ok_root_3_4_7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4261)
            · exact ok_root_3_4_7_b30
            · exact ok_root_3_4_7_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay07_03
