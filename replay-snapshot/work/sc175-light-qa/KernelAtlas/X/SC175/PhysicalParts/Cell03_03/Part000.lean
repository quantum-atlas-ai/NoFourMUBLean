import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell03_03
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay03_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_3.v).add T2_3.v).add v.v) T1_3 T2_3 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix22 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([1578714108378934446, 1524556933008509802, 7266010845662202, 7002583321545522, 7433973243070858, 7144114498447754, 7938996684027962, 7442786159933674, 1097774406110525490, 205934299902376346, 1318164914409052658, 3710627827788290794, 675536836739726550, 2498764885349898938, 3228048725867764282, 4133482098784738002, 3934729910216599962, 1017810477080718170, 2642932910046321170, 5, 3655534311379048970, 4402998718740101842] ++ tail) = some tail from by
      intro tail
      rfl) suffix22
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix22 = some suffix83 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([0, 0, 1173011789397625990, 727067706135964790, 0, 7187700120054314, 0, 21, 1633869887215565218, 7610332858992618, 8247399931615298, 1607780949145818898, 2381819268694054730, 531218543530735250, 1201700672957839970, 2571298513832374406, 2624840290278547462, 1706314508319611138, 0, 3728652974443716798, 1823129309183744650, 0, 2571553231880649734, 1932041587513743970, 0, 3989271149824448810, 21, 3521196948715717930, 4503500293371386082, 0, 17, 3566848368053982410, 4566347070094368774, 0, 21, 0, 0, 4456374459229542714, 0, 4272941888727685286, 0, 4610262920877197114, 21, 4527056208229570890, 21, 3959976832081599258, 0, 3147352360049711490, 0, 4610067665469383590, 21, 4257995822106417226, 21, 3789806869451643370, 4609831780885894338, 0, 21, 4607848296294914370, 4609487698281661150, 4608933570596927234, 4608379227016972050] ++ tail) = some tail from by
      intro tail
      rfl) suffix83
  | decide +kernel

noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_3.v).add T2_3.v).add T3_2.v).add v.v) T1_3 T2_3 T3_2 v L5

noncomputable def run_root_2_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_3.v).add T3_2.v).add T4_0.v).add v.v) T1_3 T2_3 T3_2 T4_0 v

theorem ok_root_2_0_0 : run_root_2_0 T5_0 suffix83 = some suffix83 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix83
  | decide +kernel

theorem ok_root_2_0_1 : run_root_2_0 T5_1 suffix83 = some suffix83 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix83
  | decide +kernel

theorem ok_root_2_0_2 : run_root_2_0 T5_2 suffix83 = some suffix83 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix83
  | decide +kernel

theorem ok_root_2_0_3 : run_root_2_0 T5_3 suffix83 = some suffix83 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix83
  | decide +kernel

theorem ok_root_2_0_4 : run_root_2_0 T5_4 suffix83 = some suffix83 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix83
  | decide +kernel

theorem ok_root_2_0_5 : run_root_2_0 T5_5 suffix83 = some suffix84 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_5 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix84
  | decide +kernel

theorem ok_root_2_0_6 : run_root_2_0 T5_6 suffix84 = some suffix235 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_6 ([0, 3580782415863356638, 0, 2855571617101127246, 3341678738588310662, 3206570732930768286, 2296993991071498238, 2963376815786200326, 2909333449028959662, 3616398131308862082, 3071462490698751214, 5, 0, 5, 3508970760750242706, 3162439948657761302, 5, 3451043463397644994, 5, 5, 2127505395592207502, 0, 2631042078733245822, 3499418778972724350, 2631173882823843070, 3117052452138917038, 1982287057531215870, 0, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 3152527777660763318, 619, 619, 619, 619, 619, 3215578163854072918, 619, 3188556497663589638, 619, 619, 619, 619, 619, 2279700039938874974, 2954430881026022926, 2433494534210985174, 0, 2946535189901220870, 3590202293691095698, 5, 3243627544007678802, 2757221629791575254, 619, 2667285933727947982, 619, 2883888943185533858, 3581665067273296354, 5, 3243983330751814354, 2676618099091840070, 3563417864239061546, 2613594186993114214, 3198771644453624602, 5, 4075940503315552762, 5, 3643920428721773258, 3414052558975540170, 4021721712025639394, 3189145161984646146, 3724677642125843194, 5, 4040342216898517354, 5, 5, 3315403937871305562, 4184070711796570466, 5, 3689017868915055218, 5, 3045530921823378394, 1730872080636845798, 0, 619, 619, 619, 619, 619, 619, 619, 619, 1295, 191, 2352315340307832126, 619, 1295, 619, 1295, 619, 1295, 619, 3107852005092105366, 619, 1295, 619, 1295, 619, 1295, 1295, 3027165074629336102, 3733737549303126706, 259, 1295, 1295, 619, 2118110996697456038, 2847056342533807294, 5, 3787534805815016002, 3643419643726666602, 3188556643382385814, 3571362285216520754, 3472283016448473882, 5, 4075764950553926146, 3625756797102463738, 3026778703267896462, 3760513336857950650, 3017991110195682342, 3634412496066075394, 3017902908927646894, 5, 3904628632441780730, 3625405314007956226] ++ tail) = some tail from by
      intro tail
      rfl) suffix235
  | decide +kernel

theorem ok_root_2_0_7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_2.l.v).add T4_0.l.v).add T5_7.l.v) T1_3.l T2_3.l T3_2.l T4_0.l T5_7.l suffix236 = some suffix237 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_2.l.v).add T4_0.l.v).add T5_7.l.v) T1_3.l T2_3.l T3_2.l T4_0.l T5_7.l ([3886613464714460058] ++ tail) = some tail from by
      intro tail
      rfl) suffix237
  | decide +kernel

theorem ok_root_2_0_7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_2.l.v).add T4_0.l.v).add T5_7.r.v) T1_3.l T2_3.l T3_2.l T4_0.l T5_7.r suffix237 = some suffix238 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_2.l.v).add T4_0.l.v).add T5_7.r.v) T1_3.l T2_3.l T3_2.l T4_0.l T5_7.r ([3922641986646690266] ++ tail) = some tail from by
      intro tail
      rfl) suffix238
  | decide +kernel

theorem ok_root_2_0_7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_2.l.v).add T4_0.r.v).add T5_7.l.v) T1_3.l T2_3.l T3_2.l T4_0.r T5_7.l suffix238 = some suffix238 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_2.l.v).add T4_0.r.v).add T5_7.l.v) T1_3.l T2_3.l T3_2.l T4_0.r T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix238
  | decide +kernel

theorem ok_root_2_0_7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_2.l.v).add T4_0.r.v).add T5_7.r.v) T1_3.l T2_3.l T3_2.l T4_0.r T5_7.r suffix238 = some suffix238 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_2.l.v).add T4_0.r.v).add T5_7.r.v) T1_3.l T2_3.l T3_2.l T4_0.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix238
  | decide +kernel

theorem ok_root_2_0_7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_2.r.v).add T4_0.l.v).add T5_7.l.v) T1_3.l T2_3.l T3_2.r T4_0.l T5_7.l suffix238 = some suffix250 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_2.r.v).add T4_0.l.v).add T5_7.l.v) T1_3.l T2_3.l T3_2.r T4_0.l T5_7.l ([0, 17, 3670441275054713426, 3949664280077977706, 17, 17, 3431750850624170602, 3778527807183759442, 17, 17, 3787534788199672106, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix250
  | decide +kernel

theorem ok_root_2_0_7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_2.r.v).add T4_0.l.v).add T5_7.r.v) T1_3.l T2_3.l T3_2.r T4_0.l T5_7.r suffix250 = some suffix251 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_2.r.v).add T4_0.l.v).add T5_7.r.v) T1_3.l T2_3.l T3_2.r T4_0.l T5_7.r ([3688455174854265170] ++ tail) = some tail from by
      intro tail
      rfl) suffix251
  | decide +kernel

theorem ok_root_2_0_7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_2.r.v).add T4_0.r.v).add T5_7.l.v) T1_3.l T2_3.l T3_2.r T4_0.r T5_7.l suffix251 = some suffix252 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_2.r.v).add T4_0.r.v).add T5_7.l.v) T1_3.l T2_3.l T3_2.r T4_0.r T5_7.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix252
  | decide +kernel

theorem ok_root_2_0_7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_2.r.v).add T4_0.r.v).add T5_7.r.v) T1_3.l T2_3.l T3_2.r T4_0.r T5_7.r suffix252 = some suffix253 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_2.r.v).add T4_0.r.v).add T5_7.r.v) T1_3.l T2_3.l T3_2.r T4_0.r T5_7.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix253
  | decide +kernel

theorem ok_root_2_0_7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_2.l.v).add T4_0.l.v).add T5_7.l.v) T1_3.l T2_3.r T3_2.l T4_0.l T5_7.l suffix253 = some suffix265 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_2.l.v).add T4_0.l.v).add T5_7.l.v) T1_3.l T2_3.r T3_2.l T4_0.l T5_7.l ([0, 4445059570427115962, 4607382438888322778, 3724897200845626234, 4327965945697196506, 4607918262649477114, 4608182059080516850, 3788501096989727322, 4228887131525347514, 21, 4607338553306101682, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix265
  | decide +kernel

theorem ok_root_2_0_7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_2.l.v).add T4_0.l.v).add T5_7.r.v) T1_3.l T2_3.r T3_2.l T4_0.l T5_7.r suffix265 = some suffix266 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_2.l.v).add T4_0.l.v).add T5_7.r.v) T1_3.l T2_3.r T3_2.l T4_0.l T5_7.r ([4607654310092408522] ++ tail) = some tail from by
      intro tail
      rfl) suffix266
  | decide +kernel

theorem ok_root_2_0_7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_2.l.v).add T4_0.r.v).add T5_7.l.v) T1_3.l T2_3.r T3_2.l T4_0.r T5_7.l suffix266 = some suffix267 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_2.l.v).add T4_0.r.v).add T5_7.l.v) T1_3.l T2_3.r T3_2.l T4_0.r T5_7.l ([3814872049772403982] ++ tail) = some tail from by
      intro tail
      rfl) suffix267
  | decide +kernel

theorem ok_root_2_0_7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_2.l.v).add T4_0.r.v).add T5_7.r.v) T1_3.l T2_3.r T3_2.l T4_0.r T5_7.r suffix267 = some suffix267 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_2.l.v).add T4_0.r.v).add T5_7.r.v) T1_3.l T2_3.r T3_2.l T4_0.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix267
  | decide +kernel

theorem ok_root_2_0_7_b12_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.l T2_3.r.l T3_2.r.l T4_0.l.l T5_7.l.l suffix268 = some suffix301 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.l T2_3.r.l T3_2.r.l T4_0.l.l T5_7.l.l ([0, 619, 619, 619, 1263, 619, 619, 619, 619, 619, 1263, 3814854955970337466, 1263, 619, 619, 619, 619, 3976685852742670602, 1263, 3823563508487240242, 4003707399051122946, 619, 619, 619, 619, 4219879983868885130, 1263, 4030728868355856882, 4264915928686827626, 619, 619, 619, 619] ++ tail) = some tail from by
      intro tail
      rfl) suffix301
  | decide +kernel

theorem ok_root_2_0_7_b12_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.l T2_3.r.l T3_2.r.l T4_0.l.l T5_7.l.r suffix301 = some suffix302 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.l T2_3.r.l T3_2.r.l T4_0.l.l T5_7.l.r ([4553146166901417506] ++ tail) = some tail from by
      intro tail
      rfl) suffix302
  | decide +kernel

theorem ok_root_2_0_7_b12_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.l T2_3.r.l T3_2.r.l T4_0.l.r T5_7.l.l suffix302 = some suffix303 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.l T2_3.r.l T3_2.r.l T4_0.l.r T5_7.l.l ([3760512967804935026] ++ tail) = some tail from by
      intro tail
      rfl) suffix303
  | decide +kernel

theorem ok_root_2_0_7_b12_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.l T2_3.r.l T3_2.r.l T4_0.l.r T5_7.l.r suffix303 = some suffix304 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.l T2_3.r.l T3_2.r.l T4_0.l.r T5_7.l.r ([4102786298829224170] ++ tail) = some tail from by
      intro tail
      rfl) suffix304
  | decide +kernel

theorem ok_root_2_0_7_b12_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.l T2_3.r.l T3_2.r.r T4_0.l.l T5_7.l.l suffix304 = some suffix337 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.l T2_3.r.l T3_2.r.r T4_0.l.l T5_7.l.l ([0, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619] ++ tail) = some tail from by
      intro tail
      rfl) suffix337
  | decide +kernel

theorem ok_root_2_0_7_b12_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.l T2_3.r.l T3_2.r.r T4_0.l.l T5_7.l.r suffix337 = some suffix369 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.l T2_3.r.l T3_2.r.r T4_0.l.l T5_7.l.r ([0, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 1263, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619] ++ tail) = some tail from by
      intro tail
      rfl) suffix369
  | decide +kernel

theorem ok_root_2_0_7_b12_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.l T2_3.r.l T3_2.r.r T4_0.l.r T5_7.l.l suffix369 = some suffix370 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.l T2_3.r.l T3_2.r.r T4_0.l.r T5_7.l.l ([3481290133931326226] ++ tail) = some tail from by
      intro tail
      rfl) suffix370
  | decide +kernel

theorem ok_root_2_0_7_b12_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.l T2_3.r.l T3_2.r.r T4_0.l.r T5_7.l.r suffix370 = some suffix371 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.l T2_3.r.l T3_2.r.r T4_0.l.r T5_7.l.r ([3895621041859749986] ++ tail) = some tail from by
      intro tail
      rfl) suffix371
  | decide +kernel

theorem ok_root_2_0_7_b12_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.l T2_3.r.r T3_2.r.l T4_0.l.l T5_7.l.l suffix371 = some suffix404 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.l T2_3.r.r T3_2.r.l T4_0.l.l T5_7.l.l ([0, 4562478152911173682, 1263, 3842280650329561578, 4607531715584440242, 619, 619, 619, 619, 4212027977112114986, 4608344602503484546, 3914759855889455386, 4347061233502344866, 191, 4608199771584439278, 4058558625109514474, 4607935966479971810, 4589174758687700954, 4607470468739249642, 4229010045469202810, 4607224298661558170, 4409031065206454154, 4607338793330165122, 4183851161297901866, 4499102971980330794, 4607637199897581314, 4607892183223063826, 4256409394465478866, 4607672384244577978, 4607452808051529362, 4607760516420691090, 4508189035994290298, 4607523116674635314] ++ tail) = some tail from by
      intro tail
      rfl) suffix404
  | decide +kernel

theorem ok_root_2_0_7_b12_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.l T2_3.r.r T3_2.r.l T4_0.l.l T5_7.l.r suffix404 = some suffix435 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.l T2_3.r.r T3_2.r.l T4_0.l.l T5_7.l.r ([0, 1263, 1263, 1263, 1263, 619, 1263, 619, 1263, 4608485378328322790, 1263, 4608313889158804594, 4608432670514774782, 1263, 1263, 4608173434844988382, 1263, 1263, 1263, 1263, 1263, 1263, 1263, 1263, 21, 21, 4607883404335052042, 4607971536586523438, 1263, 4607769295384151170, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix435
  | decide +kernel

theorem ok_root_2_0_7_b12_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.l T2_3.r.r T3_2.r.l T4_0.l.r T5_7.l.l suffix435 = some suffix436 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.l T2_3.r.r T3_2.r.l T4_0.l.r T5_7.l.l ([3986140854728268338] ++ tail) = some tail from by
      intro tail
      rfl) suffix436
  | decide +kernel

theorem ok_root_2_0_7_b12_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.l T2_3.r.r T3_2.r.l T4_0.l.r T5_7.l.r suffix436 = some suffix437 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.l T2_3.r.r T3_2.r.l T4_0.l.r T5_7.l.r ([4607514114389726914] ++ tail) = some tail from by
      intro tail
      rfl) suffix437
  | decide +kernel

theorem ok_root_2_0_7_b12_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.l T2_3.r.r T3_2.r.r T4_0.l.l T5_7.l.l suffix437 = some suffix470 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.l T2_3.r.r T3_2.r.r T4_0.l.l T5_7.l.l ([0, 191, 619, 619, 619, 619, 619, 619, 619, 191, 191, 619, 619, 191, 191, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 191, 191, 619, 619, 191, 191, 619, 619] ++ tail) = some tail from by
      intro tail
      rfl) suffix470
  | decide +kernel

theorem ok_root_2_0_7_b12_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.l T2_3.r.r T3_2.r.r T4_0.l.l T5_7.l.r suffix470 = some suffix503 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.l T2_3.r.r T3_2.r.r T4_0.l.l T5_7.l.r ([0, 619, 619, 619, 619, 619, 619, 619, 619, 619, 1263, 619, 619, 619, 619, 619, 619, 619, 1263, 619, 619, 619, 619, 619, 619, 4607883807312151238, 4608050864276472246, 619, 4607857401949602518, 619, 619, 619, 619] ++ tail) = some tail from by
      intro tail
      rfl) suffix503
  | decide +kernel

theorem ok_root_2_0_7_b12_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.l T2_3.r.r T3_2.r.r T4_0.l.r T5_7.l.l suffix503 = some suffix536 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.l T2_3.r.r T3_2.r.r T4_0.l.r T5_7.l.l ([0, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 3198617961808010042, 619, 619, 619, 619, 619, 619, 619, 3607575393067866938, 619, 619, 619, 619, 619, 4066871834505648578, 619, 3625897294265588386, 4264968542513797410, 619, 619, 619, 619] ++ tail) = some tail from by
      intro tail
      rfl) suffix536
  | decide +kernel

theorem ok_root_2_0_7_b12_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.l T2_3.r.r T3_2.r.r T4_0.l.r T5_7.l.r suffix536 = some suffix569 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.l T2_3.r.r T3_2.r.r T4_0.l.r T5_7.l.r ([0, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 1279, 619, 619, 619, 619, 619, 619, 619, 17, 619, 619, 619, 619, 619, 4607663956823524358, 4607215571271341834, 1279, 619, 619, 619, 619] ++ tail) = some tail from by
      intro tail
      rfl) suffix569
  | decide +kernel

theorem ok_root_2_0_7_b12_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.r T2_3.r.l T3_2.r.l T4_0.l.l T5_7.l.l suffix569 = some suffix570 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.r T2_3.r.l T3_2.r.l T4_0.l.l T5_7.l.l ([4048743386550667338] ++ tail) = some tail from by
      intro tail
      rfl) suffix570
  | decide +kernel

theorem ok_root_2_0_7_b12_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.r T2_3.r.l T3_2.r.l T4_0.l.l T5_7.l.r suffix570 = some suffix571 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.r T2_3.r.l T3_2.r.l T4_0.l.l T5_7.l.r ([4291937620349912682] ++ tail) = some tail from by
      intro tail
      rfl) suffix571
  | decide +kernel

theorem ok_root_2_0_7_b12_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.r T2_3.r.l T3_2.r.l T4_0.l.r T5_7.l.l suffix571 = some suffix572 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.r T2_3.r.l T3_2.r.l T4_0.l.r T5_7.l.l ([3823563456889117154] ++ tail) = some tail from by
      intro tail
      rfl) suffix572
  | decide +kernel

theorem ok_root_2_0_7_b12_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.r T2_3.r.l T3_2.r.l T4_0.l.r T5_7.l.r suffix572 = some suffix573 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.r T2_3.r.l T3_2.r.l T4_0.l.r T5_7.l.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix573
  | decide +kernel

theorem ok_root_2_0_7_b12_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.r T2_3.r.l T3_2.r.r T4_0.l.l T5_7.l.l suffix573 = some suffix574 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.r T2_3.r.l T3_2.r.r T4_0.l.l T5_7.l.l ([3886614048637618202] ++ tail) = some tail from by
      intro tail
      rfl) suffix574
  | decide +kernel

theorem ok_root_2_0_7_b12_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.r T2_3.r.l T3_2.r.r T4_0.l.l T5_7.l.r suffix574 = some suffix575 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.r T2_3.r.l T3_2.r.r T4_0.l.l T5_7.l.r ([4165837070899398186] ++ tail) = some tail from by
      intro tail
      rfl) suffix575
  | decide +kernel

theorem ok_root_2_0_7_b12_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.r T2_3.r.l T3_2.r.r T4_0.l.r T5_7.l.l suffix575 = some suffix576 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.r T2_3.r.l T3_2.r.r T4_0.l.r T5_7.l.l ([3688455630949984642] ++ tail) = some tail from by
      intro tail
      rfl) suffix576
  | decide +kernel

theorem ok_root_2_0_7_b12_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.r T2_3.r.l T3_2.r.r T4_0.l.r T5_7.l.r suffix576 = some suffix577 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.r T2_3.r.l T3_2.r.r T4_0.l.r T5_7.l.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix577
  | decide +kernel

theorem ok_root_2_0_7_b12_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.r T2_3.r.r T3_2.r.l T4_0.l.l T5_7.l.l suffix577 = some suffix578 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.r T2_3.r.r T3_2.r.l T4_0.l.l T5_7.l.l ([4481088607704897290] ++ tail) = some tail from by
      intro tail
      rfl) suffix578
  | decide +kernel

theorem ok_root_2_0_7_b12_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.r T2_3.r.r T3_2.r.l T4_0.l.l T5_7.l.r suffix578 = some suffix579 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.r T2_3.r.r T3_2.r.l T4_0.l.l T5_7.l.r ([4607426642524456090] ++ tail) = some tail from by
      intro tail
      rfl) suffix579
  | decide +kernel

theorem ok_root_2_0_7_b12_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.r T2_3.r.r T3_2.r.l T4_0.l.r T5_7.l.l suffix579 = some suffix580 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.r T2_3.r.r T3_2.r.l T4_0.l.r T5_7.l.l ([4147822355647117634] ++ tail) = some tail from by
      intro tail
      rfl) suffix580
  | decide +kernel

theorem ok_root_2_0_7_b12_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.r T2_3.r.r T3_2.r.l T4_0.l.r T5_7.l.r suffix580 = some suffix581 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.r T2_3.r.r T3_2.r.l T4_0.l.r T5_7.l.r ([4436052516983961330] ++ tail) = some tail from by
      intro tail
      rfl) suffix581
  | decide +kernel

theorem ok_root_2_0_7_b12_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.r T2_3.r.r T3_2.r.r T4_0.l.l T5_7.l.l suffix581 = some suffix614 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.r T2_3.r.r T3_2.r.r T4_0.l.l T5_7.l.l ([0, 4174844227640002370, 4445060076441896354, 4021721849058392178, 4255908909414475514, 619, 619, 619, 619, 4454067138580235890, 4607356462653957290, 4255908798076221410, 4544139028199392786, 1295, 1295, 1295, 619, 4129808239897618226, 4327966529021257202, 4003707459055114282, 4174844158987683602, 4039736410290726698, 4246901898669106658, 3931649993639905298, 4102786693572470514, 4318959252683286170, 4562153512319255826, 4165836899837949890, 4373002371028100714, 4219880249566316162, 4472081699875472626, 4084772252331108250, 4300944922776004154] ++ tail) = some tail from by
      intro tail
      rfl) suffix614
  | decide +kernel

theorem ok_root_2_0_7_b12_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.r T2_3.r.r T3_2.r.r T4_0.l.l T5_7.l.r suffix614 = some suffix615 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.r T2_3.r.r T3_2.r.r T4_0.l.l T5_7.l.r ([4607259859989873662] ++ tail) = some tail from by
      intro tail
      rfl) suffix615
  | decide +kernel

theorem ok_root_2_0_7_b12_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.r T2_3.r.r T3_2.r.r T4_0.l.r T5_7.l.l suffix615 = some suffix616 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.r T2_3.r.r T3_2.r.r T4_0.l.r T5_7.l.l ([3958671402844584114] ++ tail) = some tail from by
      intro tail
      rfl) suffix616
  | decide +kernel

theorem ok_root_2_0_7_b12_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.r T2_3.r.r T3_2.r.r T4_0.l.r T5_7.l.r suffix616 = some suffix617 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.r T2_3.r.r T3_2.r.r T4_0.l.r T5_7.l.r ([4282930378388596322] ++ tail) = some tail from by
      intro tail
      rfl) suffix617
  | decide +kernel

theorem ok_root_2_0_7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_2.r.v).add T4_0.l.v).add T5_7.l.v) T1_3.l T2_3.r T3_2.r T4_0.l T5_7.l suffix267 = some suffix617 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_3.r T3_2.r T4_0.l T5_7.l suffix268 = some suffix617
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix569)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix371)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix304)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix302)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix301)
            · exact ok_root_2_0_7_b12_b0
            · exact ok_root_2_0_7_b12_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix303)
            · exact ok_root_2_0_7_b12_b2
            · exact ok_root_2_0_7_b12_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix369)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix337)
            · exact ok_root_2_0_7_b12_b4
            · exact ok_root_2_0_7_b12_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix370)
            · exact ok_root_2_0_7_b12_b6
            · exact ok_root_2_0_7_b12_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix437)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix435)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix404)
            · exact ok_root_2_0_7_b12_b8
            · exact ok_root_2_0_7_b12_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix436)
            · exact ok_root_2_0_7_b12_b10
            · exact ok_root_2_0_7_b12_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix503)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix470)
            · exact ok_root_2_0_7_b12_b12
            · exact ok_root_2_0_7_b12_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix536)
            · exact ok_root_2_0_7_b12_b14
            · exact ok_root_2_0_7_b12_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix577)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix573)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix571)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix570)
            · exact ok_root_2_0_7_b12_b16
            · exact ok_root_2_0_7_b12_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix572)
            · exact ok_root_2_0_7_b12_b18
            · exact ok_root_2_0_7_b12_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix575)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix574)
            · exact ok_root_2_0_7_b12_b20
            · exact ok_root_2_0_7_b12_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix576)
            · exact ok_root_2_0_7_b12_b22
            · exact ok_root_2_0_7_b12_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix581)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix579)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix578)
            · exact ok_root_2_0_7_b12_b24
            · exact ok_root_2_0_7_b12_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix580)
            · exact ok_root_2_0_7_b12_b26
            · exact ok_root_2_0_7_b12_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix615)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix614)
            · exact ok_root_2_0_7_b12_b28
            · exact ok_root_2_0_7_b12_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix616)
            · exact ok_root_2_0_7_b12_b30
            · exact ok_root_2_0_7_b12_b31

theorem ok_root_2_0_7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_2.r.v).add T4_0.l.v).add T5_7.r.v) T1_3.l T2_3.r T3_2.r T4_0.l T5_7.r suffix617 = some suffix633 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_2.r.v).add T4_0.l.v).add T5_7.r.v) T1_3.l T2_3.r T3_2.r T4_0.l T5_7.r ([0, 4607461852201313314, 4391016511663703738, 4607312713228895102, 4237894441674630682, 4608199994277724694, 4607830618776609850, 4608077217952907574, 4608253062437068854, 4607663870593458998, 4607910057959899566, 21, 17, 21, 4607576304515228230, 4589174998406292506] ++ tail) = some tail from by
      intro tail
      rfl) suffix633
  | decide +kernel

theorem ok_root_2_0_7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_2.r.v).add T4_0.r.v).add T5_7.l.v) T1_3.l T2_3.r T3_2.r T4_0.r T5_7.l suffix633 = some suffix647 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_2.r.v).add T4_0.r.v).add T5_7.l.v) T1_3.l T2_3.r T3_2.r T4_0.r T5_7.l ([0, 3350984477466696854, 17, 17, 17, 3387531703110081402, 4337087245480630762, 3459097085280787394, 4156829297237686482, 17, 17, 17, 3769520270189394482, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix647
  | decide +kernel

theorem ok_root_2_0_7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_2.r.v).add T4_0.r.v).add T5_7.r.v) T1_3.l T2_3.r T3_2.r T4_0.r T5_7.r suffix647 = some suffix651 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_2.r.v).add T4_0.r.v).add T5_7.r.v) T1_3.l T2_3.r T3_2.r T4_0.r T5_7.r ([0, 17, 4607197789654771090, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix651
  | decide +kernel

theorem ok_root_2_0_7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_2.l.v).add T4_0.l.v).add T5_7.l.v) T1_3.r T2_3.l T3_2.l T4_0.l T5_7.l suffix651 = some suffix651 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_2.l.v).add T4_0.l.v).add T5_7.l.v) T1_3.r T2_3.l T3_2.l T4_0.l T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix651
  | decide +kernel

theorem ok_root_2_0_7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_2.l.v).add T4_0.l.v).add T5_7.r.v) T1_3.r T2_3.l T3_2.l T4_0.l T5_7.r suffix651 = some suffix651 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_2.l.v).add T4_0.l.v).add T5_7.r.v) T1_3.r T2_3.l T3_2.l T4_0.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix651
  | decide +kernel

theorem ok_root_2_0_7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_2.l.v).add T4_0.r.v).add T5_7.l.v) T1_3.r T2_3.l T3_2.l T4_0.r T5_7.l suffix651 = some suffix651 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_2.l.v).add T4_0.r.v).add T5_7.l.v) T1_3.r T2_3.l T3_2.l T4_0.r T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix651
  | decide +kernel

theorem ok_root_2_0_7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_2.l.v).add T4_0.r.v).add T5_7.r.v) T1_3.r T2_3.l T3_2.l T4_0.r T5_7.r suffix651 = some suffix651 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_2.l.v).add T4_0.r.v).add T5_7.r.v) T1_3.r T2_3.l T3_2.l T4_0.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix651
  | decide +kernel

theorem ok_root_2_0_7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_2.r.v).add T4_0.l.v).add T5_7.l.v) T1_3.r T2_3.l T3_2.r T4_0.l T5_7.l suffix651 = some suffix652 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_2.r.v).add T4_0.l.v).add T5_7.l.v) T1_3.r T2_3.l T3_2.r T4_0.l T5_7.l ([3688455476012919098] ++ tail) = some tail from by
      intro tail
      rfl) suffix652
  | decide +kernel

theorem ok_root_2_0_7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_2.r.v).add T4_0.l.v).add T5_7.r.v) T1_3.r T2_3.l T3_2.r T4_0.l T5_7.r suffix652 = some suffix652 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_2.r.v).add T4_0.l.v).add T5_7.r.v) T1_3.r T2_3.l T3_2.r T4_0.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix652
  | decide +kernel

theorem ok_root_2_0_7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_2.r.v).add T4_0.r.v).add T5_7.l.v) T1_3.r T2_3.l T3_2.r T4_0.r T5_7.l suffix652 = some suffix652 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_2.r.v).add T4_0.r.v).add T5_7.l.v) T1_3.r T2_3.l T3_2.r T4_0.r T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix652
  | decide +kernel

theorem ok_root_2_0_7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_2.r.v).add T4_0.r.v).add T5_7.r.v) T1_3.r T2_3.l T3_2.r T4_0.r T5_7.r suffix652 = some suffix652 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_2.r.v).add T4_0.r.v).add T5_7.r.v) T1_3.r T2_3.l T3_2.r T4_0.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix652
  | decide +kernel

theorem ok_root_2_0_7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_2.l.v).add T4_0.l.v).add T5_7.l.v) T1_3.r T2_3.r T3_2.l T4_0.l T5_7.l suffix652 = some suffix653 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_2.l.v).add T4_0.l.v).add T5_7.l.v) T1_3.r T2_3.r T3_2.l T4_0.l T5_7.l ([4427045549531150442] ++ tail) = some tail from by
      intro tail
      rfl) suffix653
  | decide +kernel

theorem ok_root_2_0_7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_2.l.v).add T4_0.l.v).add T5_7.r.v) T1_3.r T2_3.r T3_2.l T4_0.l T5_7.r suffix653 = some suffix653 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_2.l.v).add T4_0.l.v).add T5_7.r.v) T1_3.r T2_3.r T3_2.l T4_0.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix653
  | decide +kernel

theorem ok_root_2_0_7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_2.l.v).add T4_0.r.v).add T5_7.l.v) T1_3.r T2_3.r T3_2.l T4_0.r T5_7.l suffix653 = some suffix653 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_2.l.v).add T4_0.r.v).add T5_7.l.v) T1_3.r T2_3.r T3_2.l T4_0.r T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix653
  | decide +kernel

theorem ok_root_2_0_7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_2.l.v).add T4_0.r.v).add T5_7.r.v) T1_3.r T2_3.r T3_2.l T4_0.r T5_7.r suffix653 = some suffix653 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_2.l.v).add T4_0.r.v).add T5_7.r.v) T1_3.r T2_3.r T3_2.l T4_0.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix653
  | decide +kernel

theorem ok_root_2_0_7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_2.r.v).add T4_0.l.v).add T5_7.l.v) T1_3.r T2_3.r T3_2.r T4_0.l T5_7.l suffix653 = some suffix661 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_2.r.v).add T4_0.l.v).add T5_7.l.v) T1_3.r T2_3.r T3_2.r T4_0.l T5_7.l ([0, 3895621179273578450, 4246901641565980466, 21, 4111793849986541282, 4373002490935477490, 3913635466558027866, 4093779331352209106] ++ tail) = some tail from by
      intro tail
      rfl) suffix661
  | decide +kernel

theorem ok_root_2_0_7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_2.r.v).add T4_0.l.v).add T5_7.r.v) T1_3.r T2_3.r T3_2.r T4_0.l T5_7.r suffix661 = some suffix662 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_2.r.v).add T4_0.l.v).add T5_7.r.v) T1_3.r T2_3.r T3_2.r T4_0.l T5_7.r ([4138815164266833218] ++ tail) = some tail from by
      intro tail
      rfl) suffix662
  | decide +kernel

theorem ok_root_2_0_7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_2.r.v).add T4_0.r.v).add T5_7.l.v) T1_3.r T2_3.r T3_2.r T4_0.r T5_7.l suffix662 = some suffix663 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_2.r.v).add T4_0.r.v).add T5_7.l.v) T1_3.r T2_3.r T3_2.r T4_0.r T5_7.l ([3616397822440462778] ++ tail) = some tail from by
      intro tail
      rfl) suffix663
  | decide +kernel

theorem ok_root_2_0_7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_2.r.v).add T4_0.r.v).add T5_7.r.v) T1_3.r T2_3.r T3_2.r T4_0.r T5_7.r suffix663 = some suffix664 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_2.r.v).add T4_0.r.v).add T5_7.r.v) T1_3.r T2_3.r T3_2.r T4_0.r T5_7.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix664
  | decide +kernel

theorem ok_root_2_0_7 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_3.v).add T3_2.v).add T4_0.v).add T5_7.v) T1_3 T2_3 T3_2 T4_0 T5_7 suffix235 = some suffix664 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_3 T2_3 T3_2 T4_0 T5_7 suffix236 = some suffix664
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix651)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix253)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix238)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix238)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix237)
            · exact ok_root_2_0_7_b0
            · exact ok_root_2_0_7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix238)
            · exact ok_root_2_0_7_b2
            · exact ok_root_2_0_7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix251)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix250)
            · exact ok_root_2_0_7_b4
            · exact ok_root_2_0_7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix252)
            · exact ok_root_2_0_7_b6
            · exact ok_root_2_0_7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix267)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix266)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix265)
            · exact ok_root_2_0_7_b8
            · exact ok_root_2_0_7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix267)
            · exact ok_root_2_0_7_b10
            · exact ok_root_2_0_7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix633)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix617)
            · exact ok_root_2_0_7_b12
            · exact ok_root_2_0_7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix647)
            · exact ok_root_2_0_7_b14
            · exact ok_root_2_0_7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix652)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix651)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix651)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix651)
            · exact ok_root_2_0_7_b16
            · exact ok_root_2_0_7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix651)
            · exact ok_root_2_0_7_b18
            · exact ok_root_2_0_7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix652)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix652)
            · exact ok_root_2_0_7_b20
            · exact ok_root_2_0_7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix652)
            · exact ok_root_2_0_7_b22
            · exact ok_root_2_0_7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix653)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix653)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix653)
            · exact ok_root_2_0_7_b24
            · exact ok_root_2_0_7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix653)
            · exact ok_root_2_0_7_b26
            · exact ok_root_2_0_7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix662)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix661)
            · exact ok_root_2_0_7_b28
            · exact ok_root_2_0_7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix663)
            · exact ok_root_2_0_7_b30
            · exact ok_root_2_0_7_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay03_03
