import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell05_11.Part003

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay05_11
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_8_8_10 : run_root_8_8 T5_10 suffix3313 = some suffix3316 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_8 T5_10 ([0, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix3316
  | decide +kernel

theorem ok_root_8_8_11 : run_root_8_8 T5_11 suffix3316 = some suffix3317 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_8 T5_11 ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix3317
  | decide +kernel

theorem ok_root_8_8 : run_root_8 T4_8 suffix2703 = some suffix3317 := by
  have h12 : allH [] run_root_8_8 suffix3317 = some suffix3317 := rfl
  have h11 := prepend (f := run_root_8_8) ok_root_8_8_11 h12
  have h10 := prepend (f := run_root_8_8) ok_root_8_8_10 h11
  have h9 := prepend (f := run_root_8_8) ok_root_8_8_9 h10
  have h8 := prepend (f := run_root_8_8) ok_root_8_8_8 h9
  have h7 := prepend (f := run_root_8_8) ok_root_8_8_7 h8
  have h6 := prepend (f := run_root_8_8) ok_root_8_8_6 h7
  have h5 := prepend (f := run_root_8_8) ok_root_8_8_5 h6
  have h4 := prepend (f := run_root_8_8) ok_root_8_8_4 h5
  have h3 := prepend (f := run_root_8_8) ok_root_8_8_3 h4
  have h2 := prepend (f := run_root_8_8) ok_root_8_8_2 h3
  have h1 := prepend (f := run_root_8_8) ok_root_8_8_1 h2
  have h0 := prepend (f := run_root_8_8) ok_root_8_8_0 h1
  exact h0

theorem ok_root_8_9 : run_root_8 T4_9 suffix3317 = some suffix3319 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_9 ([0, 7699150895000678] ++ tail) = some tail from by
      intro tail
      rfl) suffix3319
  | decide +kernel

theorem ok_root_8_10 : run_root_8 T4_10 suffix3319 = some suffix3319 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3319
  | decide +kernel

theorem ok_root_8_11 : run_root_8 T4_11 suffix3319 = some suffix3319 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3319
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix128 = some suffix3319 := by
  have h12 : allH [] run_root_8 suffix3319 = some suffix3319 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_5.v).add T2_11.v).add T3_9.v).add v.v) T1_5 T2_11 T3_9 v L5

theorem ok_root_9_0 : run_root_9 T4_0 suffix3319 = some suffix3319 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3319
  | decide +kernel

theorem ok_root_9_1 : run_root_9 T4_1 suffix3319 = some suffix3319 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3319
  | decide +kernel

theorem ok_root_9_2 : run_root_9 T4_2 suffix3319 = some suffix3321 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_2 ([8627148004553246, 197549884116684806] ++ tail) = some tail from by
      intro tail
      rfl) suffix3321
  | decide +kernel

theorem ok_root_9_3 : run_root_9 T4_3 suffix3321 = some suffix3321 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3321
  | decide +kernel

theorem ok_root_9_4 : run_root_9 T4_4 suffix3321 = some suffix3321 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3321
  | decide +kernel

theorem ok_root_9_5 : run_root_9 T4_5 suffix3321 = some suffix3321 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3321
  | decide +kernel

theorem ok_root_9_6 : run_root_9 T4_6 suffix3321 = some suffix3323 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_6 ([5, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3323
  | decide +kernel

noncomputable def run_root_9_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_11.v).add T3_9.v).add T4_7.v).add v.v) T1_5 T2_11 T3_9 T4_7 v

theorem ok_root_9_7_0 : run_root_9_7 T5_0 suffix3323 = some suffix3323 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_7 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3323
  | decide +kernel

theorem ok_root_9_7_1 : run_root_9_7 T5_1 suffix3323 = some suffix3323 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_7 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3323
  | decide +kernel

theorem ok_root_9_7_2 : run_root_9_7 T5_2 suffix3323 = some suffix3323 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_7 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3323
  | decide +kernel

theorem ok_root_9_7_3 : run_root_9_7 T5_3 suffix3323 = some suffix3323 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_7 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3323
  | decide +kernel

theorem ok_root_9_7_4 : run_root_9_7 T5_4 suffix3323 = some suffix3323 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_7 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3323
  | decide +kernel

theorem ok_root_9_7_5 : run_root_9_7 T5_5 suffix3323 = some suffix3323 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_7 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3323
  | decide +kernel

theorem ok_root_9_7_6 : run_root_9_7 T5_6 suffix3323 = some suffix3323 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_7 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3323
  | decide +kernel

theorem ok_root_9_7_7 : run_root_9_7 T5_7 suffix3323 = some suffix3325 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_7 T5_7 ([0, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix3325
  | decide +kernel

theorem ok_root_9_7_8 : run_root_9_7 T5_8 suffix3325 = some suffix3509 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_7 T5_8 ([0, 3405414881510300226, 0, 5, 2632039156242455410, 3324349796327627522, 2676609466148854778, 0, 4202533711251511034, 0, 3271233618470508906, 2542784148632853066, 3433705789121083218, 2390290106428364850, 5, 1016930774902906126, 0, 5, 3886613937894201762, 5, 4363995309811087266, 5, 4039736333630576714, 5, 5, 5, 5, 0, 3441777191816272338, 2677233156033092330, 3589798334602156658, 2757638980697594802, 5, 2992028119348550442, 0, 223, 223, 223, 223, 5, 5, 5, 4049595389173594282, 223, 223, 223, 223, 1179, 1179, 1179, 1179, 223, 223, 223, 223, 5, 5, 223, 223, 223, 223, 5, 1179, 1179, 223, 0, 1179, 2552063451246278930, 1179, 511, 3316796319762651282, 2786118681884236002, 1179, 2893836023581006170, 223, 1179, 223, 223, 1179, 1179, 1179, 1179, 2461236089696820098, 1615605317641444550, 1179, 1705185394355608846, 5, 2119753354858019778, 2803105333021514546, 2191415648494558222, 223, 223, 223, 223, 1179, 1179, 1179, 1179, 0, 4183851221360547946, 4273949370719672570, 3994700242855049394, 1407, 5, 1407, 4111793653050431714, 1407, 223, 223, 4111793841572403106, 223, 1179, 1179, 4255908806641047490, 1179, 5, 3324305747218537250, 3706470055702477418, 3422989501180418946, 5, 5, 5, 5, 223, 223, 223, 223, 5, 1179, 5, 1179, 0, 1179, 511, 1407, 511, 1407, 1407, 1407, 511, 223, 511, 1179, 511, 1179, 511, 1179, 511, 2658524690372369422, 1767761444016758142, 1407, 1407, 2883783544688089970, 1407, 1407, 1407, 223, 223, 223, 1179, 1179, 1179, 1179, 1179, 3788936271959693450, 3083066372767586586, 3968320090499193146, 3289362022617061922, 5, 1830856119711440054, 5, 1974496756653628694, 2451667236830583690, 1263956514389892454, 2739233971618454522, 1497431889718287878, 5, 5, 2244940960448388198, 5, 3118770903052196450, 1480244426923055914, 5, 1749941623971650498] ++ tail) = some tail from by
      intro tail
      rfl) suffix3509
  | decide +kernel

theorem ok_root_9_7_9 : run_root_9_7 T5_9 suffix3509 = some suffix3627 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_7 T5_9 ([0, 1151506355274653550, 972693964837493466, 0, 1345754051450641678, 576236459754974446, 0, 1867147949604084982, 881892455039901374, 1407, 791429753167945598, 2218349409773558830, 1407, 1453203640104787438, 511, 511, 511, 511, 1407, 511, 511, 511, 1407877956600077838, 485488357816672198, 1389573716265934462, 503164656139976702, 1803807927560052094, 1097402055095492262, 107555205897494526, 1407, 224192064634855422, 1669156717427957094, 818859781165948646, 1407, 791473750787759966, 8730696769011510, 2164446809907272886, 1044285365869305406, 0, 1868145030574770562, 1409094527571454426, 511, 511, 2237211501684353322, 2219131132736879074, 511, 1179, 1391194478011640018, 511, 511, 1179, 1823249771328686194, 511, 511, 792330077601185118, 423316382672755982, 450012817563590446, 90067894373539390, 1363733317127535958, 792347669628009806, 1179, 477377290244246450, 1179, 198154405232995470, 1179, 1179, 774456416060730354, 621413193152793370, 0, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 1407, 198110047903948766, 1407, 511, 511, 511, 511, 511, 1179, 511, 511, 511, 8976935356681526, 2165277052839614882, 2102037619784432642, 1174968919481641946, 539522963351805710, 611093018107191198, 8265547037720294, 8678508629401262, 8669621856447822, 8169099276861350, 8371108358614462, 936269816078016038, 1097718559724805758, 8862715527946110, 8783051909770790, 2444482637247773902, 8292639741116030] ++ tail) = some tail from by
      intro tail
      rfl) suffix3627
  | decide +kernel

theorem ok_root_9_7_10 : run_root_9_7 T5_10 suffix3627 = some suffix3627 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_7 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3627
  | decide +kernel

theorem ok_root_9_7_11 : run_root_9_7 T5_11 suffix3627 = some suffix3627 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_7 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3627
  | decide +kernel

theorem ok_root_9_7 : run_root_9 T4_7 suffix3323 = some suffix3627 := by
  have h12 : allH [] run_root_9_7 suffix3627 = some suffix3627 := rfl
  have h11 := prepend (f := run_root_9_7) ok_root_9_7_11 h12
  have h10 := prepend (f := run_root_9_7) ok_root_9_7_10 h11
  have h9 := prepend (f := run_root_9_7) ok_root_9_7_9 h10
  have h8 := prepend (f := run_root_9_7) ok_root_9_7_8 h9
  have h7 := prepend (f := run_root_9_7) ok_root_9_7_7 h8
  have h6 := prepend (f := run_root_9_7) ok_root_9_7_6 h7
  have h5 := prepend (f := run_root_9_7) ok_root_9_7_5 h6
  have h4 := prepend (f := run_root_9_7) ok_root_9_7_4 h5
  have h3 := prepend (f := run_root_9_7) ok_root_9_7_3 h4
  have h2 := prepend (f := run_root_9_7) ok_root_9_7_2 h3
  have h1 := prepend (f := run_root_9_7) ok_root_9_7_1 h2
  have h0 := prepend (f := run_root_9_7) ok_root_9_7_0 h1
  exact h0

noncomputable def run_root_9_8 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_11.v).add T3_9.v).add T4_8.v).add v.v) T1_5 T2_11 T3_9 T4_8 v

theorem ok_root_9_8_0 : run_root_9_8 T5_0 suffix3627 = some suffix3627 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_8 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3627
  | decide +kernel

theorem ok_root_9_8_1 : run_root_9_8 T5_1 suffix3627 = some suffix3627 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_8 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3627
  | decide +kernel

theorem ok_root_9_8_2 : run_root_9_8 T5_2 suffix3627 = some suffix3627 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_8 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3627
  | decide +kernel

theorem ok_root_9_8_3 : run_root_9_8 T5_3 suffix3627 = some suffix3627 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_8 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3627
  | decide +kernel

theorem ok_root_9_8_4 : run_root_9_8 T5_4 suffix3627 = some suffix3627 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_8 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3627
  | decide +kernel

theorem ok_root_9_8_5 : run_root_9_8 T5_5 suffix3627 = some suffix3627 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_8 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3627
  | decide +kernel

theorem ok_root_9_8_6 : run_root_9_8 T5_6 suffix3627 = some suffix3627 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_8 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3627
  | decide +kernel

theorem ok_root_9_8_7 : run_root_9_8 T5_7 suffix3627 = some suffix3628 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_8 T5_7 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3628
  | decide +kernel

theorem ok_root_9_8_8 : run_root_9_8 T5_8 suffix3628 = some suffix3779 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_8 T5_8 ([0, 3625405314007956226, 3017902908927646894, 3071462490698751214, 3904628632441780730, 0, 3634412496066075394, 2847056342533807294, 3472283016448473882, 2954430881026022926, 3625756797102463738, 3045530921823378394, 3643419643726666602, 3117052452138917038, 3760513336857950650, 0, 1407, 511, 1407, 1407, 1407, 1407, 1407, 1407, 1407, 511, 667, 511, 667, 511, 667, 667, 1407, 1407, 1407, 1407, 1407, 1407, 1407, 1407, 1407, 1407, 1407, 1407, 1407, 1179, 667, 667, 3571362285216520754, 0, 1407, 1407, 3233592639254092650, 1407, 1407, 1407, 1407, 1407, 1407, 1407, 3278628738280221370, 955, 667, 667, 1407, 955, 2936355210135919982, 1407, 2936355252834237710, 2188890102410051582, 1407, 1407, 3152527777660763318, 1407, 1407, 1407, 2909333800713403542, 2090004475682897678, 667, 667, 3170542253203176470, 1407, 4075764950553926146, 0, 1407, 1407, 1407, 1407, 1407, 1407, 1407, 1407, 1407, 1407, 667, 667, 1407, 1407, 1407, 1407, 1407, 1407, 1407, 1407, 1407, 1407, 1407, 1407, 1407, 1407, 667, 667, 1407, 1407, 1407, 1407, 3787534805815016002, 3499418778972724350, 3017991110195682342, 2118110996697456038, 2279700039938874974, 5, 2631173882823843070, 3026778703267896462, 1730872080636845798, 3188556643382385814, 1982287057531215870, 5, 2433494534210985174, 5, 2631042078733245822, 0, 2909333449028959662, 3206570732930768286, 2963376815786200326, 3616398131308862082, 3341678738588310662, 2296993991071498238, 2855571617101127246, 5, 0, 3162439948657761302, 5, 3451043463397644994, 5, 3508970760750242706, 5, 5, 3580782415863356638, 2127505395592207502, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix3779
  | decide +kernel

theorem ok_root_9_8_9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_9.l.v).add T4_8.l.v).add T5_9.l.v) T1_5.l T2_11.l T3_9.l T4_8.l T5_9.l suffix3780 = some suffix3785 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_9.l.v).add T4_8.l.v).add T5_9.l.v) T1_5.l T2_11.l T3_9.l T4_8.l T5_9.l ([0, 1596308530971811550, 368047870811135998, 1586756609185439742, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix3785
  | decide +kernel

theorem ok_root_9_8_9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_9.l.v).add T4_8.l.v).add T5_9.r.v) T1_5.l T2_11.l T3_9.l T4_8.l T5_9.r suffix3785 = some suffix3786 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_9.l.v).add T4_8.l.v).add T5_9.r.v) T1_5.l T2_11.l T3_9.l T4_8.l T5_9.r ([7992481288859638] ++ tail) = some tail from by
      intro tail
      rfl) suffix3786
  | decide +kernel

theorem ok_root_9_8_9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_9.l.v).add T4_8.r.v).add T5_9.l.v) T1_5.l T2_11.l T3_9.l T4_8.r T5_9.l suffix3786 = some suffix3787 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_9.l.v).add T4_8.r.v).add T5_9.l.v) T1_5.l T2_11.l T3_9.l T4_8.r T5_9.l ([1514130910924578814] ++ tail) = some tail from by
      intro tail
      rfl) suffix3787
  | decide +kernel

theorem ok_root_9_8_9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_9.l.v).add T4_8.r.v).add T5_9.r.v) T1_5.l T2_11.l T3_9.l T4_8.r T5_9.r suffix3787 = some suffix3788 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_9.l.v).add T4_8.r.v).add T5_9.r.v) T1_5.l T2_11.l T3_9.l T4_8.r T5_9.r ([313609193713659902] ++ tail) = some tail from by
      intro tail
      rfl) suffix3788
  | decide +kernel

theorem ok_root_9_8_9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_9.r.v).add T4_8.l.v).add T5_9.l.v) T1_5.l T2_11.l T3_9.r T4_8.l T5_9.l suffix3788 = some suffix3788 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_9.r.v).add T4_8.l.v).add T5_9.l.v) T1_5.l T2_11.l T3_9.r T4_8.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3788
  | decide +kernel

theorem ok_root_9_8_9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_9.r.v).add T4_8.l.v).add T5_9.r.v) T1_5.l T2_11.l T3_9.r T4_8.l T5_9.r suffix3788 = some suffix3788 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_9.r.v).add T4_8.l.v).add T5_9.r.v) T1_5.l T2_11.l T3_9.r T4_8.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3788
  | decide +kernel

theorem ok_root_9_8_9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_9.r.v).add T4_8.r.v).add T5_9.l.v) T1_5.l T2_11.l T3_9.r T4_8.r T5_9.l suffix3788 = some suffix3789 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_9.r.v).add T4_8.r.v).add T5_9.l.v) T1_5.l T2_11.l T3_9.r T4_8.r T5_9.l ([2352139246250237934] ++ tail) = some tail from by
      intro tail
      rfl) suffix3789
  | decide +kernel

theorem ok_root_9_8_9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_9.r.v).add T4_8.r.v).add T5_9.r.v) T1_5.l T2_11.l T3_9.r T4_8.r T5_9.r suffix3789 = some suffix3789 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_9.r.v).add T4_8.r.v).add T5_9.r.v) T1_5.l T2_11.l T3_9.r T4_8.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3789
  | decide +kernel

theorem ok_root_9_8_9_b8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.l T2_11.r.l T3_9.l.l T4_8.l.l T5_9.l.l suffix3790 = some suffix3823 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.l T2_11.r.l T3_9.l.l T4_8.l.l T5_9.l.l ([0, 1407, 772993820332744702, 1407, 871668966920323070, 1407, 1407, 1407, 1335416283042160454, 511, 511, 1407, 511, 1407, 511, 1407, 1407, 1380276658010857214, 583886891066286078, 1388976388895154062, 682649826927935486, 1407, 1088131470905581358, 1803280874536443470, 1, 1407, 349884393818931198, 1407, 1407, 1407, 1407, 1407, 1407] ++ tail) = some tail from by
      intro tail
      rfl) suffix3823
  | decide +kernel

theorem ok_root_9_8_9_b8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.l T2_11.r.l T3_9.l.l T4_8.l.l T5_9.l.r suffix3823 = some suffix3824 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.l T2_11.r.l T3_9.l.l T4_8.l.l T5_9.l.r ([26104032058654718] ++ tail) = some tail from by
      intro tail
      rfl) suffix3824
  | decide +kernel

theorem ok_root_9_8_9_b8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.l T2_11.r.l T3_9.l.l T4_8.l.r T5_9.l.l suffix3824 = some suffix3853 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.l T2_11.r.l T3_9.l.l T4_8.l.r T5_9.l.l ([0, 1748605077108563926, 970396752710942718, 1, 1, 2108998201318055534, 1, 1, 1, 1407, 1407, 1784216608802529278, 955, 1407, 1407, 1407, 955, 1, 1, 1, 1, 1407, 610390325924175870, 1, 1, 1407, 1407, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix3853
  | decide +kernel

theorem ok_root_9_8_9_b8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.l T2_11.r.l T3_9.l.l T4_8.l.r T5_9.l.r suffix3853 = some suffix3854 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.l T2_11.r.l T3_9.l.l T4_8.l.r T5_9.l.r ([295665516210704382] ++ tail) = some tail from by
      intro tail
      rfl) suffix3854
  | decide +kernel

theorem ok_root_9_8_9_b8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.l T2_11.r.l T3_9.l.r T4_8.l.l T5_9.l.l suffix3854 = some suffix3855 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.l T2_11.r.l T3_9.l.r T4_8.l.l T5_9.l.l ([2154815942293462414] ++ tail) = some tail from by
      intro tail
      rfl) suffix3855
  | decide +kernel

theorem ok_root_9_8_9_b8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.l T2_11.r.l T3_9.l.r T4_8.l.l T5_9.l.r suffix3855 = some suffix3856 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.l T2_11.r.l T3_9.l.r T4_8.l.l T5_9.l.r ([809597760973283326] ++ tail) = some tail from by
      intro tail
      rfl) suffix3856
  | decide +kernel

theorem ok_root_9_8_9_b8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.l T2_11.r.l T3_9.l.r T4_8.l.r T5_9.l.l suffix3856 = some suffix3857 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.l T2_11.r.l T3_9.l.r T4_8.l.r T5_9.l.l ([2172224140105227926] ++ tail) = some tail from by
      intro tail
      rfl) suffix3857
  | decide +kernel

theorem ok_root_9_8_9_b8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.l T2_11.r.l T3_9.l.r T4_8.l.r T5_9.l.r suffix3857 = some suffix3858 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.l T2_11.r.l T3_9.l.r T4_8.l.r T5_9.l.r ([952979501095518206] ++ tail) = some tail from by
      intro tail
      rfl) suffix3858
  | decide +kernel

theorem ok_root_9_8_9_b8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.l T2_11.r.r T3_9.l.l T4_8.l.l T5_9.l.l suffix3858 = some suffix3891 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.l T2_11.r.r T3_9.l.l T4_8.l.l T5_9.l.l ([0, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 1407, 511, 1407, 511, 1407, 1407, 511, 511, 511, 511, 511, 511, 1407, 511] ++ tail) = some tail from by
      intro tail
      rfl) suffix3891
  | decide +kernel

theorem ok_root_9_8_9_b8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.l T2_11.r.r T3_9.l.l T4_8.l.l T5_9.l.r suffix3891 = some suffix3924 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.l T2_11.r.r T3_9.l.l T4_8.l.l T5_9.l.r ([0, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 8177800336215718, 511, 511, 511, 511, 511, 511, 511, 511] ++ tail) = some tail from by
      intro tail
      rfl) suffix3924
  | decide +kernel

theorem ok_root_9_8_9_b8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.l T2_11.r.r T3_9.l.l T4_8.l.r T5_9.l.l suffix3924 = some suffix3957 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.l T2_11.r.r T3_9.l.l T4_8.l.r T5_9.l.l ([0, 955, 511, 955, 955, 955, 955, 955, 955, 511, 511, 955, 955, 955, 511, 955, 955, 1407, 1407, 1280327987258753022, 547146841642414078, 1407, 1407, 1407, 1407, 1407, 511, 1407, 955, 1407, 1407, 1407, 955] ++ tail) = some tail from by
      intro tail
      rfl) suffix3957
  | decide +kernel

theorem ok_root_9_8_9_b8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.l T2_11.r.r T3_9.l.l T4_8.l.r T5_9.l.r suffix3957 = some suffix3990 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.l T2_11.r.r T3_9.l.l T4_8.l.r T5_9.l.r ([0, 511, 511, 955, 955, 511, 955, 955, 955, 511, 511, 955, 955, 511, 511, 955, 955, 7646546562068318, 7883749041360470, 7383041418186734, 7699331483979446, 1407, 7923117088689934, 955, 1, 511, 511, 955, 955, 511, 511, 955, 955] ++ tail) = some tail from by
      intro tail
      rfl) suffix3990
  | decide +kernel

theorem ok_root_9_8_9_b8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.l T2_11.r.r T3_9.l.r T4_8.l.l T5_9.l.l suffix3990 = some suffix4023 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.l T2_11.r.r T3_9.l.r T4_8.l.l T5_9.l.l ([0, 1407, 511, 1407, 1407, 1407, 1407, 1407, 1407, 511, 511, 1407, 511, 1407, 1407, 1407, 1407, 1407, 1407, 1407, 1407, 1407, 1407, 1407, 1407, 1407, 511, 1407, 1407, 1407, 1407, 1407, 1407] ++ tail) = some tail from by
      intro tail
      rfl) suffix4023
  | decide +kernel

theorem ok_root_9_8_9_b8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.l T2_11.r.r T3_9.l.r T4_8.l.l T5_9.l.r suffix4023 = some suffix4054 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.l T2_11.r.r T3_9.l.r T4_8.l.l T5_9.l.r ([0, 511, 511, 511, 1407, 1407, 1407, 297048570635468798, 511, 511, 511, 511, 1407, 13, 1407, 1407, 1407, 8704540334194470, 1407, 8344497160036238, 1407, 1407, 1407, 511, 511, 511, 511, 1407, 1407, 1407, 1407] ++ tail) = some tail from by
      intro tail
      rfl) suffix4054
  | decide +kernel

theorem ok_root_9_8_9_b8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.l T2_11.r.r T3_9.l.r T4_8.l.r T5_9.l.l suffix4054 = some suffix4087 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.l T2_11.r.r T3_9.l.r T4_8.l.r T5_9.l.l ([0, 1407, 955, 955, 955, 1407, 1407, 1407, 955, 955, 955, 955, 955, 1407, 955, 955, 955, 1407, 1407, 1407, 1407, 1407, 1407, 1407, 1407, 667, 1407, 1407, 955, 1407, 1407, 1407, 1407] ++ tail) = some tail from by
      intro tail
      rfl) suffix4087
  | decide +kernel

theorem ok_root_9_8_9_b8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.l T2_11.r.r T3_9.l.r T4_8.l.r T5_9.l.r suffix4087 = some suffix4120 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.l T2_11.r.r T3_9.l.r T4_8.l.r T5_9.l.r ([0, 955, 955, 955, 955, 1407, 1407, 955, 955, 511, 511, 955, 955, 955, 955, 955, 955, 1407, 1407, 1407, 1, 1407, 1407, 1407, 1, 1407, 1407, 955, 955, 1407, 1407, 955, 955] ++ tail) = some tail from by
      intro tail
      rfl) suffix4120
  | decide +kernel

theorem ok_root_9_8_9_b8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.r T2_11.r.l T3_9.l.l T4_8.l.l T5_9.l.l suffix4120 = some suffix4121 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.r T2_11.r.l T3_9.l.l T4_8.l.l T5_9.l.l ([745665054719975422] ++ tail) = some tail from by
      intro tail
      rfl) suffix4121
  | decide +kernel

theorem ok_root_9_8_9_b8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.r T2_11.r.l T3_9.l.l T4_8.l.l T5_9.l.r suffix4121 = some suffix4122 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.r T2_11.r.l T3_9.l.l T4_8.l.l T5_9.l.r ([7940632375926630] ++ tail) = some tail from by
      intro tail
      rfl) suffix4122
  | decide +kernel

theorem ok_root_9_8_9_b8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.r T2_11.r.l T3_9.l.l T4_8.l.r T5_9.l.l suffix4122 = some suffix4123 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.r T2_11.r.l T3_9.l.l T4_8.l.r T5_9.l.l ([979342533966774270] ++ tail) = some tail from by
      intro tail
      rfl) suffix4123
  | decide +kernel

theorem ok_root_9_8_9_b8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.r T2_11.r.l T3_9.l.l T4_8.l.r T5_9.l.r suffix4123 = some suffix4124 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.r T2_11.r.l T3_9.l.l T4_8.l.r T5_9.l.r ([34624078389182462] ++ tail) = some tail from by
      intro tail
      rfl) suffix4124
  | decide +kernel

theorem ok_root_9_8_9_b8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.r T2_11.r.l T3_9.l.r T4_8.l.l T5_9.l.l suffix4124 = some suffix4125 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.r T2_11.r.l T3_9.l.r T4_8.l.l T5_9.l.l ([1641652278806978078] ++ tail) = some tail from by
      intro tail
      rfl) suffix4125
  | decide +kernel

theorem ok_root_9_8_9_b8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.r T2_11.r.l T3_9.l.r T4_8.l.l T5_9.l.r suffix4125 = some suffix4125 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.r T2_11.r.l T3_9.l.r T4_8.l.l T5_9.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4125
  | decide +kernel

theorem ok_root_9_8_9_b8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.r T2_11.r.l T3_9.l.r T4_8.l.r T5_9.l.l suffix4125 = some suffix4126 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.r T2_11.r.l T3_9.l.r T4_8.l.r T5_9.l.l ([1722260156038782646] ++ tail) = some tail from by
      intro tail
      rfl) suffix4126
  | decide +kernel

theorem ok_root_9_8_9_b8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.r T2_11.r.l T3_9.l.r T4_8.l.r T5_9.l.r suffix4126 = some suffix4127 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.r T2_11.r.l T3_9.l.r T4_8.l.r T5_9.l.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix4127
  | decide +kernel

theorem ok_root_9_8_9_b8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.r T2_11.r.r T3_9.l.l T4_8.l.l T5_9.l.l suffix4127 = some suffix4128 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.r T2_11.r.r T3_9.l.l T4_8.l.l T5_9.l.l ([268705723310571518] ++ tail) = some tail from by
      intro tail
      rfl) suffix4128
  | decide +kernel

theorem ok_root_9_8_9_b8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.r T2_11.r.r T3_9.l.l T4_8.l.l T5_9.l.r suffix4128 = some suffix4129 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.r T2_11.r.r T3_9.l.l T4_8.l.l T5_9.l.r ([8063777267773006] ++ tail) = some tail from by
      intro tail
      rfl) suffix4129
  | decide +kernel

theorem ok_root_9_8_9_b8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.r T2_11.r.r T3_9.l.l T4_8.l.r T5_9.l.l suffix4129 = some suffix4130 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.r T2_11.r.r T3_9.l.l T4_8.l.r T5_9.l.l ([610346534144172030] ++ tail) = some tail from by
      intro tail
      rfl) suffix4130
  | decide +kernel

theorem ok_root_9_8_9_b8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.r T2_11.r.r T3_9.l.l T4_8.l.r T5_9.l.r suffix4130 = some suffix4131 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.r T2_11.r.r T3_9.l.l T4_8.l.r T5_9.l.r ([7760801257008902] ++ tail) = some tail from by
      intro tail
      rfl) suffix4131
  | decide +kernel

theorem ok_root_9_8_9_b8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.r T2_11.r.r T3_9.l.r T4_8.l.l T5_9.l.l suffix4131 = some suffix4132 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.r T2_11.r.r T3_9.l.r T4_8.l.l T5_9.l.l ([1236662426372415262] ++ tail) = some tail from by
      intro tail
      rfl) suffix4132
  | decide +kernel

theorem ok_root_9_8_9_b8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.r T2_11.r.r T3_9.l.r T4_8.l.l T5_9.l.r suffix4132 = some suffix4133 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.r T2_11.r.r T3_9.l.r T4_8.l.l T5_9.l.r ([89339041958985726] ++ tail) = some tail from by
      intro tail
      rfl) suffix4133
  | decide +kernel

theorem ok_root_9_8_9_b8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.r T2_11.r.r T3_9.l.r T4_8.l.r T5_9.l.l suffix4133 = some suffix4134 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.r T2_11.r.r T3_9.l.r T4_8.l.r T5_9.l.l ([1371111412172070902] ++ tail) = some tail from by
      intro tail
      rfl) suffix4134
  | decide +kernel

theorem ok_root_9_8_9_b8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.r T2_11.r.r T3_9.l.r T4_8.l.r T5_9.l.r suffix4134 = some suffix4135 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.r T2_11.r.r T3_9.l.r T4_8.l.r T5_9.l.r ([349919655106445310] ++ tail) = some tail from by
      intro tail
      rfl) suffix4135
  | decide +kernel

theorem ok_root_9_8_9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.r.v).add T3_9.l.v).add T4_8.l.v).add T5_9.l.v) T1_5.l T2_11.r T3_9.l T4_8.l T5_9.l suffix3789 = some suffix4135 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_11.r T3_9.l T4_8.l T5_9.l suffix3790 = some suffix4135
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4120)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3858)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3854)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3824)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3823)
            · exact ok_root_9_8_9_b8_b0
            · exact ok_root_9_8_9_b8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3853)
            · exact ok_root_9_8_9_b8_b2
            · exact ok_root_9_8_9_b8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3856)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3855)
            · exact ok_root_9_8_9_b8_b4
            · exact ok_root_9_8_9_b8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3857)
            · exact ok_root_9_8_9_b8_b6
            · exact ok_root_9_8_9_b8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3990)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3924)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3891)
            · exact ok_root_9_8_9_b8_b8
            · exact ok_root_9_8_9_b8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3957)
            · exact ok_root_9_8_9_b8_b10
            · exact ok_root_9_8_9_b8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4054)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4023)
            · exact ok_root_9_8_9_b8_b12
            · exact ok_root_9_8_9_b8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4087)
            · exact ok_root_9_8_9_b8_b14
            · exact ok_root_9_8_9_b8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4127)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4124)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4122)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4121)
            · exact ok_root_9_8_9_b8_b16
            · exact ok_root_9_8_9_b8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4123)
            · exact ok_root_9_8_9_b8_b18
            · exact ok_root_9_8_9_b8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4125)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4125)
            · exact ok_root_9_8_9_b8_b20
            · exact ok_root_9_8_9_b8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4126)
            · exact ok_root_9_8_9_b8_b22
            · exact ok_root_9_8_9_b8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4131)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4129)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4128)
            · exact ok_root_9_8_9_b8_b24
            · exact ok_root_9_8_9_b8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4130)
            · exact ok_root_9_8_9_b8_b26
            · exact ok_root_9_8_9_b8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4133)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4132)
            · exact ok_root_9_8_9_b8_b28
            · exact ok_root_9_8_9_b8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4134)
            · exact ok_root_9_8_9_b8_b30
            · exact ok_root_9_8_9_b8_b31

theorem ok_root_9_8_9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.r.v).add T3_9.l.v).add T4_8.l.v).add T5_9.r.v) T1_5.l T2_11.r T3_9.l T4_8.l T5_9.r suffix4135 = some suffix4151 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.r.v).add T3_9.l.v).add T4_8.l.v).add T5_9.r.v) T1_5.l T2_11.r T3_9.l T4_8.l T5_9.r ([0, 8309355151339054, 7984483405647550, 143188714474033150, 8423721230536006, 8388485293862134, 8090079119674870, 8160267559284070, 8915233780936318, 8326912834883422, 8379603393441326, 7914363844931150, 8177903063690590, 7984766647201222, 8432406198931046, 8116321998253798] ++ tail) = some tail from by
      intro tail
      rfl) suffix4151
  | decide +kernel

theorem ok_root_9_8_9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.r.v).add T3_9.l.v).add T4_8.r.v).add T5_9.l.v) T1_5.l T2_11.r T3_9.l T4_8.r T5_9.l suffix4151 = some suffix4266 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.r.v).add T3_9.l.v).add T4_8.r.v).add T5_9.l.v) T1_5.l T2_11.r T3_9.l T4_8.r T5_9.l ([0, 1658379358320689150, 574361468231028734, 1, 2216623063468875742, 1, 1, 1496320423146844158, 0, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 1, 1, 1, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 1811106495779614718, 700146142865747966, 0, 955, 955, 955, 955, 2801712843416673798, 955, 1, 955, 955, 955, 955, 955, 955, 955, 955, 955, 1, 1407, 1, 1407, 1407, 1, 1407, 955, 2332926048280649726, 955, 1407, 955, 1, 955, 0, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 1, 1, 955, 955, 955, 955, 955, 955, 955, 955, 2432189528338554878, 1253727970323075070, 1, 1, 1, 952075138488160254, 7418242781532150, 1, 1640729766137176062, 610583625063104510, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix4266
  | decide +kernel

theorem ok_root_9_8_9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.r.v).add T3_9.l.v).add T4_8.r.v).add T5_9.r.v) T1_5.l T2_11.r T3_9.l T4_8.r T5_9.r suffix4266 = some suffix4283 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.r.v).add T3_9.l.v).add T4_8.r.v).add T5_9.r.v) T1_5.l T2_11.r T3_9.l T4_8.r T5_9.r ([0, 1, 1, 7787120259403462, 7967139724316134, 7470941426929622, 1, 124862749583437822, 8063536355823310, 1, 1, 7795993900731974, 21, 1, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix4283
  | decide +kernel

theorem ok_root_9_8_9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.r.v).add T3_9.r.v).add T4_8.l.v).add T5_9.l.v) T1_5.l T2_11.r T3_9.r T4_8.l T5_9.l suffix4283 = some suffix4296 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.r.v).add T3_9.r.v).add T4_8.l.v).add T5_9.l.v) T1_5.l T2_11.r T3_9.r T4_8.l T5_9.l ([0, 2550666877156203838, 1650887515168579390, 2758499834104126478, 1687939472786005430, 2748781065656081686, 1525102899737141230, 2992151049726336046, 2299501918830992846, 2047107680081812798, 962852064029843334, 2145650885462597054, 1043288790921150462] ++ tail) = some tail from by
      intro tail
      rfl) suffix4296
  | decide +kernel

theorem ok_root_9_8_9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.r.v).add T3_9.r.v).add T4_8.l.v).add T5_9.r.v) T1_5.l T2_11.r T3_9.r T4_8.l T5_9.r suffix4296 = some suffix4299 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.r.v).add T3_9.r.v).add T4_8.l.v).add T5_9.r.v) T1_5.l T2_11.r T3_9.r T4_8.l T5_9.r ([0, 530805205630836734, 269421273988956158] ++ tail) = some tail from by
      intro tail
      rfl) suffix4299
  | decide +kernel

theorem ok_root_9_8_9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.r.v).add T3_9.r.v).add T4_8.r.v).add T5_9.l.v) T1_5.l T2_11.r T3_9.r T4_8.r T5_9.l suffix4299 = some suffix4312 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.r.v).add T3_9.r.v).add T4_8.r.v).add T5_9.l.v) T1_5.l T2_11.r T3_9.r T4_8.r T5_9.l ([0, 1, 1, 2793136120194408006, 1632389949385121790, 2909473911789854654, 1, 2991615114811022590, 2235836694710460086, 1, 2271224415985344102, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix4312
  | decide +kernel

theorem ok_root_9_8_9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.r.v).add T3_9.r.v).add T4_8.r.v).add T5_9.r.v) T1_5.l T2_11.r T3_9.r T4_8.r T5_9.r suffix4312 = some suffix4320 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.r.v).add T3_9.r.v).add T4_8.r.v).add T5_9.r.v) T1_5.l T2_11.r T3_9.r T4_8.r T5_9.r ([0, 719179064686886910, 1, 1, 1, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix4320
  | decide +kernel

theorem ok_root_9_8_9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.l.v).add T3_9.l.v).add T4_8.l.v).add T5_9.l.v) T1_5.r T2_11.l T3_9.l T4_8.l T5_9.l suffix4320 = some suffix4320 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.l.v).add T3_9.l.v).add T4_8.l.v).add T5_9.l.v) T1_5.r T2_11.l T3_9.l T4_8.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4320
  | decide +kernel

theorem ok_root_9_8_9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.l.v).add T3_9.l.v).add T4_8.l.v).add T5_9.r.v) T1_5.r T2_11.l T3_9.l T4_8.l T5_9.r suffix4320 = some suffix4320 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.l.v).add T3_9.l.v).add T4_8.l.v).add T5_9.r.v) T1_5.r T2_11.l T3_9.l T4_8.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4320
  | decide +kernel

theorem ok_root_9_8_9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.l.v).add T3_9.l.v).add T4_8.r.v).add T5_9.l.v) T1_5.r T2_11.l T3_9.l T4_8.r T5_9.l suffix4320 = some suffix4320 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.l.v).add T3_9.l.v).add T4_8.r.v).add T5_9.l.v) T1_5.r T2_11.l T3_9.l T4_8.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4320
  | decide +kernel

theorem ok_root_9_8_9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.l.v).add T3_9.l.v).add T4_8.r.v).add T5_9.r.v) T1_5.r T2_11.l T3_9.l T4_8.r T5_9.r suffix4320 = some suffix4320 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.l.v).add T3_9.l.v).add T4_8.r.v).add T5_9.r.v) T1_5.r T2_11.l T3_9.l T4_8.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4320
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay05_11
