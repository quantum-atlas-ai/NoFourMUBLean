import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell01_03.Part003

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay01_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_9_3_0 : run_root_9_3 T5_0 suffix3336 = some suffix3520 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_3 T5_0 ([0, 7462386070678590, 0, 21, 7743063369313806, 7629382980472062, 7888232811457822, 0, 6539633737330598, 0, 7198383887904542, 196559919653715966, 357898763333873662, 916546402128060414, 21, 8308819642678902, 0, 21, 304498067303566510, 21, 231904384037441030, 21, 727467150988282866, 21, 21, 21, 21, 0, 7312865675497022, 7611173664247574, 7480111140466014, 7822356569410950, 21, 7655497324514702, 0, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 21, 275, 275, 275, 275, 275, 275, 275, 275, 275, 0, 275, 703, 275, 703, 466275275337555966, 718573088220045310, 275, 457496371135012862, 275, 275, 275, 275, 275, 275, 275, 275, 703, 703, 275, 703, 21, 124897746385018878, 275, 7905388075548502, 275, 275, 275, 275, 275, 529992843062689790, 275, 275, 0, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 0, 275, 275, 275, 703, 275, 97437236341964798, 275, 719, 275, 275, 275, 275, 275, 275, 275, 275, 275, 703, 275, 703, 275, 7984612640173630, 275, 719, 275, 275, 275, 275, 275, 275, 275, 275, 6952612831571750, 196261470865375230, 7146255035706878, 7383119205551774, 21, 8151309062335702, 21, 8239415552150522, 7839699916016766, 8379475441585390, 7941112067738530, 8520452760972122, 21, 21, 8019848485235814, 21, 7506179229469546, 7856348610112218, 21, 7966591294065242] ++ tail) = some tail from by
      intro tail
      rfl) suffix3520
  | decide +kernel

theorem ok_root_9_3_1 : run_root_9_3 T5_1 suffix3520 = some suffix3638 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_3 T5_1 ([0, 8775080650780238, 1201001928096489038, 0, 242329213724745726, 1354735068416843134, 0, 703, 719, 719, 719, 7940589543763686, 8072496269471182, 8441211376381494, 703, 703, 703, 719, 7874619038670806, 233339649697841150, 719, 719, 703, 703, 703, 719, 8318417624599774, 703, 703, 703, 703, 8283096249167398, 8722047061040814, 719, 719, 1116554066249022470, 8063726381899342, 386875097186573966, 0, 703, 1723155915344977222, 703, 703, 1164516871609786086, 763898814850408406, 1326901004054044198, 1920848526774902086, 2200238408792546374, 703, 2128374041222847542, 1704623337218514382, 1983969290285489374, 1470532913584938598, 1857982729736428822, 703, 703, 703, 703, 71289227874353150, 692794201850519214, 703, 1831734024809331734, 703, 703, 1164982309103869494, 737478779403771646, 1354440717144956254, 2110798957880810490, 0, 703, 703, 703, 703, 719, 719, 719, 719, 275, 703, 275, 719, 275, 719, 275, 719, 703, 703, 703, 703, 703, 8994133951651742, 719, 719, 275, 703, 275, 703, 275, 1017140898133319014, 275, 719, 1958234615634770498, 1088087610867326542, 16938959145811966, 1345433908488969430, 8827282266443134, 8950538722692090, 1125526080729909818, 756239707805809670, 1733098614446594618, 630429188840172098, 1706208957809797322, 8519951979994766, 8590496143420630, 666422802173738038, 2264628923650660930, 8178540356836486, 423026111612414530] ++ tail) = some tail from by
      intro tail
      rfl) suffix3638
  | decide +kernel

theorem ok_root_9_3_2 : run_root_9_3 T5_2 suffix3638 = some suffix3638 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_3 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3638
  | decide +kernel

theorem ok_root_9_3_3 : run_root_9_3 T5_3 suffix3638 = some suffix3638 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_3 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3638
  | decide +kernel

theorem ok_root_9_3_4 : run_root_9_3 T5_4 suffix3638 = some suffix3638 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_3 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3638
  | decide +kernel

theorem ok_root_9_3_5 : run_root_9_3 T5_5 suffix3638 = some suffix3638 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_3 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3638
  | decide +kernel

theorem ok_root_9_3_6 : run_root_9_3 T5_6 suffix3638 = some suffix3638 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_3 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3638
  | decide +kernel

theorem ok_root_9_3_7 : run_root_9_3 T5_7 suffix3638 = some suffix3638 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_3 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3638
  | decide +kernel

theorem ok_root_9_3_8 : run_root_9_3 T5_8 suffix3638 = some suffix3638 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_3 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3638
  | decide +kernel

theorem ok_root_9_3_9 : run_root_9_3 T5_9 suffix3638 = some suffix3638 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_3 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3638
  | decide +kernel

theorem ok_root_9_3_10 : run_root_9_3 T5_10 suffix3638 = some suffix3638 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_3 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3638
  | decide +kernel

theorem ok_root_9_3_11 : run_root_9_3 T5_11 suffix3638 = some suffix3640 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_3 T5_11 ([0, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix3640
  | decide +kernel

theorem ok_root_9_3 : run_root_9 T4_3 suffix3336 = some suffix3640 := by
  have h12 : allH [] run_root_9_3 suffix3640 = some suffix3640 := rfl
  have h11 := prepend (f := run_root_9_3) ok_root_9_3_11 h12
  have h10 := prepend (f := run_root_9_3) ok_root_9_3_10 h11
  have h9 := prepend (f := run_root_9_3) ok_root_9_3_9 h10
  have h8 := prepend (f := run_root_9_3) ok_root_9_3_8 h9
  have h7 := prepend (f := run_root_9_3) ok_root_9_3_7 h8
  have h6 := prepend (f := run_root_9_3) ok_root_9_3_6 h7
  have h5 := prepend (f := run_root_9_3) ok_root_9_3_5 h6
  have h4 := prepend (f := run_root_9_3) ok_root_9_3_4 h5
  have h3 := prepend (f := run_root_9_3) ok_root_9_3_3 h4
  have h2 := prepend (f := run_root_9_3) ok_root_9_3_2 h3
  have h1 := prepend (f := run_root_9_3) ok_root_9_3_1 h2
  have h0 := prepend (f := run_root_9_3) ok_root_9_3_0 h1
  exact h0

noncomputable def run_root_9_4 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_3.v).add T3_9.v).add T4_4.v).add v.v) T1_1 T2_3 T3_9 T4_4 v

theorem ok_root_9_4_0 : run_root_9_4 T5_0 suffix3640 = some suffix3791 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_4 T5_0 ([0, 151736062088997950, 8029269962534046, 683542859754703626, 97526127340305194, 0, 169741664505457710, 8081918015482894, 611094290548931258, 8389900868262546, 7594503299476638, 7831461640252550, 88791297731464170, 8029433364163482, 673810717265046266, 0, 719, 719, 719, 719, 719, 719, 719, 719, 275, 275, 275, 719, 275, 275, 275, 719, 719, 703, 719, 719, 7923777294388302, 719, 8047008144083858, 719, 275, 275, 275, 719, 275, 275, 275, 275, 1052209662598936930, 0, 719, 719, 1079530022583539762, 719, 512041538565503642, 719, 782248629920520594, 719, 719, 719, 1480148122229774066, 719, 935098523050932650, 719, 1160313577122527402, 719, 719, 719, 692681957455747122, 719, 26175841401821898, 719, 395356635867199930, 8688676032280882, 719, 719, 1106881164598777538, 719, 449311930594949554, 719, 782494705776998570, 719, 7357489471925486, 0, 7427455008853454, 7611714008632822, 7568226505018614, 7778847984790750, 21, 7523813367115334, 7506602607586646, 7664550524554590, 275, 275, 232449449747123414, 719, 7119952580284126, 7260261221568310, 7269520110824934, 7444987325148670, 21, 7976185202003166, 7866782944193598, 8090585624128526, 21, 21, 21, 21, 275, 275, 275, 8090679991815182, 275, 7752168372932030, 21, 7857781241695454, 511821954067311378, 7968234039749426, 7958944327551906, 8371502498663186, 8538790967753258, 21, 8152123869694746, 8090911308405434, 8731790226164154, 296321450300021138, 18011925337675778, 21, 8134368940100458, 21, 8275286276491890, 0, 593734698458839226, 8258251505400482, 1125010006806713962, 872144936830470610, 458372103976171842, 342271424372594258, 8460218391574898, 21, 0, 7866774723095538, 21, 7515219137645886, 21, 7726376360922142, 21, 21, 8038646211496442, 18011492279372074, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix3791
  | decide +kernel

theorem ok_root_9_4_1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_9.l.v).add T4_4.l.v).add T5_1.l.v) T1_1.l T2_3.l T3_9.l T4_4.l T5_1.l suffix3792 = some suffix3797 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_9.l.v).add T4_4.l.v).add T5_1.l.v) T1_1.l T2_3.l T3_9.l T4_4.l T5_1.l ([0, 8643649367919610, 621492581252664026, 8925140988267122, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix3797
  | decide +kernel

theorem ok_root_9_4_1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_9.l.v).add T4_4.l.v).add T5_1.r.v) T1_1.l T2_3.l T3_9.l T4_4.l T5_1.r suffix3797 = some suffix3798 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_9.l.v).add T4_4.l.v).add T5_1.r.v) T1_1.l T2_3.l T3_9.l T4_4.l T5_1.r ([1760586404415834482] ++ tail) = some tail from by
      intro tail
      rfl) suffix3798
  | decide +kernel

theorem ok_root_9_4_1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_9.l.v).add T4_4.r.v).add T5_1.l.v) T1_1.l T2_3.l T3_9.l T4_4.r T5_1.l suffix3798 = some suffix3799 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_9.l.v).add T4_4.r.v).add T5_1.l.v) T1_1.l T2_3.l T3_9.l T4_4.r T5_1.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3799
  | decide +kernel

theorem ok_root_9_4_1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_9.l.v).add T4_4.r.v).add T5_1.r.v) T1_1.l T2_3.l T3_9.l T4_4.r T5_1.r suffix3799 = some suffix3800 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_9.l.v).add T4_4.r.v).add T5_1.r.v) T1_1.l T2_3.l T3_9.l T4_4.r T5_1.r ([1688845486471112522] ++ tail) = some tail from by
      intro tail
      rfl) suffix3800
  | decide +kernel

theorem ok_root_9_4_1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_9.r.v).add T4_4.l.v).add T5_1.l.v) T1_1.l T2_3.l T3_9.r T4_4.l T5_1.l suffix3800 = some suffix3800 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_9.r.v).add T4_4.l.v).add T5_1.l.v) T1_1.l T2_3.l T3_9.r T4_4.l T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3800
  | decide +kernel

theorem ok_root_9_4_1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_9.r.v).add T4_4.l.v).add T5_1.r.v) T1_1.l T2_3.l T3_9.r T4_4.l T5_1.r suffix3800 = some suffix3800 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_9.r.v).add T4_4.l.v).add T5_1.r.v) T1_1.l T2_3.l T3_9.r T4_4.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3800
  | decide +kernel

theorem ok_root_9_4_1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_9.r.v).add T4_4.r.v).add T5_1.l.v) T1_1.l T2_3.l T3_9.r T4_4.r T5_1.l suffix3800 = some suffix3801 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_9.r.v).add T4_4.r.v).add T5_1.l.v) T1_1.l T2_3.l T3_9.r T4_4.r T5_1.l ([8741144555227794] ++ tail) = some tail from by
      intro tail
      rfl) suffix3801
  | decide +kernel

theorem ok_root_9_4_1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_9.r.v).add T4_4.r.v).add T5_1.r.v) T1_1.l T2_3.l T3_9.r T4_4.r T5_1.r suffix3801 = some suffix3801 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_9.r.v).add T4_4.r.v).add T5_1.r.v) T1_1.l T2_3.l T3_9.r T4_4.r T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3801
  | decide +kernel

theorem ok_root_9_4_1_b8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.l T2_3.r.l T3_9.l.l T4_4.l.l T5_1.l.l suffix3802 = some suffix3835 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.l T2_3.r.l T3_9.l.l T4_4.l.l T5_1.l.l ([0, 719, 719, 719, 107, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 8415174396554254, 8792706937318414, 8529540517620554, 17, 703, 719, 719, 719, 719, 719, 719, 719] ++ tail) = some tail from by
      intro tail
      rfl) suffix3835
  | decide +kernel

theorem ok_root_9_4_1_b8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.l T2_3.r.l T3_9.l.l T4_4.l.l T5_1.l.r suffix3835 = some suffix3836 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.l T2_3.r.l T3_9.l.l T4_4.l.l T5_1.l.r ([1107801953130850706] ++ tail) = some tail from by
      intro tail
      rfl) suffix3836
  | decide +kernel

theorem ok_root_9_4_1_b8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.l T2_3.r.l T3_9.l.l T4_4.l.r T5_1.l.l suffix3836 = some suffix3865 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.l T2_3.r.l T3_9.l.l T4_4.l.r T5_1.l.l ([0, 719, 107, 17, 107, 8529866423741138, 17, 17, 17, 719, 107, 719, 107, 719, 719, 719, 719, 719, 719, 17, 17, 719, 719, 719, 719, 719, 719, 17, 719] ++ tail) = some tail from by
      intro tail
      rfl) suffix3865
  | decide +kernel

theorem ok_root_9_4_1_b8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.l T2_3.r.l T3_9.l.l T4_4.l.r T5_1.l.r suffix3865 = some suffix3866 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.l T2_3.r.l T3_9.l.l T4_4.l.r T5_1.l.r ([1211464123563722570] ++ tail) = some tail from by
      intro tail
      rfl) suffix3866
  | decide +kernel

theorem ok_root_9_4_1_b8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.l T2_3.r.l T3_9.l.r T4_4.l.l T5_1.l.l suffix3866 = some suffix3867 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.l T2_3.r.l T3_9.l.r T4_4.l.l T5_1.l.l ([8266027353476246] ++ tail) = some tail from by
      intro tail
      rfl) suffix3867
  | decide +kernel

theorem ok_root_9_4_1_b8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.l T2_3.r.l T3_9.l.r T4_4.l.l T5_1.l.r suffix3867 = some suffix3868 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.l T2_3.r.l T3_9.l.r T4_4.l.l T5_1.l.r ([144111553540463798] ++ tail) = some tail from by
      intro tail
      rfl) suffix3868
  | decide +kernel

theorem ok_root_9_4_1_b8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.l T2_3.r.l T3_9.l.r T4_4.l.r T5_1.l.l suffix3868 = some suffix3869 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.l T2_3.r.l T3_9.l.r T4_4.l.r T5_1.l.l ([8512343183330066] ++ tail) = some tail from by
      intro tail
      rfl) suffix3869
  | decide +kernel

theorem ok_root_9_4_1_b8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.l T2_3.r.l T3_9.l.r T4_4.l.r T5_1.l.r suffix3869 = some suffix3870 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.l T2_3.r.l T3_9.l.r T4_4.l.r T5_1.l.r ([360284489582004778] ++ tail) = some tail from by
      intro tail
      rfl) suffix3870
  | decide +kernel

theorem ok_root_9_4_1_b8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.l T2_3.r.r T3_9.l.l T4_4.l.l T5_1.l.l suffix3870 = some suffix3903 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.l T2_3.r.r T3_9.l.l T4_4.l.l T5_1.l.l ([0, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 703, 703, 719, 719, 719, 719, 719, 719, 703, 703, 719, 719, 275, 719, 719, 719] ++ tail) = some tail from by
      intro tail
      rfl) suffix3903
  | decide +kernel

theorem ok_root_9_4_1_b8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.l T2_3.r.r T3_9.l.l T4_4.l.l T5_1.l.r suffix3903 = some suffix3936 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.l T2_3.r.r T3_9.l.l T4_4.l.l T5_1.l.r ([0, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719] ++ tail) = some tail from by
      intro tail
      rfl) suffix3936
  | decide +kernel

theorem ok_root_9_4_1_b8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.l T2_3.r.r T3_9.l.l T4_4.l.r T5_1.l.l suffix3936 = some suffix3969 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.l T2_3.r.r T3_9.l.l T4_4.l.r T5_1.l.l ([0, 719, 719, 719, 719, 55, 55, 55, 55, 719, 719, 719, 55, 55, 55, 55, 55, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719] ++ tail) = some tail from by
      intro tail
      rfl) suffix3969
  | decide +kernel

theorem ok_root_9_4_1_b8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.l T2_3.r.r T3_9.l.l T4_4.l.r T5_1.l.r suffix3969 = some suffix4002 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.l T2_3.r.r T3_9.l.l T4_4.l.r T5_1.l.r ([0, 107, 107, 107, 107, 55, 719, 55, 55, 719, 719, 55, 719, 55, 55, 55, 55, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719] ++ tail) = some tail from by
      intro tail
      rfl) suffix4002
  | decide +kernel

theorem ok_root_9_4_1_b8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.l T2_3.r.r T3_9.l.r T4_4.l.l T5_1.l.l suffix4002 = some suffix4035 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.l T2_3.r.r T3_9.l.r T4_4.l.l T5_1.l.l ([0, 719, 719, 719, 719, 7699289171275430, 7966978057346894, 7866388791938430, 8160448718638534, 719, 719, 719, 55, 7470822789562326, 232878739019743230, 7699494927363638, 55, 719, 719, 719, 719, 8028678912511358, 8309579009093086, 8134248898686118, 8432723959598278, 719, 719, 719, 719, 7993503264329230, 8353405182148246, 8125478600510702, 8502964055862550] ++ tail) = some tail from by
      intro tail
      rfl) suffix4035
  | decide +kernel

theorem ok_root_9_4_1_b8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.l T2_3.r.r T3_9.l.r T4_4.l.l T5_1.l.r suffix4035 = some suffix4066 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.l T2_3.r.r T3_9.l.r T4_4.l.l T5_1.l.r ([0, 719, 1080393457027136742, 719, 719, 134392459454062542, 8590633523215942, 225175875182812766, 719, 719, 55, 719, 890447561347833470, 5, 55, 909239302314007918, 719, 990523645443742618, 719, 719, 8704643769663086, 8836584767171846, 369291011342326934, 719, 719, 719, 719, 44882571254832974, 909283145365413206, 54039346454314326, 711485186583960630] ++ tail) = some tail from by
      intro tail
      rfl) suffix4066
  | decide +kernel

theorem ok_root_9_4_1_b8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.l T2_3.r.r T3_9.l.r T4_4.l.r T5_1.l.l suffix4066 = some suffix4099 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.l T2_3.r.r T3_9.l.r T4_4.l.r T5_1.l.l ([0, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 719, 719, 8679434100918786, 719, 8248632149330906, 8555894688246722, 8354245076724498, 17, 719, 719, 719, 55, 8266275816254434, 8661327637629890, 8407090207623906, 55] ++ tail) = some tail from by
      intro tail
      rfl) suffix4099
  | decide +kernel

theorem ok_root_9_4_1_b8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.l T2_3.r.r T3_9.l.r T4_4.l.r T5_1.l.r suffix4099 = some suffix4132 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.l T2_3.r.r T3_9.l.r T4_4.l.r T5_1.l.r ([0, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 719, 719, 719, 719, 8977339041713082, 17, 55, 17, 719, 719, 55, 55, 55, 747593251016755850, 55, 55] ++ tail) = some tail from by
      intro tail
      rfl) suffix4132
  | decide +kernel

theorem ok_root_9_4_1_b8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.r T2_3.r.l T3_9.l.l T4_4.l.l T5_1.l.l suffix4132 = some suffix4133 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.r T2_3.r.l T3_9.l.l T4_4.l.l T5_1.l.l ([126097085453224530] ++ tail) = some tail from by
      intro tail
      rfl) suffix4133
  | decide +kernel

theorem ok_root_9_4_1_b8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.r T2_3.r.l T3_9.l.l T4_4.l.l T5_1.l.r suffix4133 = some suffix4134 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.r T2_3.r.l T3_9.l.l T4_4.l.l T5_1.l.r ([1107661215500339418] ++ tail) = some tail from by
      intro tail
      rfl) suffix4134
  | decide +kernel

theorem ok_root_9_4_1_b8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.r T2_3.r.l T3_9.l.l T4_4.l.r T5_1.l.l suffix4134 = some suffix4135 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.r T2_3.r.l T3_9.l.l T4_4.l.r T5_1.l.l ([324255709081258170] ++ tail) = some tail from by
      intro tail
      rfl) suffix4135
  | decide +kernel

theorem ok_root_9_4_1_b8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.r T2_3.r.l T3_9.l.l T4_4.l.r T5_1.l.r suffix4135 = some suffix4136 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.r T2_3.r.l T3_9.l.l T4_4.l.r T5_1.l.r ([1098865122180835170] ++ tail) = some tail from by
      intro tail
      rfl) suffix4136
  | decide +kernel

theorem ok_root_9_4_1_b8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.r T2_3.r.l T3_9.l.r T4_4.l.l T5_1.l.l suffix4136 = some suffix4137 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.r T2_3.r.l T3_9.l.r T4_4.l.l T5_1.l.l ([8467839511997338] ++ tail) = some tail from by
      intro tail
      rfl) suffix4137
  | decide +kernel

theorem ok_root_9_4_1_b8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.r T2_3.r.l T3_9.l.r T4_4.l.l T5_1.l.r suffix4137 = some suffix4137 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.r T2_3.r.l T3_9.l.r T4_4.l.l T5_1.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4137
  | decide +kernel

theorem ok_root_9_4_1_b8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.r T2_3.r.l T3_9.l.r T4_4.l.r T5_1.l.l suffix4137 = some suffix4138 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.r T2_3.r.l T3_9.l.r T4_4.l.r T5_1.l.l ([8599874960870042] ++ tail) = some tail from by
      intro tail
      rfl) suffix4138
  | decide +kernel

theorem ok_root_9_4_1_b8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.r T2_3.r.l T3_9.l.r T4_4.l.r T5_1.l.r suffix4138 = some suffix4139 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.r T2_3.r.l T3_9.l.r T4_4.l.r T5_1.l.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix4139
  | decide +kernel

theorem ok_root_9_4_1_b8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.r T2_3.r.r T3_9.l.l T4_4.l.l T5_1.l.l suffix4139 = some suffix4140 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.r T2_3.r.r T3_9.l.l T4_4.l.l T5_1.l.l ([747593422132914210] ++ tail) = some tail from by
      intro tail
      rfl) suffix4140
  | decide +kernel

theorem ok_root_9_4_1_b8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.r T2_3.r.r T3_9.l.l T4_4.l.l T5_1.l.r suffix4140 = some suffix4141 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.r T2_3.r.r T3_9.l.l T4_4.l.l T5_1.l.r ([1706376083300919098] ++ tail) = some tail from by
      intro tail
      rfl) suffix4141
  | decide +kernel

theorem ok_root_9_4_1_b8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.r T2_3.r.r T3_9.l.l T4_4.l.r T5_1.l.l suffix4141 = some suffix4142 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.r T2_3.r.r T3_9.l.l T4_4.l.r T5_1.l.l ([945752131576489530] ++ tail) = some tail from by
      intro tail
      rfl) suffix4142
  | decide +kernel

theorem ok_root_9_4_1_b8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.r T2_3.r.r T3_9.l.l T4_4.l.r T5_1.l.r suffix4142 = some suffix4143 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.r T2_3.r.r T3_9.l.l T4_4.l.r T5_1.l.r ([1715594388516062610] ++ tail) = some tail from by
      intro tail
      rfl) suffix4143
  | decide +kernel

theorem ok_root_9_4_1_b8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.r T2_3.r.r T3_9.l.r T4_4.l.l T5_1.l.l suffix4143 = some suffix4144 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.r T2_3.r.r T3_9.l.r T4_4.l.l T5_1.l.l ([8731387622222642] ++ tail) = some tail from by
      intro tail
      rfl) suffix4144
  | decide +kernel

theorem ok_root_9_4_1_b8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.r T2_3.r.r T3_9.l.r T4_4.l.l T5_1.l.r suffix4144 = some suffix4145 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.r T2_3.r.r T3_9.l.r T4_4.l.l T5_1.l.r ([657521284306340402] ++ tail) = some tail from by
      intro tail
      rfl) suffix4145
  | decide +kernel

theorem ok_root_9_4_1_b8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.r T2_3.r.r T3_9.l.r T4_4.l.r T5_1.l.l suffix4145 = some suffix4146 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.r T2_3.r.r T3_9.l.r T4_4.l.r T5_1.l.l ([8925055684241818] ++ tail) = some tail from by
      intro tail
      rfl) suffix4146
  | decide +kernel

theorem ok_root_9_4_1_b8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.r T2_3.r.r T3_9.l.r T4_4.l.r T5_1.l.r suffix4146 = some suffix4147 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.r T2_3.r.r T3_9.l.r T4_4.l.r T5_1.l.r ([774615123135408210] ++ tail) = some tail from by
      intro tail
      rfl) suffix4147
  | decide +kernel

theorem ok_root_9_4_1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.r.v).add T3_9.l.v).add T4_4.l.v).add T5_1.l.v) T1_1.l T2_3.r T3_9.l T4_4.l T5_1.l suffix3801 = some suffix4147 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_3.r T3_9.l T4_4.l T5_1.l suffix3802 = some suffix4147
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4132)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3870)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3866)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3836)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3835)
            · exact ok_root_9_4_1_b8_b0
            · exact ok_root_9_4_1_b8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3865)
            · exact ok_root_9_4_1_b8_b2
            · exact ok_root_9_4_1_b8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3868)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3867)
            · exact ok_root_9_4_1_b8_b4
            · exact ok_root_9_4_1_b8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3869)
            · exact ok_root_9_4_1_b8_b6
            · exact ok_root_9_4_1_b8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4002)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3936)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3903)
            · exact ok_root_9_4_1_b8_b8
            · exact ok_root_9_4_1_b8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3969)
            · exact ok_root_9_4_1_b8_b10
            · exact ok_root_9_4_1_b8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4066)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4035)
            · exact ok_root_9_4_1_b8_b12
            · exact ok_root_9_4_1_b8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4099)
            · exact ok_root_9_4_1_b8_b14
            · exact ok_root_9_4_1_b8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4139)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4136)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4134)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4133)
            · exact ok_root_9_4_1_b8_b16
            · exact ok_root_9_4_1_b8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4135)
            · exact ok_root_9_4_1_b8_b18
            · exact ok_root_9_4_1_b8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4137)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4137)
            · exact ok_root_9_4_1_b8_b20
            · exact ok_root_9_4_1_b8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4138)
            · exact ok_root_9_4_1_b8_b22
            · exact ok_root_9_4_1_b8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4143)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4141)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4140)
            · exact ok_root_9_4_1_b8_b24
            · exact ok_root_9_4_1_b8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4142)
            · exact ok_root_9_4_1_b8_b26
            · exact ok_root_9_4_1_b8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4145)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4144)
            · exact ok_root_9_4_1_b8_b28
            · exact ok_root_9_4_1_b8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4146)
            · exact ok_root_9_4_1_b8_b30
            · exact ok_root_9_4_1_b8_b31

theorem ok_root_9_4_1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.r.v).add T3_9.l.v).add T4_4.l.v).add T5_1.r.v) T1_1.l T2_3.r T3_9.l T4_4.l T5_1.r suffix4147 = some suffix4163 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.r.v).add T3_9.l.v).add T4_4.l.v).add T5_1.r.v) T1_1.l T2_3.r T3_9.l T4_4.l T5_1.r ([0, 1958463313408346202, 1931608841126872778, 1152917200182946050, 2390597771545962266, 2597675393424418570, 2363778483644999002, 2561778537616680378, 1769470459369699826, 1679662349085427618, 2192720862901487442, 1823434489072862970, 2174468969662826242, 2183599314052474306, 1598316080874678538, 1553447210083739538] ++ tail) = some tail from by
      intro tail
      rfl) suffix4163
  | decide +kernel

theorem ok_root_9_4_1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.r.v).add T3_9.l.v).add T4_4.r.v).add T5_1.l.v) T1_1.l T2_3.r T3_9.l T4_4.r T5_1.l suffix4163 = some suffix4278 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.r.v).add T3_9.l.v).add T4_4.r.v).add T5_1.l.v) T1_1.l T2_3.r T3_9.l T4_4.r T5_1.l ([0, 666529962642544330, 1382601192352105842, 17, 8802690988468634, 17, 17, 1328558970578309990, 0, 107, 107, 17, 17, 55, 55, 55, 55, 55, 719, 2544274783503847430, 2697387902923755638, 55, 55, 55, 55, 719, 719, 17, 17, 719, 719, 17, 17, 719, 719, 719, 17, 55, 719, 17, 17, 1652792107154272670, 2148213291971145974, 0, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 17, 17, 17, 17, 55, 17, 90069802398996434, 55, 414197214286378658, 55, 55, 55, 17, 55, 0, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 17, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 567451637677487514, 1238486772488434802, 17, 17, 17, 1152918048931697810, 1751895864117232558, 17, 162126839202002938, 909723369143412402, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix4278
  | decide +kernel

theorem ok_root_9_4_1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.r.v).add T3_9.l.v).add T4_4.r.v).add T5_1.r.v) T1_1.l T2_3.r T3_9.l T4_4.r T5_1.r suffix4278 = some suffix4295 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.r.v).add T3_9.l.v).add T4_4.r.v).add T5_1.r.v) T1_1.l T2_3.r T3_9.l T4_4.r T5_1.r ([0, 17, 17, 2382021580317705102, 2543913672529560674, 2454369445140660574, 17, 1652816801523926426, 2111840787286009298, 17, 17, 2210770445243237474, 13, 17, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix4295
  | decide +kernel

theorem ok_root_9_4_1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.r.v).add T3_9.r.v).add T4_4.l.v).add T5_1.l.v) T1_1.l T2_3.r T3_9.r T4_4.l T5_1.l suffix4295 = some suffix4308 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.r.v).add T3_9.r.v).add T4_4.l.v).add T5_1.l.v) T1_1.l T2_3.r T3_9.r T4_4.l T5_1.l ([0, 8160877561809866, 8670235760045010, 7857636327337390, 134515974031285838, 8099519667211250, 8793347012570098, 7857867777961086, 8257489511316678, 8195624626891814, 8783988895161494, 8310067847858978, 8907206654864122] ++ tail) = some tail from by
      intro tail
      rfl) suffix4308
  | decide +kernel

theorem ok_root_9_4_1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.r.v).add T3_9.r.v).add T4_4.l.v).add T5_1.r.v) T1_1.l T2_3.r T3_9.r T4_4.l T5_1.r suffix4308 = some suffix4311 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.r.v).add T3_9.r.v).add T4_4.l.v).add T5_1.r.v) T1_1.l T2_3.r T3_9.r T4_4.l T5_1.r ([0, 783622529272625874, 693550278834940442] ++ tail) = some tail from by
      intro tail
      rfl) suffix4311
  | decide +kernel

theorem ok_root_9_4_1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.r.v).add T3_9.r.v).add T4_4.r.v).add T5_1.l.v) T1_1.l T2_3.r T3_9.r T4_4.r T5_1.l suffix4311 = some suffix4324 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.r.v).add T3_9.r.v).add T4_4.r.v).add T5_1.l.v) T1_1.l T2_3.r T3_9.r T4_4.r T5_1.l ([0, 17, 17, 8372249499798122, 90069280202238362, 8671444857878754, 17, 8046974727203690, 8468543676549946, 17, 8450925117631010, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix4324
  | decide +kernel

theorem ok_root_9_4_1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.r.v).add T3_9.r.v).add T4_4.r.v).add T5_1.r.v) T1_1.l T2_3.r T3_9.r T4_4.r T5_1.r suffix4324 = some suffix4332 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.r.v).add T3_9.r.v).add T4_4.r.v).add T5_1.r.v) T1_1.l T2_3.r T3_9.r T4_4.r T5_1.r ([0, 882701900738857082, 17, 17, 17, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix4332
  | decide +kernel

theorem ok_root_9_4_1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.l.v).add T3_9.l.v).add T4_4.l.v).add T5_1.l.v) T1_1.r T2_3.l T3_9.l T4_4.l T5_1.l suffix4332 = some suffix4332 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.l.v).add T3_9.l.v).add T4_4.l.v).add T5_1.l.v) T1_1.r T2_3.l T3_9.l T4_4.l T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4332
  | decide +kernel

theorem ok_root_9_4_1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.l.v).add T3_9.l.v).add T4_4.l.v).add T5_1.r.v) T1_1.r T2_3.l T3_9.l T4_4.l T5_1.r suffix4332 = some suffix4332 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.l.v).add T3_9.l.v).add T4_4.l.v).add T5_1.r.v) T1_1.r T2_3.l T3_9.l T4_4.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4332
  | decide +kernel

theorem ok_root_9_4_1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.l.v).add T3_9.l.v).add T4_4.r.v).add T5_1.l.v) T1_1.r T2_3.l T3_9.l T4_4.r T5_1.l suffix4332 = some suffix4332 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.l.v).add T3_9.l.v).add T4_4.r.v).add T5_1.l.v) T1_1.r T2_3.l T3_9.l T4_4.r T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4332
  | decide +kernel

theorem ok_root_9_4_1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.l.v).add T3_9.l.v).add T4_4.r.v).add T5_1.r.v) T1_1.r T2_3.l T3_9.l T4_4.r T5_1.r suffix4332 = some suffix4332 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.l.v).add T3_9.l.v).add T4_4.r.v).add T5_1.r.v) T1_1.r T2_3.l T3_9.l T4_4.r T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4332
  | decide +kernel

theorem ok_root_9_4_1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.l.v).add T3_9.r.v).add T4_4.l.v).add T5_1.l.v) T1_1.r T2_3.l T3_9.r T4_4.l T5_1.l suffix4332 = some suffix4332 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.l.v).add T3_9.r.v).add T4_4.l.v).add T5_1.l.v) T1_1.r T2_3.l T3_9.r T4_4.l T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4332
  | decide +kernel

theorem ok_root_9_4_1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.l.v).add T3_9.r.v).add T4_4.l.v).add T5_1.r.v) T1_1.r T2_3.l T3_9.r T4_4.l T5_1.r suffix4332 = some suffix4332 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.l.v).add T3_9.r.v).add T4_4.l.v).add T5_1.r.v) T1_1.r T2_3.l T3_9.r T4_4.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4332
  | decide +kernel

theorem ok_root_9_4_1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.l.v).add T3_9.r.v).add T4_4.r.v).add T5_1.l.v) T1_1.r T2_3.l T3_9.r T4_4.r T5_1.l suffix4332 = some suffix4332 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.l.v).add T3_9.r.v).add T4_4.r.v).add T5_1.l.v) T1_1.r T2_3.l T3_9.r T4_4.r T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4332
  | decide +kernel

theorem ok_root_9_4_1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.l.v).add T3_9.r.v).add T4_4.r.v).add T5_1.r.v) T1_1.r T2_3.l T3_9.r T4_4.r T5_1.r suffix4332 = some suffix4332 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.l.v).add T3_9.r.v).add T4_4.r.v).add T5_1.r.v) T1_1.r T2_3.l T3_9.r T4_4.r T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4332
  | decide +kernel

theorem ok_root_9_4_1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.r.v).add T3_9.l.v).add T4_4.l.v).add T5_1.l.v) T1_1.r T2_3.r T3_9.l T4_4.l T5_1.l suffix4332 = some suffix4333 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.r.v).add T3_9.l.v).add T4_4.l.v).add T5_1.l.v) T1_1.r T2_3.r T3_9.l T4_4.l T5_1.l ([360283760025405506] ++ tail) = some tail from by
      intro tail
      rfl) suffix4333
  | decide +kernel

theorem ok_root_9_4_1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.r.v).add T3_9.l.v).add T4_4.l.v).add T5_1.r.v) T1_1.r T2_3.r T3_9.l T4_4.l T5_1.r suffix4333 = some suffix4334 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.r.v).add T3_9.l.v).add T4_4.l.v).add T5_1.r.v) T1_1.r T2_3.r T3_9.l T4_4.l T5_1.r ([1886300166045050722] ++ tail) = some tail from by
      intro tail
      rfl) suffix4334
  | decide +kernel

theorem ok_root_9_4_1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.r.v).add T3_9.l.v).add T4_4.r.v).add T5_1.l.v) T1_1.r T2_3.r T3_9.l T4_4.r T5_1.l suffix4334 = some suffix4335 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.r.v).add T3_9.l.v).add T4_4.r.v).add T5_1.l.v) T1_1.r T2_3.r T3_9.l T4_4.r T5_1.l ([675536291608045050] ++ tail) = some tail from by
      intro tail
      rfl) suffix4335
  | decide +kernel

theorem ok_root_9_4_1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.r.v).add T3_9.l.v).add T4_4.r.v).add T5_1.r.v) T1_1.r T2_3.r T3_9.l T4_4.r T5_1.r suffix4335 = some suffix4336 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.r.v).add T3_9.l.v).add T4_4.r.v).add T5_1.r.v) T1_1.r T2_3.r T3_9.l T4_4.r T5_1.r ([1859577635376866602] ++ tail) = some tail from by
      intro tail
      rfl) suffix4336
  | decide +kernel

theorem ok_root_9_4_1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.r.v).add T3_9.r.v).add T4_4.l.v).add T5_1.l.v) T1_1.r T2_3.r T3_9.r T4_4.l T5_1.l suffix4336 = some suffix4337 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.r.v).add T3_9.r.v).add T4_4.l.v).add T5_1.l.v) T1_1.r T2_3.r T3_9.r T4_4.l T5_1.l ([8257043020286426] ++ tail) = some tail from by
      intro tail
      rfl) suffix4337
  | decide +kernel

theorem ok_root_9_4_1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.r.v).add T3_9.r.v).add T4_4.l.v).add T5_1.r.v) T1_1.r T2_3.r T3_9.r T4_4.l T5_1.r suffix4337 = some suffix4337 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.r.v).add T3_9.r.v).add T4_4.l.v).add T5_1.r.v) T1_1.r T2_3.r T3_9.r T4_4.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4337
  | decide +kernel

theorem ok_root_9_4_1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.r.v).add T3_9.r.v).add T4_4.r.v).add T5_1.l.v) T1_1.r T2_3.r T3_9.r T4_4.r T5_1.l suffix4337 = some suffix4338 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.r.v).add T3_9.r.v).add T4_4.r.v).add T5_1.l.v) T1_1.r T2_3.r T3_9.r T4_4.r T5_1.l ([8406739248859386] ++ tail) = some tail from by
      intro tail
      rfl) suffix4338
  | decide +kernel

theorem ok_root_9_4_1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.r.v).add T3_9.r.v).add T4_4.r.v).add T5_1.r.v) T1_1.r T2_3.r T3_9.r T4_4.r T5_1.r suffix4338 = some suffix4339 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.r.v).add T3_9.r.v).add T4_4.r.v).add T5_1.r.v) T1_1.r T2_3.r T3_9.r T4_4.r T5_1.r ([495392358756460466] ++ tail) = some tail from by
      intro tail
      rfl) suffix4339
  | decide +kernel

theorem ok_root_9_4_1 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_3.v).add T3_9.v).add T4_4.v).add T5_1.v) T1_1 T2_3 T3_9 T4_4 T5_1 suffix3791 = some suffix4339 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_1 T2_3 T3_9 T4_4 T5_1 suffix3792 = some suffix4339
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4332)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3801)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3800)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3798)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3797)
            · exact ok_root_9_4_1_b0
            · exact ok_root_9_4_1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3799)
            · exact ok_root_9_4_1_b2
            · exact ok_root_9_4_1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3800)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3800)
            · exact ok_root_9_4_1_b4
            · exact ok_root_9_4_1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3801)
            · exact ok_root_9_4_1_b6
            · exact ok_root_9_4_1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4295)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4163)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4147)
            · exact ok_root_9_4_1_b8
            · exact ok_root_9_4_1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4278)
            · exact ok_root_9_4_1_b10
            · exact ok_root_9_4_1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4311)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4308)
            · exact ok_root_9_4_1_b12
            · exact ok_root_9_4_1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4324)
            · exact ok_root_9_4_1_b14
            · exact ok_root_9_4_1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4332)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4332)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4332)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4332)
            · exact ok_root_9_4_1_b16
            · exact ok_root_9_4_1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4332)
            · exact ok_root_9_4_1_b18
            · exact ok_root_9_4_1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4332)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4332)
            · exact ok_root_9_4_1_b20
            · exact ok_root_9_4_1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4332)
            · exact ok_root_9_4_1_b22
            · exact ok_root_9_4_1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4336)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4334)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4333)
            · exact ok_root_9_4_1_b24
            · exact ok_root_9_4_1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4335)
            · exact ok_root_9_4_1_b26
            · exact ok_root_9_4_1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4337)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4337)
            · exact ok_root_9_4_1_b28
            · exact ok_root_9_4_1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4338)
            · exact ok_root_9_4_1_b30
            · exact ok_root_9_4_1_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay01_03
