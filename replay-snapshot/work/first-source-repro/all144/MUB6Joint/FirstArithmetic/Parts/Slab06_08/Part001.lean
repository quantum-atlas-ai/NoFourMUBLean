import MUB6Joint.FirstArithmetic.Parts.Slab06_08.Part000

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab06_08
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_8_10 : run_root_8 T4_10 suffix950 = some suffix950 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix950
  | decide +kernel

theorem ok_root_8_11 : run_root_8 T4_11 suffix950 = some suffix950 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix950
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix489 = some suffix950 := by
  have h12 : allH [] run_root_8 suffix950 = some suffix950 := rfl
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

theorem ok_root_9 : run_root T3_9 suffix950 = some suffix1026 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([0, 0, 0, 4313618002437574662, 3119264348559938714, 0, 9, 2289538484437382906, 9, 2893460428701959970, 9, 0, 0, 3180970697928315614, 9, 2540468942229035810, 0, 9, 0, 1858106541357701858, 1141735477040651350, 1416885435803196354, 430430378189036822, 9, 0, 9, 9, 9, 9, 9, 9, 9, 9, 5, 5, 5, 9, 9, 5, 9, 2173428652089224130, 1488916839130184774, 9, 5, 5, 5, 5, 1984031271624383662, 5, 9, 1542933474580622798, 0, 0, 6978059613625338, 1731576070378280826, 5976623873907610, 322652159625305150, 21, 5, 1911349910896826810, 554768419098983910, 907679756776693046, 6511343158443838, 9, 9, 141461449488166910, 7197584074022254, 682746572851220478, 1172820517635465214, 780550048943165438, 655346210520350718, 889709493400530942, 601558187722719230, 1660667380931492490, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1026
  | decide +kernel

noncomputable def run_root_10 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_6.v).add T2_8.v).add T3_10.v).add v.v) T1_6 T2_8 T3_10 v L5

theorem ok_root_10_0 : run_root_10 T4_0 suffix1026 = some suffix1028 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_0 ([4093779132727699418, 4608243092392744602] ++ tail) = some tail from by
      intro tail
      rfl) suffix1028
  | decide +kernel

theorem ok_root_10_1 : run_root_10 T4_1 suffix1028 = some suffix1150 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_1 ([0, 4075765130494993994, 4391017310782928114, 4012714666833176194, 4273923625793586482, 5, 4607515801166435930, 17, 3778527134521583418, 3643419188453246810, 5, 3904628198718089186, 0, 4409031485614965938, 4607409935005033086, 4608130673274691614, 4391017052477523210, 21, 0, 4382010051109815314, 4544139831207641678, 4382010244450542270, 21, 4607480548318761854, 21, 21, 4607295933268558742, 4607761786695410270, 17, 21, 4102786745590408266, 4445060179919921774, 3958671574551979178, 4291937826760475374, 4246901873200981506, 21, 4354988436308042962, 4607383237371110206, 17, 21, 4165837268920501562, 4607198648065540982, 4608016452578992350, 4608148905015129290, 21, 0, 4607981950920578354, 21, 4607806149051045218, 21, 21, 4607427634187105778, 21, 21, 21, 4607190285453006386, 4607726370084513074, 5, 21, 4607920420573050922, 21, 0, 21, 21, 21, 3850584444941108970, 4084771677330294210, 4607557699484418910, 3787534161546217258, 0, 17, 17, 3814556128924861858, 4075764701229630562, 17, 3922642382463444170, 17, 21, 3976685749831927322, 4318959020910773458, 17, 3796541807502444154, 4129807922213299538, 17, 3832570055105693106, 17, 17, 17, 3724483913064228618, 4003706712063059498, 17, 3814555664930317970, 4608018531026436778, 4607259628651968162, 4608449888254764426, 0, 4237894502055110570, 21, 4309952242390103786, 4607400442875692498, 21, 4066757905185285962, 4562153511858038330, 4607594592223893618, 21, 4607286904726567138, 4607901982270867506, 3949663928729208770, 4363994544708585210, 17, 4102785946366068602, 4607681419375888538, 4129808145173203298, 4607356195443214634, 0, 21, 4607892439349462354, 21, 4607715719363307034, 4607443280637322898, 4608243552414206114, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1150
  | decide +kernel

noncomputable def run_root_10_2 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_6.v).add T2_8.v).add T3_10.v).add T4_2.v).add v.v) T1_6 T2_8 T3_10 T4_2 v

theorem ok_root_10_2_0 : run_root_10_2 T5_0 suffix1150 = some suffix1150 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_2 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1150
  | decide +kernel

theorem ok_root_10_2_1 : run_root_10_2 T5_1 suffix1150 = some suffix1163 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_2 T5_1 ([0, 4607427883978732310, 4571161618084131590, 4391800622282708330, 4003707322291385954, 0, 3760513320118978122, 3526326147909764770, 3499304284058822450, 17, 5, 1743846743763590282, 2568436304010287042] ++ tail) = some tail from by
      intro tail
      rfl) suffix1163
  | decide +kernel

theorem ok_root_10_2_2_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_10.l.v).add T4_2.l.v).add T5_2.l.v) T1_6.l T2_8.l T3_10.l T4_2.l T5_2.l suffix1164 = some suffix1165 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_10.l.v).add T4_2.l.v).add T5_2.l.v) T1_6.l T2_8.l T3_10.l T4_2.l T5_2.l ([4571909079782588422] ++ tail) = some tail from by
      intro tail
      rfl) suffix1165
  | decide +kernel

theorem ok_root_10_2_2_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_10.l.v).add T4_2.l.v).add T5_2.r.v) T1_6.l T2_8.l T3_10.l T4_2.l T5_2.r suffix1165 = some suffix1165 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_10.l.v).add T4_2.l.v).add T5_2.r.v) T1_6.l T2_8.l T3_10.l T4_2.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1165
  | decide +kernel

theorem ok_root_10_2_2_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_10.l.v).add T4_2.r.v).add T5_2.l.v) T1_6.l T2_8.l T3_10.l T4_2.r T5_2.l suffix1165 = some suffix1165 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_10.l.v).add T4_2.r.v).add T5_2.l.v) T1_6.l T2_8.l T3_10.l T4_2.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1165
  | decide +kernel

theorem ok_root_10_2_2_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_10.l.v).add T4_2.r.v).add T5_2.r.v) T1_6.l T2_8.l T3_10.l T4_2.r T5_2.r suffix1165 = some suffix1165 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_10.l.v).add T4_2.r.v).add T5_2.r.v) T1_6.l T2_8.l T3_10.l T4_2.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1165
  | decide +kernel

theorem ok_root_10_2_2_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_10.r.v).add T4_2.l.v).add T5_2.l.v) T1_6.l T2_8.l T3_10.r T4_2.l T5_2.l suffix1165 = some suffix1175 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_10.r.v).add T4_2.l.v).add T5_2.l.v) T1_6.l T2_8.l T3_10.r T4_2.l T5_2.l ([0, 4607665515677938046, 13, 4210873351659807374, 4003707781518107398, 4472082306148831982, 4607594532905066750, 4183851955507200902, 4607339643608383718, 4102787781276770390] ++ tail) = some tail from by
      intro tail
      rfl) suffix1175
  | decide +kernel

theorem ok_root_10_2_2_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_10.r.v).add T4_2.l.v).add T5_2.r.v) T1_6.l T2_8.l T3_10.r T4_2.l T5_2.r suffix1175 = some suffix1176 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_10.r.v).add T4_2.l.v).add T5_2.r.v) T1_6.l T2_8.l T3_10.r T4_2.l T5_2.r ([4023203895909040134] ++ tail) = some tail from by
      intro tail
      rfl) suffix1176
  | decide +kernel

theorem ok_root_10_2_2_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_10.r.v).add T4_2.r.v).add T5_2.l.v) T1_6.l T2_8.l T3_10.r T4_2.r T5_2.l suffix1176 = some suffix1176 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_10.r.v).add T4_2.r.v).add T5_2.l.v) T1_6.l T2_8.l T3_10.r T4_2.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1176
  | decide +kernel

theorem ok_root_10_2_2_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_10.r.v).add T4_2.r.v).add T5_2.r.v) T1_6.l T2_8.l T3_10.r T4_2.r T5_2.r suffix1176 = some suffix1176 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_10.r.v).add T4_2.r.v).add T5_2.r.v) T1_6.l T2_8.l T3_10.r T4_2.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1176
  | decide +kernel

theorem ok_root_10_2_2_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_10.l.v).add T4_2.l.v).add T5_2.l.v) T1_6.l T2_8.r T3_10.l T4_2.l T5_2.l suffix1176 = some suffix1177 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_10.l.v).add T4_2.l.v).add T5_2.l.v) T1_6.l T2_8.r T3_10.l T4_2.l T5_2.l ([4608610889262805678] ++ tail) = some tail from by
      intro tail
      rfl) suffix1177
  | decide +kernel

theorem ok_root_10_2_2_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_10.l.v).add T4_2.l.v).add T5_2.r.v) T1_6.l T2_8.r T3_10.l T4_2.l T5_2.r suffix1177 = some suffix1177 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_10.l.v).add T4_2.l.v).add T5_2.r.v) T1_6.l T2_8.r T3_10.l T4_2.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1177
  | decide +kernel

theorem ok_root_10_2_2_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_10.l.v).add T4_2.r.v).add T5_2.l.v) T1_6.l T2_8.r T3_10.l T4_2.r T5_2.l suffix1177 = some suffix1177 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_10.l.v).add T4_2.r.v).add T5_2.l.v) T1_6.l T2_8.r T3_10.l T4_2.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1177
  | decide +kernel

theorem ok_root_10_2_2_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_10.l.v).add T4_2.r.v).add T5_2.r.v) T1_6.l T2_8.r T3_10.l T4_2.r T5_2.r suffix1177 = some suffix1177 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_10.l.v).add T4_2.r.v).add T5_2.r.v) T1_6.l T2_8.r T3_10.l T4_2.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1177
  | decide +kernel

theorem ok_root_10_2_2_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_10.r.v).add T4_2.l.v).add T5_2.l.v) T1_6.l T2_8.r T3_10.r T4_2.l T5_2.l suffix1177 = some suffix1227 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_10.r.v).add T4_2.l.v).add T5_2.l.v) T1_6.l T2_8.r T3_10.r T4_2.l T5_2.l ([0, 4608175748761736078, 4607956069514679166, 4608470168233902574, 4365548818972808818, 4609121138399212770, 4607586247698076778, 4608139838675153638, 4283775976309002902, 4419433153849667590, 4607243483320202362, 0, 21, 1, 1, 4607208109466686826, 1, 1, 21, 21, 4608070453066495154, 21, 21, 4607771694847915322, 1, 4454067795320128938, 21, 4255909833314489078, 1, 4237895038741489226, 4607523888339559586, 3967679474019968006, 1, 21, 21, 4607568938610652498, 4608478273063682966, 4607392637946460186, 21, 4607208616364398058, 4608227833210438682, 4148307837191402038, 4167091146160390150, 5, 4608865541397181826, 4249087951197180838, 4401027808973821746, 4608707464631236050, 3627020053431457338, 4357095791144211206] ++ tail) = some tail from by
      intro tail
      rfl) suffix1227
  | decide +kernel

theorem ok_root_10_2_2_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_10.r.v).add T4_2.l.v).add T5_2.r.v) T1_6.l T2_8.r T3_10.r T4_2.l T5_2.r suffix1227 = some suffix1233 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_10.r.v).add T4_2.l.v).add T5_2.r.v) T1_6.l T2_8.r T3_10.r T4_2.l T5_2.r ([0, 4608785629731995982, 4608645098016473454, 21, 4609419110270788722, 4601247892434403334] ++ tail) = some tail from by
      intro tail
      rfl) suffix1233
  | decide +kernel

theorem ok_root_10_2_2_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_10.r.v).add T4_2.r.v).add T5_2.l.v) T1_6.l T2_8.r T3_10.r T4_2.r T5_2.l suffix1233 = some suffix1234 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_10.r.v).add T4_2.r.v).add T5_2.l.v) T1_6.l T2_8.r T3_10.r T4_2.r T5_2.l ([1891132846073192454] ++ tail) = some tail from by
      intro tail
      rfl) suffix1234
  | decide +kernel

theorem ok_root_10_2_2_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_10.r.v).add T4_2.r.v).add T5_2.r.v) T1_6.l T2_8.r T3_10.r T4_2.r T5_2.r suffix1234 = some suffix1234 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_10.r.v).add T4_2.r.v).add T5_2.r.v) T1_6.l T2_8.r T3_10.r T4_2.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1234
  | decide +kernel

theorem ok_root_10_2_2_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_10.l.v).add T4_2.l.v).add T5_2.l.v) T1_6.r T2_8.l T3_10.l T4_2.l T5_2.l suffix1234 = some suffix1239 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_10.l.v).add T4_2.l.v).add T5_2.l.v) T1_6.r T2_8.l T3_10.l T4_2.l T5_2.l ([0, 4246901865428554874, 4607312577344930398, 9, 4336972990628029498] ++ tail) = some tail from by
      intro tail
      rfl) suffix1239
  | decide +kernel

theorem ok_root_10_2_2_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_10.l.v).add T4_2.l.v).add T5_2.r.v) T1_6.r T2_8.l T3_10.l T4_2.l T5_2.r suffix1239 = some suffix1240 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_10.l.v).add T4_2.l.v).add T5_2.r.v) T1_6.r T2_8.l T3_10.l T4_2.l T5_2.r ([4608173615167381518] ++ tail) = some tail from by
      intro tail
      rfl) suffix1240
  | decide +kernel

theorem ok_root_10_2_2_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_10.l.v).add T4_2.r.v).add T5_2.l.v) T1_6.r T2_8.l T3_10.l T4_2.r T5_2.l suffix1240 = some suffix1240 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_10.l.v).add T4_2.r.v).add T5_2.l.v) T1_6.r T2_8.l T3_10.l T4_2.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1240
  | decide +kernel

theorem ok_root_10_2_2_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_10.l.v).add T4_2.r.v).add T5_2.r.v) T1_6.r T2_8.l T3_10.l T4_2.r T5_2.r suffix1240 = some suffix1240 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_10.l.v).add T4_2.r.v).add T5_2.r.v) T1_6.r T2_8.l T3_10.l T4_2.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1240
  | decide +kernel

theorem ok_root_10_2_2_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_10.r.v).add T4_2.l.v).add T5_2.l.v) T1_6.r T2_8.l T3_10.r T4_2.l T5_2.l suffix1240 = some suffix1263 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_10.r.v).add T4_2.l.v).add T5_2.l.v) T1_6.r T2_8.l T3_10.r T4_2.l T5_2.l ([0, 3859592262847169658, 4183851230010671750, 3652426722795373794, 3958671325767172886, 4012714718930437354, 4454067164753257150, 3985693478168322766, 4256269627557429254, 3751506000454649194, 4147822501459485558, 3544340800317309830, 3985790050475270150, 9, 17, 3643419051203626210, 3706469626467034690, 4048742760220239058, 4012766860655944270, 3458771724069988010, 3751505347754337642, 3179548805273617802, 3517318356705272598] ++ tail) = some tail from by
      intro tail
      rfl) suffix1263
  | decide +kernel

theorem ok_root_10_2_2_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_10.r.v).add T4_2.l.v).add T5_2.r.v) T1_6.r T2_8.l T3_10.r T4_2.l T5_2.r suffix1263 = some suffix1269 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_10.r.v).add T4_2.l.v).add T5_2.r.v) T1_6.r T2_8.l T3_10.r T4_2.l T5_2.r ([0, 4607778177268441302, 4607505712940425422, 4607355329509147254, 4373001306292937486, 3860180313261752326] ++ tail) = some tail from by
      intro tail
      rfl) suffix1269
  | decide +kernel

theorem ok_root_10_2_2_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_10.r.v).add T4_2.r.v).add T5_2.l.v) T1_6.r T2_8.l T3_10.r T4_2.r T5_2.l suffix1269 = some suffix1270 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_10.r.v).add T4_2.r.v).add T5_2.l.v) T1_6.r T2_8.l T3_10.r T4_2.r T5_2.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1270
  | decide +kernel

theorem ok_root_10_2_2_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_10.r.v).add T4_2.r.v).add T5_2.r.v) T1_6.r T2_8.l T3_10.r T4_2.r T5_2.r suffix1270 = some suffix1270 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_10.r.v).add T4_2.r.v).add T5_2.r.v) T1_6.r T2_8.l T3_10.r T4_2.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1270
  | decide +kernel

theorem ok_root_10_2_2_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_10.l.v).add T4_2.l.v).add T5_2.l.v) T1_6.r T2_8.r T3_10.l T4_2.l T5_2.l suffix1270 = some suffix1271 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_10.l.v).add T4_2.l.v).add T5_2.l.v) T1_6.r T2_8.r T3_10.l T4_2.l T5_2.l ([4607954571992544586] ++ tail) = some tail from by
      intro tail
      rfl) suffix1271
  | decide +kernel

theorem ok_root_10_2_2_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_10.l.v).add T4_2.l.v).add T5_2.r.v) T1_6.r T2_8.r T3_10.l T4_2.l T5_2.r suffix1271 = some suffix1272 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_10.l.v).add T4_2.l.v).add T5_2.r.v) T1_6.r T2_8.r T3_10.l T4_2.l T5_2.r ([4609382051342615206] ++ tail) = some tail from by
      intro tail
      rfl) suffix1272
  | decide +kernel

theorem ok_root_10_2_2_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_10.l.v).add T4_2.r.v).add T5_2.l.v) T1_6.r T2_8.r T3_10.l T4_2.r T5_2.l suffix1272 = some suffix1273 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_10.l.v).add T4_2.r.v).add T5_2.l.v) T1_6.r T2_8.r T3_10.l T4_2.r T5_2.l ([3433997253688169658] ++ tail) = some tail from by
      intro tail
      rfl) suffix1273
  | decide +kernel

theorem ok_root_10_2_2_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_10.l.v).add T4_2.r.v).add T5_2.r.v) T1_6.r T2_8.r T3_10.l T4_2.r T5_2.r suffix1273 = some suffix1273 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_10.l.v).add T4_2.r.v).add T5_2.r.v) T1_6.r T2_8.r T3_10.l T4_2.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1273
  | decide +kernel

theorem ok_root_10_2_2_b28_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.l.v).add T3_10.r.l.v).add T4_2.l.l.v).add T5_2.l.l.v) T1_6.r.l T2_8.r.l T3_10.r.l T4_2.l.l T5_2.l.l suffix1274 = some suffix1275 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.l.v).add T3_10.r.l.v).add T4_2.l.l.v).add T5_2.l.l.v) T1_6.r.l T2_8.r.l T3_10.r.l T4_2.l.l T5_2.l.l ([4373002895269393850] ++ tail) = some tail from by
      intro tail
      rfl) suffix1275
  | decide +kernel

theorem ok_root_10_2_2_b28_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.l.v).add T3_10.r.l.v).add T4_2.l.l.v).add T5_2.l.r.v) T1_6.r.l T2_8.r.l T3_10.r.l T4_2.l.l T5_2.l.r suffix1275 = some suffix1305 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.l.v).add T3_10.r.l.v).add T4_2.l.l.v).add T5_2.l.r.v) T1_6.r.l T2_8.r.l T3_10.r.l T4_2.l.l T5_2.l.r ([0, 21, 21, 4553146906805113478, 4363995506713609682, 21, 4210873399222612862, 4607655513345761462, 21, 5, 21, 21, 4607471718179788138, 4608319505797563350, 4354988032836814298, 21, 4246901814224384974, 4607619882590675294, 4129808128555615850, 4607303351151551698, 3949664333013869722, 4607259431713554806, 21, 21, 4607471276142146954, 4608253106001642514, 4607216137079093218, 21, 4499103624689309202, 4607971802664395890] ++ tail) = some tail from by
      intro tail
      rfl) suffix1305
  | decide +kernel

theorem ok_root_10_2_2_b28_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.l.v).add T3_10.r.l.v).add T4_2.l.r.v).add T5_2.l.l.v) T1_6.r.l T2_8.r.l T3_10.r.l T4_2.l.r T5_2.l.l suffix1305 = some suffix1306 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.l.v).add T3_10.r.l.v).add T4_2.l.r.v).add T5_2.l.l.v) T1_6.r.l T2_8.r.l T3_10.r.l T4_2.l.r T5_2.l.l ([4292079299688666038] ++ tail) = some tail from by
      intro tail
      rfl) suffix1306
  | decide +kernel

theorem ok_root_10_2_2_b28_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.l.v).add T3_10.r.l.v).add T4_2.l.r.v).add T5_2.l.r.v) T1_6.r.l T2_8.r.l T3_10.r.l T4_2.l.r T5_2.l.r suffix1306 = some suffix1307 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.l.v).add T3_10.r.l.v).add T4_2.l.r.v).add T5_2.l.r.v) T1_6.r.l T2_8.r.l T3_10.r.l T4_2.l.r T5_2.l.r ([4607919860201738398] ++ tail) = some tail from by
      intro tail
      rfl) suffix1307
  | decide +kernel

theorem ok_root_10_2_2_b28_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.l.v).add T3_10.r.r.v).add T4_2.l.l.v).add T5_2.l.l.v) T1_6.r.l T2_8.r.l T3_10.r.r T4_2.l.l T5_2.l.l suffix1307 = some suffix1308 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.l.v).add T3_10.r.r.v).add T4_2.l.l.v).add T5_2.l.l.v) T1_6.r.l T2_8.r.l T3_10.r.r T4_2.l.l T5_2.l.l ([4012714980575045194] ++ tail) = some tail from by
      intro tail
      rfl) suffix1308
  | decide +kernel

theorem ok_root_10_2_2_b28_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.l.v).add T3_10.r.r.v).add T4_2.l.l.v).add T5_2.l.r.v) T1_6.r.l T2_8.r.l T3_10.r.r T4_2.l.l T5_2.l.r suffix1308 = some suffix1341 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.l.v).add T3_10.r.r.v).add T4_2.l.l.v).add T5_2.l.r.v) T1_6.r.l T2_8.r.l T3_10.r.r T4_2.l.l T5_2.l.r ([0, 4147822784503088738, 4607365267035186362, 3922643082898719842, 4607295113924370662, 3958671642910443242, 4526124706282939730, 3679448745693783346, 4327966572520808990, 4607260426404370434, 21, 4499104092450625034, 4608051448072348730, 4418038954705541242, 4607725974620489570, 4147823364138620634, 1675, 3922642614214903530, 4445059578343540082, 3688455631675966810, 4273922896341901982, 3760513087574714210, 4210872543497635370, 3481290117293319682, 3958671111027213262, 4354988263930329178, 4607637679119017810, 4138815740076414682, 4607637782869206250, 4129808351088576706, 4607373985088948186, 3841578237407881090, 1675] ++ tail) = some tail from by
      intro tail
      rfl) suffix1341
  | decide +kernel

theorem ok_root_10_2_2_b28_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.l.v).add T3_10.r.r.v).add T4_2.l.r.v).add T5_2.l.l.v) T1_6.r.l T2_8.r.l T3_10.r.r T4_2.l.r T5_2.l.l suffix1341 = some suffix1342 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.l.v).add T3_10.r.r.v).add T4_2.l.r.v).add T5_2.l.l.v) T1_6.r.l T2_8.r.l T3_10.r.r T4_2.l.r T5_2.l.l ([3760514020583986266] ++ tail) = some tail from by
      intro tail
      rfl) suffix1342
  | decide +kernel

theorem ok_root_10_2_2_b28_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.l.v).add T3_10.r.r.v).add T4_2.l.r.v).add T5_2.l.r.v) T1_6.r.l T2_8.r.l T3_10.r.r T4_2.l.r T5_2.l.r suffix1342 = some suffix1373 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.l.v).add T3_10.r.r.v).add T4_2.l.r.v).add T5_2.l.r.v) T1_6.r.l T2_8.r.l T3_10.r.r T4_2.l.r T5_2.l.r ([0, 3341942958144446854, 1, 1, 3161535322027999774, 1, 1, 3958866287945323142, 4014117532835405830, 2478461498637783398, 1, 3553445658495488998, 1675, 2126899690787803542, 1, 3224664349231866574, 3333444716810240094, 2261905433643508238, 1, 2981390915892429758, 3224945210029211742, 2027481007616885318, 1, 3706470696558752786, 4157603491567960126, 2415138064193958598, 2452045469771816966, 3305650397981308226, 1675, 2081559817013453582, 2091537940829069318] ++ tail) = some tail from by
      intro tail
      rfl) suffix1373
  | decide +kernel

theorem ok_root_10_2_2_b28_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.r.v).add T3_10.r.l.v).add T4_2.l.l.v).add T5_2.l.l.v) T1_6.r.l T2_8.r.r T3_10.r.l T4_2.l.l T5_2.l.l suffix1373 = some suffix1374 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.r.v).add T3_10.r.l.v).add T4_2.l.l.v).add T5_2.l.l.v) T1_6.r.l T2_8.r.r T3_10.r.l T4_2.l.l T5_2.l.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1374
  | decide +kernel

theorem ok_root_10_2_2_b28_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.r.v).add T3_10.r.l.v).add T4_2.l.l.v).add T5_2.l.r.v) T1_6.r.l T2_8.r.r T3_10.r.l T4_2.l.l T5_2.l.r suffix1374 = some suffix1375 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.r.v).add T3_10.r.l.v).add T4_2.l.l.v).add T5_2.l.r.v) T1_6.r.l T2_8.r.r T3_10.r.l T4_2.l.l T5_2.l.r ([4608434086573692546] ++ tail) = some tail from by
      intro tail
      rfl) suffix1375
  | decide +kernel

theorem ok_root_10_2_2_b28_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.r.v).add T3_10.r.l.v).add T4_2.l.r.v).add T5_2.l.l.v) T1_6.r.l T2_8.r.r T3_10.r.l T4_2.l.r T5_2.l.l suffix1375 = some suffix1376 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.r.v).add T3_10.r.l.v).add T4_2.l.r.v).add T5_2.l.l.v) T1_6.r.l T2_8.r.r T3_10.r.l T4_2.l.r T5_2.l.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1376
  | decide +kernel

theorem ok_root_10_2_2_b28_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.r.v).add T3_10.r.l.v).add T4_2.l.r.v).add T5_2.l.r.v) T1_6.r.l T2_8.r.r T3_10.r.l T4_2.l.r T5_2.l.r suffix1376 = some suffix1377 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.r.v).add T3_10.r.l.v).add T4_2.l.r.v).add T5_2.l.r.v) T1_6.r.l T2_8.r.r T3_10.r.l T4_2.l.r T5_2.l.r ([4230765226053604538] ++ tail) = some tail from by
      intro tail
      rfl) suffix1377
  | decide +kernel

theorem ok_root_10_2_2_b28_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.r.v).add T3_10.r.r.v).add T4_2.l.l.v).add T5_2.l.l.v) T1_6.r.l T2_8.r.r T3_10.r.r T4_2.l.l T5_2.l.l suffix1377 = some suffix1378 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.r.v).add T3_10.r.r.v).add T4_2.l.l.v).add T5_2.l.l.v) T1_6.r.l T2_8.r.r T3_10.r.r T4_2.l.l T5_2.l.l ([4508331253748996146] ++ tail) = some tail from by
      intro tail
      rfl) suffix1378
  | decide +kernel

theorem ok_root_10_2_2_b28_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.r.v).add T3_10.r.r.v).add T4_2.l.l.v).add T5_2.l.r.v) T1_6.r.l T2_8.r.r T3_10.r.r T4_2.l.l T5_2.l.r suffix1378 = some suffix1411 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.r.v).add T3_10.r.r.v).add T4_2.l.l.v).add T5_2.l.r.v) T1_6.r.l T2_8.r.r T3_10.r.r T4_2.l.l T5_2.l.r ([0, 21, 21, 4553850871460403370, 4608689120951990074, 4607621164088015450, 21, 4607507382191331698, 1675, 21, 21, 5, 21, 21, 21, 4347173513690356554, 4609014815749913194, 4607550499435665954, 21, 4607454125150542122, 1675, 4607278009295805106, 4607980871844456882, 4463075285935675874, 1675, 21, 21, 4374111175420418802, 4608908825155164698, 4607893692215671846, 21, 4481846044535036906, 4608689154384698082] ++ tail) = some tail from by
      intro tail
      rfl) suffix1411
  | decide +kernel

theorem ok_root_10_2_2_b28_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.r.v).add T3_10.r.r.v).add T4_2.l.r.v).add T5_2.l.l.v) T1_6.r.l T2_8.r.r T3_10.r.r T4_2.l.r T5_2.l.l suffix1411 = some suffix1412 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.r.v).add T3_10.r.r.v).add T4_2.l.r.v).add T5_2.l.l.v) T1_6.r.l T2_8.r.r T3_10.r.r T4_2.l.r T5_2.l.l ([3500413368685041482] ++ tail) = some tail from by
      intro tail
      rfl) suffix1412
  | decide +kernel

theorem ok_root_10_2_2_b28_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.r.v).add T3_10.r.r.v).add T4_2.l.r.v).add T5_2.l.r.v) T1_6.r.l T2_8.r.r T3_10.r.r T4_2.l.r T5_2.l.r suffix1412 = some suffix1444 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.r.v).add T3_10.r.r.v).add T4_2.l.r.v).add T5_2.l.r.v) T1_6.r.l T2_8.r.r T3_10.r.r T4_2.l.r T5_2.l.r ([0, 3716748835393902274, 4609208494946718582, 2740136434739451002, 3020511156952788998, 3653351441403221858, 1675, 2424665030826972394, 2588095794976952326, 5, 4321523355162253298, 3272923712139040098, 3564022288363821522, 4366427804628162794, 2677358691916716074, 3002752182702315002, 3806341363880957762, 1675, 2721708551515935970, 3029139789820932102, 1675, 1675, 2352079671643927914, 1675, 5, 4510340021923879066, 5, 3308732332264920538, 3617687209135577698, 1675, 2650011596004268202, 1679] ++ tail) = some tail from by
      intro tail
      rfl) suffix1444
  | decide +kernel

theorem ok_root_10_2_2_b28_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.l.v).add T3_10.r.l.v).add T4_2.l.l.v).add T5_2.l.l.v) T1_6.r.r T2_8.r.l T3_10.r.l T4_2.l.l T5_2.l.l suffix1444 = some suffix1445 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.l.v).add T3_10.r.l.v).add T4_2.l.l.v).add T5_2.l.l.v) T1_6.r.r T2_8.r.l T3_10.r.l T4_2.l.l T5_2.l.l ([3940656875851200274] ++ tail) = some tail from by
      intro tail
      rfl) suffix1445
  | decide +kernel

theorem ok_root_10_2_2_b28_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.l.v).add T3_10.r.l.v).add T4_2.l.l.v).add T5_2.l.r.v) T1_6.r.r T2_8.r.l T3_10.r.l T4_2.l.l T5_2.l.r suffix1445 = some suffix1446 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.l.v).add T3_10.r.l.v).add T4_2.l.l.v).add T5_2.l.r.v) T1_6.r.r T2_8.r.l T3_10.r.l T4_2.l.l T5_2.l.r ([4541009801832593114] ++ tail) = some tail from by
      intro tail
      rfl) suffix1446
  | decide +kernel

theorem ok_root_10_2_2_b28_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.l.v).add T3_10.r.l.v).add T4_2.l.r.v).add T5_2.l.l.v) T1_6.r.r T2_8.r.l T3_10.r.l T4_2.l.r T5_2.l.l suffix1446 = some suffix1447 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.l.v).add T3_10.r.l.v).add T4_2.l.r.v).add T5_2.l.l.v) T1_6.r.r T2_8.r.l T3_10.r.l T4_2.l.r T5_2.l.l ([3832570794710889938] ++ tail) = some tail from by
      intro tail
      rfl) suffix1447
  | decide +kernel

theorem ok_root_10_2_2_b28_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.l.v).add T3_10.r.l.v).add T4_2.l.r.v).add T5_2.l.r.v) T1_6.r.r T2_8.r.l T3_10.r.l T4_2.l.r T5_2.l.r suffix1447 = some suffix1448 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.l.v).add T3_10.r.l.v).add T4_2.l.r.v).add T5_2.l.r.v) T1_6.r.r T2_8.r.l T3_10.r.l T4_2.l.r T5_2.l.r ([4121310442390897558] ++ tail) = some tail from by
      intro tail
      rfl) suffix1448
  | decide +kernel

theorem ok_root_10_2_2_b28_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.l.v).add T3_10.r.r.v).add T4_2.l.l.v).add T5_2.l.l.v) T1_6.r.r T2_8.r.l T3_10.r.r T4_2.l.l T5_2.l.l suffix1448 = some suffix1449 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.l.v).add T3_10.r.r.v).add T4_2.l.l.v).add T5_2.l.l.v) T1_6.r.r T2_8.r.l T3_10.r.r T4_2.l.l T5_2.l.l ([3607390597605066626] ++ tail) = some tail from by
      intro tail
      rfl) suffix1449
  | decide +kernel

theorem ok_root_10_2_2_b28_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.l.v).add T3_10.r.r.v).add T4_2.l.l.v).add T5_2.l.r.v) T1_6.r.r T2_8.r.l T3_10.r.r T4_2.l.l T5_2.l.r suffix1449 = some suffix1482 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.l.v).add T3_10.r.r.v).add T4_2.l.l.v).add T5_2.l.r.v) T1_6.r.r T2_8.r.l T3_10.r.r T4_2.l.l T5_2.l.r ([0, 3769520063726028626, 4201865009554228770, 3517318631087703562, 3985692262475555822, 3607390554282461114, 3985692399004362434, 3332671132038530714, 3706469291393213674, 4138815275767384226, 4607364794269984706, 3886613877543217010, 4607259250485986706, 3922642579368601850, 4481088288783648842, 3625405201975150586, 1675, 3643419119599675298, 4039735208296171178, 3386714044359165578, 3787533604035462346, 17, 3823562632114407218, 3206570170707150602, 3517317883755832746, 3976685500295932138, 4571159800689002546, 3706469651993356258, 4373001357655631458, 3769520028921669938, 4255908092809537706, 3458771801089763418, 1675] ++ tail) = some tail from by
      intro tail
      rfl) suffix1482
  | decide +kernel

theorem ok_root_10_2_2_b28_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.l.v).add T3_10.r.r.v).add T4_2.l.r.v).add T5_2.l.l.v) T1_6.r.r T2_8.r.l T3_10.r.r T4_2.l.r T5_2.l.l suffix1482 = some suffix1483 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.l.v).add T3_10.r.r.v).add T4_2.l.r.v).add T5_2.l.l.v) T1_6.r.r T2_8.r.l T3_10.r.r T4_2.l.r T5_2.l.l ([3242599397733738122] ++ tail) = some tail from by
      intro tail
      rfl) suffix1483
  | decide +kernel

theorem ok_root_10_2_2_b28_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.l.v).add T3_10.r.r.v).add T4_2.l.r.v).add T5_2.l.r.v) T1_6.r.r T2_8.r.l T3_10.r.r T4_2.l.r T5_2.l.r suffix1483 = some suffix1515 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.l.v).add T3_10.r.r.v).add T4_2.l.r.v).add T5_2.l.r.v) T1_6.r.r T2_8.r.l T3_10.r.r T4_2.l.r T5_2.l.r ([0, 3080469717120975838, 3189179711685329358, 9, 9, 2846282639241585866, 3053667377463304694, 1973279250485961550, 1955936967114326350, 3440757854612346194, 1675, 2333892628872037342, 2361726851629334918, 1675, 1675, 2018315547406795834, 1675, 9, 3027014640080364270, 9, 2711174401304151434, 2873479102665900854, 9, 1856751955908067950, 3242599123115984426, 3544875597331104710, 9, 2244509781008147150, 2927347294843365114, 1675, 1919148063962187058, 1683] ++ tail) = some tail from by
      intro tail
      rfl) suffix1515
  | decide +kernel

theorem ok_root_10_2_2_b28_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.r.v).add T3_10.r.l.v).add T4_2.l.l.v).add T5_2.l.l.v) T1_6.r.r T2_8.r.r T3_10.r.l T4_2.l.l T5_2.l.l suffix1515 = some suffix1516 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.r.v).add T3_10.r.l.v).add T4_2.l.l.v).add T5_2.l.l.v) T1_6.r.r T2_8.r.r T3_10.r.l T4_2.l.l T5_2.l.l ([4364188935115511978] ++ tail) = some tail from by
      intro tail
      rfl) suffix1516
  | decide +kernel

theorem ok_root_10_2_2_b28_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.r.v).add T3_10.r.l.v).add T4_2.l.l.v).add T5_2.l.r.v) T1_6.r.r T2_8.r.r T3_10.r.l T4_2.l.l T5_2.l.r suffix1516 = some suffix1517 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.r.v).add T3_10.r.l.v).add T4_2.l.l.v).add T5_2.l.r.v) T1_6.r.r T2_8.r.r T3_10.r.l T4_2.l.l T5_2.l.r ([4607954090122155970] ++ tail) = some tail from by
      intro tail
      rfl) suffix1517
  | decide +kernel

theorem ok_root_10_2_2_b28_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.r.v).add T3_10.r.l.v).add T4_2.l.r.v).add T5_2.l.l.v) T1_6.r.r T2_8.r.r T3_10.r.l T4_2.l.r T5_2.l.l suffix1517 = some suffix1518 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.r.v).add T3_10.r.l.v).add T4_2.l.r.v).add T5_2.l.l.v) T1_6.r.r T2_8.r.r T3_10.r.l T4_2.l.r T5_2.l.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1518
  | decide +kernel

theorem ok_root_10_2_2_b28_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.r.v).add T3_10.r.l.v).add T4_2.l.r.v).add T5_2.l.r.v) T1_6.r.r T2_8.r.r T3_10.r.l T4_2.l.r T5_2.l.r suffix1518 = some suffix1519 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.r.v).add T3_10.r.l.v).add T4_2.l.r.v).add T5_2.l.r.v) T1_6.r.r T2_8.r.r T3_10.r.l T4_2.l.r T5_2.l.r ([4239375854481708618] ++ tail) = some tail from by
      intro tail
      rfl) suffix1519
  | decide +kernel

theorem ok_root_10_2_2_b28_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.r.v).add T3_10.r.r.v).add T4_2.l.l.v).add T5_2.l.l.v) T1_6.r.r T2_8.r.r T3_10.r.r T4_2.l.l T5_2.l.l suffix1519 = some suffix1520 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.r.v).add T3_10.r.r.v).add T4_2.l.l.v).add T5_2.l.l.v) T1_6.r.r T2_8.r.r T3_10.r.r T4_2.l.l T5_2.l.l ([4021722029387987242] ++ tail) = some tail from by
      intro tail
      rfl) suffix1520
  | decide +kernel

theorem ok_root_10_2_2_b28_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.r.v).add T3_10.r.r.v).add T4_2.l.l.v).add T5_2.l.r.v) T1_6.r.r T2_8.r.r T3_10.r.r T4_2.l.l T5_2.l.r suffix1520 = some suffix1553 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.r.v).add T3_10.r.r.v).add T4_2.l.l.v).add T5_2.l.r.v) T1_6.r.r T2_8.r.r T3_10.r.r T4_2.l.l T5_2.l.r ([0, 4607286470792395386, 4607962910727432586, 4508110814561253794, 1675, 4400024259566451402, 4607699216672205338, 4120801349401811466, 1675, 4607884587308596194, 21, 4499851213671504778, 4608662277053995658, 4607620893253377142, 4608262200343317402, 4607489360139410598, 4608381050824833890, 4481088718203927218, 4607777935235459570, 4237894510636063210, 4607786637359139050, 4183851271462226650, 4607470286493321866, 3877606686207244866, 1675, 4607690893024599086, 4608318963037940578, 4607611969082522670, 4608459649280015114, 4607383244274072782, 4608068471695404026, 4571161285714181414, 4608121265634470898] ++ tail) = some tail from by
      intro tail
      rfl) suffix1553
  | decide +kernel

theorem ok_root_10_2_2_b28_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.r.v).add T3_10.r.r.v).add T4_2.l.r.v).add T5_2.l.l.v) T1_6.r.r T2_8.r.r T3_10.r.r T4_2.l.r T5_2.l.l suffix1553 = some suffix1554 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.r.v).add T3_10.r.r.v).add T4_2.l.r.v).add T5_2.l.l.v) T1_6.r.r T2_8.r.r T3_10.r.r T4_2.l.r T5_2.l.l ([3360141859094534330] ++ tail) = some tail from by
      intro tail
      rfl) suffix1554
  | decide +kernel

theorem ok_root_10_2_2_b28_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.r.v).add T3_10.r.r.v).add T4_2.l.r.v).add T5_2.l.r.v) T1_6.r.r T2_8.r.r T3_10.r.r T4_2.l.r T5_2.l.r suffix1554 = some suffix1587 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.r.v).add T3_10.r.r.v).add T4_2.l.r.v).add T5_2.l.r.v) T1_6.r.r T2_8.r.r T3_10.r.r T4_2.l.r T5_2.l.r ([0, 3904901474882164698, 1675, 2685235431993251170, 1679, 1675, 1675, 1679, 1675, 3734736351300426258, 1679, 5, 1679, 3680328508510313234, 1675, 1679, 1679, 3796542083062536330, 1683, 2522973444476663394, 1683, 1683, 1675, 1683, 1683, 3788484714730363578, 1683, 2829838248128289042, 1683, 3724933384791661562, 1683, 1683, 1679] ++ tail) = some tail from by
      intro tail
      rfl) suffix1587
  | decide +kernel

theorem ok_root_10_2_2_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_10.r.v).add T4_2.l.v).add T5_2.l.v) T1_6.r T2_8.r T3_10.r T4_2.l T5_2.l suffix1273 = some suffix1587 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_6.r T2_8.r T3_10.r T4_2.l T5_2.l suffix1274 = some suffix1587
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix1444)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1373)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1307)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1305)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1275)
            · exact ok_root_10_2_2_b28_b0
            · exact ok_root_10_2_2_b28_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1306)
            · exact ok_root_10_2_2_b28_b2
            · exact ok_root_10_2_2_b28_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1341)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1308)
            · exact ok_root_10_2_2_b28_b4
            · exact ok_root_10_2_2_b28_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1342)
            · exact ok_root_10_2_2_b28_b6
            · exact ok_root_10_2_2_b28_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1377)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1375)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1374)
            · exact ok_root_10_2_2_b28_b8
            · exact ok_root_10_2_2_b28_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1376)
            · exact ok_root_10_2_2_b28_b10
            · exact ok_root_10_2_2_b28_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1411)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1378)
            · exact ok_root_10_2_2_b28_b12
            · exact ok_root_10_2_2_b28_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1412)
            · exact ok_root_10_2_2_b28_b14
            · exact ok_root_10_2_2_b28_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1515)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1448)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1446)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1445)
            · exact ok_root_10_2_2_b28_b16
            · exact ok_root_10_2_2_b28_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1447)
            · exact ok_root_10_2_2_b28_b18
            · exact ok_root_10_2_2_b28_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1482)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1449)
            · exact ok_root_10_2_2_b28_b20
            · exact ok_root_10_2_2_b28_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1483)
            · exact ok_root_10_2_2_b28_b22
            · exact ok_root_10_2_2_b28_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1519)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1517)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1516)
            · exact ok_root_10_2_2_b28_b24
            · exact ok_root_10_2_2_b28_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1518)
            · exact ok_root_10_2_2_b28_b26
            · exact ok_root_10_2_2_b28_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1553)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1520)
            · exact ok_root_10_2_2_b28_b28
            · exact ok_root_10_2_2_b28_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1554)
            · exact ok_root_10_2_2_b28_b30
            · exact ok_root_10_2_2_b28_b31

theorem ok_root_10_2_2_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_10.r.v).add T4_2.l.v).add T5_2.r.v) T1_6.r T2_8.r T3_10.r T4_2.l T5_2.r suffix1587 = some suffix1814 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_10.r.v).add T4_2.l.v).add T5_2.r.v) T1_6.r T2_8.r T3_10.r T4_2.l T5_2.r ([0, 4608406805387485862, 4194744237626785798, 0, 21, 1, 21, 1, 21, 4609074990025925246, 21, 21, 4608855284941914878, 1, 4607865501876970494, 21, 4518004393042010118, 1, 4607610603948303482, 21, 4607645574457495574, 1, 21, 21, 4608722807262880566, 21, 21, 21, 1675, 4420555719551865446, 4609250271844778350, 0, 1, 3546832717992148998, 1, 3073136661164367878, 3726808937977610246, 1, 1, 1675, 3353976827855499270, 2173683381499043846, 4609251057729856834, 4610121777070117326, 0, 21, 21, 4609409489376724570, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 1675, 21, 21, 21, 21, 4609541292774967698, 21, 4610199905169466490, 0, 4610600931474112750, 1, 4610565995631608110, 4143298468656549982, 2580049898839826438, 4610856309075408362, 3436243811726025438, 4610874132527171266, 4242386919421723930, 3084963332379419582, 4610226543839281614, 3746242830430708358, 2868094827535335430, 1, 1675, 3719282804932063918, 1675, 2499493702522835054, 4610583170911471266, 21, 3476775624542176046, 3075954548777796470, 1675, 4179116158725195218, 1679, 2823753158279881754, 4269240928908984358, 4608032185878930482, 4437603168488071318, 0, 4607601331533390978, 21, 4607653688162455670, 3870606392779280750, 4607293687119758602, 4608326046708093886, 4598180562081222886, 3960423298532880710, 21, 21, 4608423328051938278, 3934087795394565078, 4607926936317404978, 21, 1675, 4023983865855300614, 13, 4481376487327748470, 13, 4463072666905920954, 13, 4237892282712789646, 13, 13, 13, 4608207265691690122, 13, 4607715490967218098, 13, 4607741304442549554, 13, 4230815197531599878, 0, 3199175315866755078, 1, 1, 3072775626608054278, 2929855765998669830, 1974856392266313734, 3843594012660170758, 3236645580116840902, 2371779570126561286, 1, 1675, 3155519214013936062, 2047415028464775174, 2120382059757785094, 3099954965862625486, 13, 9, 2955474911725334742, 2794641906334511398, 1821601685860364374, 3609239285480362398, 13, 2254615044487704646, 13, 1675, 2921112131098588030, 1849132911559086134, 2012119480611287398, 3466100462685778382, 4608995039469217466, 4484028328211366902, 0, 21, 21, 4609039182438893282, 21, 21, 21, 1675, 4222564461102196322, 21, 21, 21, 21, 21, 4609303472055765530, 21, 21, 21, 4608862771170527106, 13, 4608304897180608914, 21, 4608528742638667850, 13, 21, 4609364448281111002, 21, 21, 21, 4609118363445037738, 13, 3853374845033973482, 0, 4600884423404241598, 3453135020874384410, 2832021333253406726, 2643186377871602134, 1675, 3399083028967961682, 1675, 2382100744568648142, 4610349533557589858, 3773202854964553298, 3503796445269885878, 2985750219874419762, 1675, 3764248431831983842, 1679, 2760702239678710946, 4042517234887136694, 13, 2642570652345295326, 2498710549990216590, 1675, 3137601571881334162, 1683, 2264593737952031654, 4448017121722198074, 13, 3201544770641773922, 2796185619303884154, 1683, 3444141014920193954, 1679, 2589134385377568210, 3093071350847055218] ++ tail) = some tail from by
      intro tail
      rfl) suffix1814
  | decide +kernel


end MUB6Joint.Seed0Native.Slab06_08
