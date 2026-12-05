import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell00_04
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay00_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_0.v).add T2_4.v).add v.v) T1_0 T2_4 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix19 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([1498001818675798014, 1867613252817797118, 0, 0, 0, 1334486055781567654, 1651109765159328814, 2201119527972903666, 0, 0, 888990332121279710, 773093010748661078, 1489625957282094082, 585439418270096566, 315248236129970898, 2345161552256378882, 1124386985741208702, 1993326627158699462, 1561236149779860854] ++ tail) = some tail from by
      intro tail
      rfl) suffix19
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix19 = some suffix112 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([1561227353409933006, 2308851280033385750, 0, 854250920326074366, 385639498485575678, 1966129107450653918, 854162882522386430, 2416489070321757034, 0, 1317945751519743998, 1141690142110830590, 2443079659301498198, 1849334979764248574, 1560762045753516030, 2262769669918719998, 2695465956597115966, 3136405303656828198, 0, 0, 6739528238665478, 217329476440944134, 7134644446703406, 0, 2596395561114905106, 13, 3280678821424957402, 0, 0, 1086270839304646654, 1432809596546772990, 936754519276952918, 0, 1141356114199326718, 1560103098952425470, 1433316575100731390, 2477276099454840830, 1621302260420267182, 0, 2749025367001377830, 3054447706621095718, 2847567997305646058, 3278625010787217318, 13, 3464833824451398314, 3424424573409433850, 3653549602230147722, 2722505146807626322, 2911075788782742782, 2776258071501449586, 3063551663469464790, 13, 13, 3316707618460649442, 3473902596659276114, 0, 3197561363772354230, 4075981969227693238, 3189476753942843390, 3359699029635534846, 3527813850473474914, 3761477663587351370, 4147819798320070102, 0, 3107489178413108430, 3590705915993749626, 3932148256581581402, 2874862274628904970, 3350682545484209254, 3460594108252329722, 3689653166408915130, 3995286612756420578, 0, 3170539869506735374, 4102959586946243378, 17, 17, 0, 0, 3206568864958740210, 17, 2342355587513224278, 2479253245802749166, 0, 0, 1652817521760034094, 1905018722281819718, 0, 2271084908340636586, 2416255120772361138, 2408250336818707806, 0, 27019141988257606, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix112
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix112 = some suffix141 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([0, 13, 0, 13, 13, 13, 0, 3046544417166854490, 13, 3379617275940161274, 0, 3361338994153474514, 3307577273794447650, 3617833066789923322, 3662737121995724794, 4184068361232365906, 13, 3573184098668070890, 0, 0, 0, 4346066006988953018, 3778525673567614986, 0, 0, 0, 0, 0, 1931276016528722834] ++ tail) = some tail from by
      intro tail
      rfl) suffix141
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix141 = some suffix188 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([494643900931714390, 7732391774181506, 1327321647572121834, 2389836907802794170, 3002080166377748690, 1903703235037661650, 1142050116086003406, 0, 0, 2543286840206792474, 1364526357081102090, 701934709445227778, 0, 747365313564892182, 0, 8643278823799626, 1535670302748785950, 0, 881944670667922630, 1499106073514069214, 1769515054101564806, 1697536229764332822, 1125816348320570822, 2102525722000075958, 1841325739873406166, 819316993709039246, 0, 206457503481404622, 1318494767804349442, 1445387762196680286, 378297975425482206, 8519666053381174, 1508094552063347966, 999275755473988894, 8080870329383958, 8809807162810118, 8185977066683590, 0, 0, 2255313858495917078, 1607244111980658238, 0, 2111225058866801734, 1895122645765434494, 1134480500550917806, 333077261751205774, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix188
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix188 = some suffix352 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([0, 0, 989345905608866526, 835919116516550890, 7468552553617466, 0, 0, 9, 2199586213691623298, 1659127956430566882, 367518564811961786, 638130906766242798, 2074788017054151582, 3038602419442283786, 0, 2154084093610276354, 0, 1685859858650674346, 683140661477634246, 2408454207976764038, 3300272116615566722, 2624953650475807994, 2786384652040876806, 1125484035246649606, 1336340077613150294, 0, 0, 161422426482145106, 7896033740297746, 8780191132250618, 0, 1642877085791140586, 2155948794073434898, 989696809905069438, 0, 764459655164664650, 7947294342699770, 1615384898014432002, 1183100906698181346, 971981479212530298, 8387133009877394, 0, 13, 2084159480813530182, 13, 13, 13, 251352761998229110, 13, 801038206332419894, 287838955145469830, 1904059475747794334, 1697025834342772182, 1443913860556135194, 1016221429763922634, 13, 2110543362546911978, 0, 1895096257520004150, 13, 13, 8554515157860022, 1426959390357392894, 1080322956664090142, 457950998140959322, 1885486526631684786, 1579364897474177642, 1543274527880386362, 611337268912567706, 1803339815064446486, 1831434535312459978, 21, 7645370087062106, 7452200140962074, 0, 7887201362263494, 7768677796887758, 494784961685413886, 71552304573521918, 6985732132092538, 844864741061688614, 187523913612221750, 7760018983410950, 6880419315809042, 0, 21, 8317613137714862, 21, 7021148608346538, 21, 7424450357836794, 7389790147615410, 21, 6933410789857866, 21, 7091595400050362, 682480068760320618, 7230971581249826, 0, 863666390759905802, 1363209708012337162, 7522174058359242, 7275652167505930, 0, 13, 1975523333951712342, 0, 13, 0, 13, 13, 13, 0, 2255349043194547478, 13, 13, 13, 2001916198335350762, 0, 1669969051875258038, 1390930592940117790, 13, 1840239423840381974, 13, 80445437977698302, 1237834593704095742, 7090026630331934, 0, 1044364527890263950, 567202895555670014, 2111321815881141750, 1931336160502541894, 1525154575826086934, 1097488533287701518, 13, 2281776905602550682, 8238701560921798, 21, 936216753043312638, 549021749164462078, 7169818725268606, 7196658134989634, 1290738696801119558, 701013436438326678, 0, 1983818050770569914, 0, 2019495004911683786, 1632317378680371242, 13, 347882051283712194, 5938749711906810, 1352461046613424442, 1914962356339695050, 0, 1858667239199623802, 2110587343582275906, 7929874156014638, 1534293717255375926, 547741516604479970, 7442044116011218, 1884985150314654314, 9, 7696813237135986] ++ tail) = some tail from by
      intro tail
      rfl) suffix352
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix352 = some suffix376 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([2338728375500601626, 9, 1087946659530118358, 2383764474853366058, 0, 9, 0, 1389837032192045062, 2308642402379165702, 5, 3361464143549821994, 0, 2378749975983584426, 0, 1758753944160022534, 2236663784543653894, 2936950047762838422, 2074815784034078726, 296197131385925638, 0, 1056108642491716450, 0, 0, 1141972112548775126] ++ tail) = some tail from by
      intro tail
      rfl) suffix376
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix376 = some suffix381 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([2767209686682185734, 3314656285978260062, 2990396983815247658, 2846281384210790202, 2756209571582351426] ++ tail) = some tail from by
      intro tail
      rfl) suffix381
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix381 = some suffix392 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([2882310825130972634, 2774224502399186914, 0, 2702166496396683378, 0, 0, 3206569996984670594, 3463274497726933442, 0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix392
  | decide +kernel

noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_0.v).add T2_4.v).add T3_8.v).add v.v) T1_0 T2_4 T3_8 v L5

theorem ok_root_8_0 : run_root_8 T4_0 suffix392 = some suffix392 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix392
  | decide +kernel

theorem ok_root_8_1 : run_root_8 T4_1 suffix392 = some suffix392 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix392
  | decide +kernel

theorem ok_root_8_2 : run_root_8 T4_2 suffix392 = some suffix400 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_2 ([0, 17, 17, 17, 17, 0, 0, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix400
  | decide +kernel

noncomputable def run_root_8_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_4.v).add T3_8.v).add T4_3.v).add v.v) T1_0 T2_4 T3_8 T4_3 v

theorem ok_root_8_3_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_8.l.v).add T4_3.l.v).add T5_0.l.v) T1_0.l T2_4.l T3_8.l T4_3.l T5_0.l suffix401 = some suffix402 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_8.l.v).add T4_3.l.v).add T5_0.l.v) T1_0.l T2_4.l T3_8.l T4_3.l T5_0.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix402
  | decide +kernel

theorem ok_root_8_3_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_8.l.v).add T4_3.l.v).add T5_0.r.v) T1_0.l T2_4.l T3_8.l T4_3.l T5_0.r suffix402 = some suffix403 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_8.l.v).add T4_3.l.v).add T5_0.r.v) T1_0.l T2_4.l T3_8.l T4_3.l T5_0.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix403
  | decide +kernel

theorem ok_root_8_3_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_8.l.v).add T4_3.r.v).add T5_0.l.v) T1_0.l T2_4.l T3_8.l T4_3.r T5_0.l suffix403 = some suffix403 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_8.l.v).add T4_3.r.v).add T5_0.l.v) T1_0.l T2_4.l T3_8.l T4_3.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix403
  | decide +kernel

theorem ok_root_8_3_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_8.l.v).add T4_3.r.v).add T5_0.r.v) T1_0.l T2_4.l T3_8.l T4_3.r T5_0.r suffix403 = some suffix404 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_8.l.v).add T4_3.r.v).add T5_0.r.v) T1_0.l T2_4.l T3_8.l T4_3.r T5_0.r ([3386714515048802538] ++ tail) = some tail from by
      intro tail
      rfl) suffix404
  | decide +kernel

theorem ok_root_8_3_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_8.r.v).add T4_3.l.v).add T5_0.l.v) T1_0.l T2_4.l T3_8.r T4_3.l T5_0.l suffix404 = some suffix405 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_8.r.v).add T4_3.l.v).add T5_0.l.v) T1_0.l T2_4.l T3_8.r T4_3.l T5_0.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix405
  | decide +kernel

theorem ok_root_8_3_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_8.r.v).add T4_3.l.v).add T5_0.r.v) T1_0.l T2_4.l T3_8.r T4_3.l T5_0.r suffix405 = some suffix406 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_8.r.v).add T4_3.l.v).add T5_0.r.v) T1_0.l T2_4.l T3_8.r T4_3.l T5_0.r ([3098484122194635530] ++ tail) = some tail from by
      intro tail
      rfl) suffix406
  | decide +kernel

theorem ok_root_8_3_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_8.r.v).add T4_3.r.v).add T5_0.l.v) T1_0.l T2_4.l T3_8.r T4_3.r T5_0.l suffix406 = some suffix407 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_8.r.v).add T4_3.r.v).add T5_0.l.v) T1_0.l T2_4.l T3_8.r T4_3.r T5_0.l ([3062455800911219218] ++ tail) = some tail from by
      intro tail
      rfl) suffix407
  | decide +kernel

theorem ok_root_8_3_0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_8.r.v).add T4_3.r.v).add T5_0.r.v) T1_0.l T2_4.l T3_8.r T4_3.r T5_0.r suffix407 = some suffix416 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_8.r.v).add T4_3.r.v).add T5_0.r.v) T1_0.l T2_4.l T3_8.r T4_3.r T5_0.r ([0, 17, 3386714777376606602, 3395722405298309210, 3553348100735059970, 3134513515702405730, 3251606917454547570, 3179549743460116890, 3332671873620805994] ++ tail) = some tail from by
      intro tail
      rfl) suffix416
  | decide +kernel

theorem ok_root_8_3_0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_8.l.v).add T4_3.l.v).add T5_0.l.v) T1_0.l T2_4.r T3_8.l T4_3.l T5_0.l suffix416 = some suffix416 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_8.l.v).add T4_3.l.v).add T5_0.l.v) T1_0.l T2_4.r T3_8.l T4_3.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix416
  | decide +kernel

theorem ok_root_8_3_0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_8.l.v).add T4_3.l.v).add T5_0.r.v) T1_0.l T2_4.r T3_8.l T4_3.l T5_0.r suffix416 = some suffix416 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_8.l.v).add T4_3.l.v).add T5_0.r.v) T1_0.l T2_4.r T3_8.l T4_3.l T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix416
  | decide +kernel

theorem ok_root_8_3_0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_8.l.v).add T4_3.r.v).add T5_0.l.v) T1_0.l T2_4.r T3_8.l T4_3.r T5_0.l suffix416 = some suffix416 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_8.l.v).add T4_3.r.v).add T5_0.l.v) T1_0.l T2_4.r T3_8.l T4_3.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix416
  | decide +kernel

theorem ok_root_8_3_0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_8.l.v).add T4_3.r.v).add T5_0.r.v) T1_0.l T2_4.r T3_8.l T4_3.r T5_0.r suffix416 = some suffix416 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_8.l.v).add T4_3.r.v).add T5_0.r.v) T1_0.l T2_4.r T3_8.l T4_3.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix416
  | decide +kernel

theorem ok_root_8_3_0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_8.r.v).add T4_3.l.v).add T5_0.l.v) T1_0.l T2_4.r T3_8.r T4_3.l T5_0.l suffix416 = some suffix416 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_8.r.v).add T4_3.l.v).add T5_0.l.v) T1_0.l T2_4.r T3_8.r T4_3.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix416
  | decide +kernel

theorem ok_root_8_3_0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_8.r.v).add T4_3.l.v).add T5_0.r.v) T1_0.l T2_4.r T3_8.r T4_3.l T5_0.r suffix416 = some suffix416 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_8.r.v).add T4_3.l.v).add T5_0.r.v) T1_0.l T2_4.r T3_8.r T4_3.l T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix416
  | decide +kernel

theorem ok_root_8_3_0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_8.r.v).add T4_3.r.v).add T5_0.l.v) T1_0.l T2_4.r T3_8.r T4_3.r T5_0.l suffix416 = some suffix416 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_8.r.v).add T4_3.r.v).add T5_0.l.v) T1_0.l T2_4.r T3_8.r T4_3.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix416
  | decide +kernel

theorem ok_root_8_3_0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_8.r.v).add T4_3.r.v).add T5_0.r.v) T1_0.l T2_4.r T3_8.r T4_3.r T5_0.r suffix416 = some suffix416 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_8.r.v).add T4_3.r.v).add T5_0.r.v) T1_0.l T2_4.r T3_8.r T4_3.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix416
  | decide +kernel

theorem ok_root_8_3_0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_8.l.v).add T4_3.l.v).add T5_0.l.v) T1_0.r T2_4.l T3_8.l T4_3.l T5_0.l suffix416 = some suffix423 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_8.l.v).add T4_3.l.v).add T5_0.l.v) T1_0.r T2_4.l T3_8.l T4_3.l T5_0.l ([0, 17, 17, 17, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix423
  | decide +kernel

theorem ok_root_8_3_0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_8.l.v).add T4_3.l.v).add T5_0.r.v) T1_0.r T2_4.l T3_8.l T4_3.l T5_0.r suffix423 = some suffix446 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_8.l.v).add T4_3.l.v).add T5_0.r.v) T1_0.r T2_4.l T3_8.l T4_3.l T5_0.r ([0, 17, 17, 17, 17, 17, 17, 0, 331, 17, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 4454066322382186098] ++ tail) = some tail from by
      intro tail
      rfl) suffix446
  | decide +kernel

theorem ok_root_8_3_0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_8.l.v).add T4_3.r.v).add T5_0.l.v) T1_0.r T2_4.l T3_8.l T4_3.r T5_0.l suffix446 = some suffix450 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_8.l.v).add T4_3.r.v).add T5_0.l.v) T1_0.r T2_4.l T3_8.l T4_3.r T5_0.l ([0, 17, 3733492513680020794, 3581187965281194854] ++ tail) = some tail from by
      intro tail
      rfl) suffix450
  | decide +kernel

theorem ok_root_8_3_0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_8.l.v).add T4_3.r.v).add T5_0.r.v) T1_0.r T2_4.l T3_8.l T4_3.r T5_0.r suffix450 = some suffix463 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_8.l.v).add T4_3.r.v).add T5_0.r.v) T1_0.r T2_4.l T3_8.l T4_3.r T5_0.r ([0, 3643419989910153034, 3949664288534251210, 4021722624365220994, 4580168261843092126, 4607796042392244262, 4500566013237194758, 4291937962372199318, 4607830618043818590, 4337756724602580998, 4221492940682506246, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix463
  | decide +kernel

theorem ok_root_8_3_0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_8.r.v).add T4_3.l.v).add T5_0.l.v) T1_0.r T2_4.l T3_8.r T4_3.l T5_0.l suffix463 = some suffix506 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_8.r.v).add T4_3.l.v).add T5_0.l.v) T1_0.r T2_4.l T3_8.r T4_3.l T5_0.l ([0, 17, 17, 17, 17, 17, 0, 331, 331, 275, 275, 331, 331, 331, 331, 331, 331, 275, 275, 331, 331, 275, 17, 17, 0, 275, 275, 275, 275, 275, 331, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix506
  | decide +kernel

theorem ok_root_8_3_0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_8.r.v).add T4_3.l.v).add T5_0.r.v) T1_0.r T2_4.l T3_8.r T4_3.l T5_0.r suffix506 = some suffix629 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_8.r.v).add T4_3.l.v).add T5_0.r.v) T1_0.r T2_4.l T3_8.r T4_3.l T5_0.r ([0, 17, 17, 17, 17, 17, 17, 3278628326642383714, 17, 17, 17, 0, 331, 331, 331, 331, 331, 275, 275, 17, 331, 331, 331, 331, 331, 331, 275, 275, 331, 331, 331, 275, 275, 0, 331, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 17, 331, 17, 331, 17, 17, 17, 0, 275, 17, 275, 275, 275, 17, 275, 275, 275, 275, 275, 275, 331, 275, 275, 275, 275, 275, 275, 331, 331, 275, 275, 275, 17, 275, 275, 0, 17, 17, 275, 3589376465399012266, 17, 17, 275, 3224848838397271158, 17, 17, 275, 17, 331, 3225542802548988794, 275, 3463908239068896050, 2838022797895146726, 2892448125526481958, 275, 2991285587937336374, 331, 17, 275, 17, 17, 17, 275, 3490815693715151626, 17, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix629
  | decide +kernel

theorem ok_root_8_3_0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_8.r.v).add T4_3.r.v).add T5_0.l.v) T1_0.r T2_4.l T3_8.r T4_3.r T5_0.l suffix629 = some suffix673 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_8.r.v).add T4_3.r.v).add T5_0.l.v) T1_0.r T2_4.l T3_8.r T4_3.r T5_0.l ([0, 3197564175948106018, 3296705291934902242, 2963377158583601770, 2918570049153812874, 17, 2792812152202827890, 3179550085972285498, 3027192726613710482, 2432559521079249418, 0, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 2370027863780780298, 2549793840213936386, 17, 17, 3413737309956122170] ++ tail) = some tail from by
      intro tail
      rfl) suffix673
  | decide +kernel

theorem ok_root_8_3_0_b23_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_0.r.l T2_4.l.l T3_8.r.l T4_3.r.l T5_0.r.l suffix674 = some suffix675 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_0.r.l T2_4.l.l T3_8.r.l T4_3.r.l T5_0.r.l ([3359693419552246010] ++ tail) = some tail from by
      intro tail
      rfl) suffix675
  | decide +kernel

theorem ok_root_8_3_0_b23_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_0.r.l T2_4.l.l T3_8.r.l T4_3.r.l T5_0.r.r suffix675 = some suffix676 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_0.r.l T2_4.l.l T3_8.r.l T4_3.r.l T5_0.r.r ([3589376606073407706] ++ tail) = some tail from by
      intro tail
      rfl) suffix676
  | decide +kernel

theorem ok_root_8_3_0_b23_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_0.r.l T2_4.l.l T3_8.r.l T4_3.r.r T5_0.r.l suffix676 = some suffix677 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_0.r.l T2_4.l.l T3_8.r.l T4_3.r.r T5_0.r.l ([3544341312946399042] ++ tail) = some tail from by
      intro tail
      rfl) suffix677
  | decide +kernel

theorem ok_root_8_3_0_b23_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_0.r.l T2_4.l.l T3_8.r.l T4_3.r.r T5_0.r.r suffix677 = some suffix678 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_0.r.l T2_4.l.l T3_8.r.l T4_3.r.r T5_0.r.r ([3904628734214489698] ++ tail) = some tail from by
      intro tail
      rfl) suffix678
  | decide +kernel

theorem ok_root_8_3_0_b23_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_0.r.l T2_4.l.l T3_8.r.r T4_3.r.l T5_0.r.l suffix678 = some suffix679 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_0.r.l T2_4.l.l T3_8.r.r T4_3.r.l T5_0.r.l ([3116499228711144034] ++ tail) = some tail from by
      intro tail
      rfl) suffix679
  | decide +kernel

theorem ok_root_8_3_0_b23_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_0.r.l T2_4.l.l T3_8.r.r T4_3.r.l T5_0.r.r suffix679 = some suffix680 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_0.r.l T2_4.l.l T3_8.r.r T4_3.r.l T5_0.r.r ([3314657269355088498] ++ tail) = some tail from by
      intro tail
      rfl) suffix680
  | decide +kernel

theorem ok_root_8_3_0_b23_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_0.r.l T2_4.l.l T3_8.r.r T4_3.r.r T5_0.r.l suffix680 = some suffix681 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_0.r.l T2_4.l.l T3_8.r.r T4_3.r.r T5_0.r.l ([3170542758630984018] ++ tail) = some tail from by
      intro tail
      rfl) suffix681
  | decide +kernel

theorem ok_root_8_3_0_b23_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_0.r.l T2_4.l.l T3_8.r.r T4_3.r.r T5_0.r.r suffix681 = some suffix714 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_0.r.l T2_4.l.l T3_8.r.r T4_3.r.r T5_0.r.r ([0, 3350686417999857954, 3481290575650998538, 3431751348413065266, 719, 3179549735238797858, 3296643111179299354, 3215578686549756274, 3350686418092009794, 17, 3589376846591469658, 3571362748143028090, 3697463306150061890, 3323664751708932458, 3422743763432614242, 3368700867965200554, 3481290644261587082, 275, 719, 719, 719, 275, 719, 275, 719, 275, 3769520737297680306, 3715477953323394722, 3931650400932791866, 275, 3517319312741558554, 275, 3607391408091727882] ++ tail) = some tail from by
      intro tail
      rfl) suffix714
  | decide +kernel

theorem ok_root_8_3_0_b23_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_0.r.l T2_4.l.r T3_8.r.l T4_3.r.l T5_0.r.l suffix714 = some suffix715 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_0.r.l T2_4.l.r T3_8.r.l T4_3.r.l T5_0.r.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix715
  | decide +kernel

theorem ok_root_8_3_0_b23_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_0.r.l T2_4.l.r T3_8.r.l T4_3.r.l T5_0.r.r suffix715 = some suffix716 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_0.r.l T2_4.l.r T3_8.r.l T4_3.r.l T5_0.r.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix716
  | decide +kernel

theorem ok_root_8_3_0_b23_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_0.r.l T2_4.l.r T3_8.r.l T4_3.r.r T5_0.r.l suffix716 = some suffix716 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_0.r.l T2_4.l.r T3_8.r.l T4_3.r.r T5_0.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix716
  | decide +kernel

theorem ok_root_8_3_0_b23_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_0.r.l T2_4.l.r T3_8.r.l T4_3.r.r T5_0.r.r suffix716 = some suffix717 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_0.r.l T2_4.l.r T3_8.r.l T4_3.r.r T5_0.r.r ([4030729339516732658] ++ tail) = some tail from by
      intro tail
      rfl) suffix717
  | decide +kernel

theorem ok_root_8_3_0_b23_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_0.r.l T2_4.l.r T3_8.r.r T4_3.r.l T5_0.r.l suffix717 = some suffix718 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_0.r.l T2_4.l.r T3_8.r.r T4_3.r.l T5_0.r.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix718
  | decide +kernel

theorem ok_root_8_3_0_b23_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_0.r.l T2_4.l.r T3_8.r.r T4_3.r.l T5_0.r.r suffix718 = some suffix719 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_0.r.l T2_4.l.r T3_8.r.r T4_3.r.l T5_0.r.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix719
  | decide +kernel

theorem ok_root_8_3_0_b23_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_0.r.l T2_4.l.r T3_8.r.r T4_3.r.r T5_0.r.l suffix719 = some suffix720 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_0.r.l T2_4.l.r T3_8.r.r T4_3.r.r T5_0.r.l ([3440758350334289842] ++ tail) = some tail from by
      intro tail
      rfl) suffix720
  | decide +kernel

theorem ok_root_8_3_0_b23_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_0.r.l T2_4.l.r T3_8.r.r T4_3.r.r T5_0.r.r suffix720 = some suffix721 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_0.r.l T2_4.l.r T3_8.r.r T4_3.r.r T5_0.r.r ([3634412817053697906] ++ tail) = some tail from by
      intro tail
      rfl) suffix721
  | decide +kernel

theorem ok_root_8_3_0_b23_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_0.r.r T2_4.l.l T3_8.r.l T4_3.r.l T5_0.r.l suffix721 = some suffix754 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_0.r.r T2_4.l.l T3_8.r.l T4_3.r.l T5_0.r.l ([0, 275, 17, 275, 3904629094505522594, 275, 275, 275, 275, 17, 17, 17, 17, 275, 275, 275, 275, 275, 331, 275, 275, 275, 275, 275, 275, 331, 331, 275, 4607374714790293782, 275, 275, 275, 275] ++ tail) = some tail from by
      intro tail
      rfl) suffix754
  | decide +kernel

theorem ok_root_8_3_0_b23_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_0.r.r T2_4.l.l T3_8.r.l T4_3.r.l T5_0.r.r suffix754 = some suffix787 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_0.r.r T2_4.l.l T3_8.r.l T4_3.r.l T5_0.r.r ([0, 4030729288135911122, 4427045489205266010, 4255909350782199010, 4607338938902553626, 275, 3985693043415947450, 275, 719, 17, 17, 17, 4607409247601189726, 17, 17, 275, 4336973728317941186, 331, 4608067847285343166, 4607787384450048358, 4608415215248408926, 275, 4607399859845682914, 275, 703, 331, 4608015259546616550, 4607840049624121614, 4608296674092376334, 275, 4607514286113211714, 275, 4607786913080501054] ++ tail) = some tail from by
      intro tail
      rfl) suffix787
  | decide +kernel

theorem ok_root_8_3_0_b23_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_0.r.r T2_4.l.l T3_8.r.l T4_3.r.r T5_0.r.l suffix787 = some suffix818 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_0.r.r T2_4.l.l T3_8.r.l T4_3.r.r T5_0.r.l ([0, 3760637626155300010, 4147823688616637318, 3662006871695905678, 4544140772915515478, 275, 275, 275, 275, 17, 4382010526200226414, 4607331347713306630, 275, 275, 275, 275, 275, 4319584507192635398, 3415042850562142814, 3860951479674204182, 275, 275, 275, 275, 4418321054942834694, 4391729586278723590, 4023001575713222662, 275, 275, 275, 275] ++ tail) = some tail from by
      intro tail
      rfl) suffix818
  | decide +kernel

theorem ok_root_8_3_0_b23_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_0.r.r T2_4.l.l T3_8.r.l T4_3.r.r T5_0.r.r suffix818 = some suffix851 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_0.r.r T2_4.l.l T3_8.r.l T4_3.r.r T5_0.r.r ([0, 719, 719, 719, 719, 275, 719, 719, 719, 4607330674522431918, 4607734599695884686, 4562707991256813574, 4536072717915217926, 275, 4607207306501817222, 4553147209120424398, 719, 719, 719, 719, 719, 275, 719, 275, 719, 4383126200704348166, 4383516906001989638, 4023308761110384646, 4032614426852909062, 275, 4608129883034730774, 275, 719] ++ tail) = some tail from by
      intro tail
      rfl) suffix851
  | decide +kernel

theorem ok_root_8_3_0_b23_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_0.r.r T2_4.l.l T3_8.r.r T4_3.r.l T5_0.r.l suffix851 = some suffix884 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_0.r.r T2_4.l.l T3_8.r.r T4_3.r.l T5_0.r.l ([0, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275] ++ tail) = some tail from by
      intro tail
      rfl) suffix884
  | decide +kernel

theorem ok_root_8_3_0_b23_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_0.r.r T2_4.l.l T3_8.r.r T4_3.r.l T5_0.r.r suffix884 = some suffix917 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_0.r.r T2_4.l.l T3_8.r.r T4_3.r.l T5_0.r.r ([0, 275, 3625405339438422682, 275, 275, 275, 275, 275, 275, 275, 17, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275] ++ tail) = some tail from by
      intro tail
      rfl) suffix917
  | decide +kernel

theorem ok_root_8_3_0_b23_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_0.r.r T2_4.l.l T3_8.r.r T4_3.r.r T5_0.r.l suffix917 = some suffix950 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_0.r.r T2_4.l.l T3_8.r.r T4_3.r.r T5_0.r.l ([0, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275] ++ tail) = some tail from by
      intro tail
      rfl) suffix950
  | decide +kernel

theorem ok_root_8_3_0_b23_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_0.r.r T2_4.l.l T3_8.r.r T4_3.r.r T5_0.r.r suffix950 = some suffix983 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_0.r.r T2_4.l.l T3_8.r.r T4_3.r.r T5_0.r.r ([0, 275, 275, 275, 719, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275] ++ tail) = some tail from by
      intro tail
      rfl) suffix983
  | decide +kernel

theorem ok_root_8_3_0_b23_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_0.r.r T2_4.l.r T3_8.r.l T4_3.r.l T5_0.r.l suffix983 = some suffix984 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_0.r.r T2_4.l.r T3_8.r.l T4_3.r.l T5_0.r.l ([3958671676591826186] ++ tail) = some tail from by
      intro tail
      rfl) suffix984
  | decide +kernel

theorem ok_root_8_3_0_b23_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_0.r.r T2_4.l.r T3_8.r.l T4_3.r.l T5_0.r.r suffix984 = some suffix985 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_0.r.r T2_4.l.r T3_8.r.l T4_3.r.l T5_0.r.r ([4454066915012297770] ++ tail) = some tail from by
      intro tail
      rfl) suffix985
  | decide +kernel

theorem ok_root_8_3_0_b23_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_0.r.r T2_4.l.r T3_8.r.l T4_3.r.r T5_0.r.l suffix985 = some suffix986 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_0.r.r T2_4.l.r T3_8.r.l T4_3.r.r T5_0.r.l ([4418039142981865774] ++ tail) = some tail from by
      intro tail
      rfl) suffix986
  | decide +kernel

theorem ok_root_8_3_0_b23_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_0.r.r T2_4.l.r T3_8.r.l T4_3.r.r T5_0.r.r suffix986 = some suffix987 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_0.r.r T2_4.l.r T3_8.r.l T4_3.r.r T5_0.r.r ([4607725769184821334] ++ tail) = some tail from by
      intro tail
      rfl) suffix987
  | decide +kernel

theorem ok_root_8_3_0_b23_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_0.r.r T2_4.l.r T3_8.r.r T4_3.r.l T5_0.r.l suffix987 = some suffix988 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_0.r.r T2_4.l.r T3_8.r.r T4_3.r.l T5_0.r.l ([3508312010206922698] ++ tail) = some tail from by
      intro tail
      rfl) suffix988
  | decide +kernel

theorem ok_root_8_3_0_b23_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_0.r.r T2_4.l.r T3_8.r.r T4_3.r.l T5_0.r.r suffix988 = some suffix989 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_0.r.r T2_4.l.r T3_8.r.r T4_3.r.l T5_0.r.r ([3841577863762790330] ++ tail) = some tail from by
      intro tail
      rfl) suffix989
  | decide +kernel

theorem ok_root_8_3_0_b23_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_0.r.r T2_4.l.r T3_8.r.r T4_3.r.r T5_0.r.l suffix989 = some suffix990 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_0.r.r T2_4.l.r T3_8.r.r T4_3.r.r T5_0.r.l ([3688456372647142810] ++ tail) = some tail from by
      intro tail
      rfl) suffix990
  | decide +kernel

theorem ok_root_8_3_0_b23_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_0.r.r T2_4.l.r T3_8.r.r T4_3.r.r T5_0.r.r suffix990 = some suffix991 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_0.r.r T2_4.l.r T3_8.r.r T4_3.r.r T5_0.r.r ([4174844433371546770] ++ tail) = some tail from by
      intro tail
      rfl) suffix991
  | decide +kernel

theorem ok_root_8_3_0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_8.r.v).add T4_3.r.v).add T5_0.r.v) T1_0.r T2_4.l T3_8.r T4_3.r T5_0.r suffix673 = some suffix991 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_4.l T3_8.r T4_3.r T5_0.r suffix674 = some suffix991
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix721)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix714)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix678)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix676)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix675)
            · exact ok_root_8_3_0_b23_b0
            · exact ok_root_8_3_0_b23_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix677)
            · exact ok_root_8_3_0_b23_b2
            · exact ok_root_8_3_0_b23_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix680)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix679)
            · exact ok_root_8_3_0_b23_b4
            · exact ok_root_8_3_0_b23_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix681)
            · exact ok_root_8_3_0_b23_b6
            · exact ok_root_8_3_0_b23_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix717)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix716)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix715)
            · exact ok_root_8_3_0_b23_b8
            · exact ok_root_8_3_0_b23_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix716)
            · exact ok_root_8_3_0_b23_b10
            · exact ok_root_8_3_0_b23_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix719)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix718)
            · exact ok_root_8_3_0_b23_b12
            · exact ok_root_8_3_0_b23_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix720)
            · exact ok_root_8_3_0_b23_b14
            · exact ok_root_8_3_0_b23_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix983)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix851)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix787)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix754)
            · exact ok_root_8_3_0_b23_b16
            · exact ok_root_8_3_0_b23_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix818)
            · exact ok_root_8_3_0_b23_b18
            · exact ok_root_8_3_0_b23_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix917)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix884)
            · exact ok_root_8_3_0_b23_b20
            · exact ok_root_8_3_0_b23_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix950)
            · exact ok_root_8_3_0_b23_b22
            · exact ok_root_8_3_0_b23_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix987)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix985)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix984)
            · exact ok_root_8_3_0_b23_b24
            · exact ok_root_8_3_0_b23_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix986)
            · exact ok_root_8_3_0_b23_b26
            · exact ok_root_8_3_0_b23_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix989)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix988)
            · exact ok_root_8_3_0_b23_b28
            · exact ok_root_8_3_0_b23_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix990)
            · exact ok_root_8_3_0_b23_b30
            · exact ok_root_8_3_0_b23_b31

theorem ok_root_8_3_0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_8.l.v).add T4_3.l.v).add T5_0.l.v) T1_0.r T2_4.r T3_8.l T4_3.l T5_0.l suffix991 = some suffix991 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_8.l.v).add T4_3.l.v).add T5_0.l.v) T1_0.r T2_4.r T3_8.l T4_3.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix991
  | decide +kernel

theorem ok_root_8_3_0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_8.l.v).add T4_3.l.v).add T5_0.r.v) T1_0.r T2_4.r T3_8.l T4_3.l T5_0.r suffix991 = some suffix991 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_8.l.v).add T4_3.l.v).add T5_0.r.v) T1_0.r T2_4.r T3_8.l T4_3.l T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix991
  | decide +kernel

theorem ok_root_8_3_0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_8.l.v).add T4_3.r.v).add T5_0.l.v) T1_0.r T2_4.r T3_8.l T4_3.r T5_0.l suffix991 = some suffix991 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_8.l.v).add T4_3.r.v).add T5_0.l.v) T1_0.r T2_4.r T3_8.l T4_3.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix991
  | decide +kernel

theorem ok_root_8_3_0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_8.l.v).add T4_3.r.v).add T5_0.r.v) T1_0.r T2_4.r T3_8.l T4_3.r T5_0.r suffix991 = some suffix991 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_8.l.v).add T4_3.r.v).add T5_0.r.v) T1_0.r T2_4.r T3_8.l T4_3.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix991
  | decide +kernel

theorem ok_root_8_3_0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_8.r.v).add T4_3.l.v).add T5_0.l.v) T1_0.r T2_4.r T3_8.r T4_3.l T5_0.l suffix991 = some suffix992 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_8.r.v).add T4_3.l.v).add T5_0.l.v) T1_0.r T2_4.r T3_8.r T4_3.l T5_0.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix992
  | decide +kernel

theorem ok_root_8_3_0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_8.r.v).add T4_3.l.v).add T5_0.r.v) T1_0.r T2_4.r T3_8.r T4_3.l T5_0.r suffix992 = some suffix993 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_8.r.v).add T4_3.l.v).add T5_0.r.v) T1_0.r T2_4.r T3_8.r T4_3.l T5_0.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix993
  | decide +kernel

theorem ok_root_8_3_0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_8.r.v).add T4_3.r.v).add T5_0.l.v) T1_0.r T2_4.r T3_8.r T4_3.r T5_0.l suffix993 = some suffix994 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_8.r.v).add T4_3.r.v).add T5_0.l.v) T1_0.r T2_4.r T3_8.r T4_3.r T5_0.l ([3278628300488656242] ++ tail) = some tail from by
      intro tail
      rfl) suffix994
  | decide +kernel

theorem ok_root_8_3_0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_8.r.v).add T4_3.r.v).add T5_0.r.v) T1_0.r T2_4.r T3_8.r T4_3.r T5_0.r suffix994 = some suffix995 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_8.r.v).add T4_3.r.v).add T5_0.r.v) T1_0.r T2_4.r T3_8.r T4_3.r T5_0.r ([3571361946074957114] ++ tail) = some tail from by
      intro tail
      rfl) suffix995
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay00_04
