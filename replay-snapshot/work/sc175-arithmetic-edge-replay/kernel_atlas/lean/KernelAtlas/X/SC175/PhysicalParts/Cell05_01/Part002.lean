import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell05_01.Part001

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay05_01
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_2_9_7 : run_root_2_9 T5_7 suffix1536 = some suffix1536 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_9 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1536
  | decide +kernel

theorem ok_root_2_9_8 : run_root_2_9 T5_8 suffix1536 = some suffix1537 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_9 T5_8 ([3627344242388426758] ++ tail) = some tail from by
      intro tail
      rfl) suffix1537
  | decide +kernel

theorem ok_root_2_9_9 : run_root_2_9 T5_9 suffix1537 = some suffix1538 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_9 T5_9 ([4607558369675223366] ++ tail) = some tail from by
      intro tail
      rfl) suffix1538
  | decide +kernel

theorem ok_root_2_9_10 : run_root_2_9 T5_10 suffix1538 = some suffix1539 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_9 T5_10 ([4084770109919504426] ++ tail) = some tail from by
      intro tail
      rfl) suffix1539
  | decide +kernel

theorem ok_root_2_9_11 : run_root_2_9 T5_11 suffix1539 = some suffix1604 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_9 T5_11 ([0, 3761284151346998114, 2946726535786831270, 3985690660535831686, 3598715473400725414, 2792818130787076530, 3170540523586104122, 3433326220339653146, 0, 2857929795358714170, 3136651594877651818, 2911937806884186042, 3653985009928178122, 3325424547613100738, 13, 13, 13, 3316777987447466282, 3299036268881741938, 3281109830502270898, 3896436120121895738, 0, 3572726702466535038, 4238305071304748270, 4067071528784617334, 3805547340066049918, 13, 3851932286725720706, 3689890661087210322, 4355301903809121958, 3860974671646809166, 3582332035938535858, 4067911554993622126, 4175193104668043186, 0, 9, 3671458501271005514, 3535832603818837618, 3191117002905732522, 3555169700762003426, 4013982709308966250, 9, 3510705450907788682, 3951899885353476422, 3859590317227542890, 0, 3760511215526653118, 17, 3422742085015202418, 4166493767557540602, 4093777385145650406, 4264913948209875330, 4022396825872636490, 3850583706264493318, 3940752456808556418, 3978200202734454858, 4607389331997019138, 4607890684289172858, 4210871323928259018, 3343966711611623738, 4059089074434558402, 3744294497372044050, 3807486119899620326, 4607336943021942498, 4310732720781223858] ++ tail) = some tail from by
      intro tail
      rfl) suffix1604
  | decide +kernel

theorem ok_root_2_9 : run_root_2 T4_9 suffix79 = some suffix1604 := by
  have h12 : allH [] run_root_2_9 suffix1604 = some suffix1604 := rfl
  have h11 := prepend (f := run_root_2_9) ok_root_2_9_11 h12
  have h10 := prepend (f := run_root_2_9) ok_root_2_9_10 h11
  have h9 := prepend (f := run_root_2_9) ok_root_2_9_9 h10
  have h8 := prepend (f := run_root_2_9) ok_root_2_9_8 h9
  have h7 := prepend (f := run_root_2_9) ok_root_2_9_7 h8
  have h6 := prepend (f := run_root_2_9) ok_root_2_9_6 h7
  have h5 := prepend (f := run_root_2_9) ok_root_2_9_5 h6
  have h4 := prepend (f := run_root_2_9) ok_root_2_9_4 h5
  have h3 := prepend (f := run_root_2_9) ok_root_2_9_3 h4
  have h2 := prepend (f := run_root_2_9) ok_root_2_9_2 h3
  have h1 := prepend (f := run_root_2_9) ok_root_2_9_1 h2
  have h0 := prepend (f := run_root_2_9) ok_root_2_9_0 h1
  exact h0

theorem ok_root_2_10 : run_root_2 T4_10 suffix1604 = some suffix1644 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_10 ([0, 3527423726603739086, 2614227582022851974, 0, 3553346567540534830, 3170594011250577406, 3044440685711756782, 2729189472943013534, 3913634220455571094, 3350984133026521086, 3580368406300855366, 3251606294918651358, 0, 2423691978585309182, 2477067100482297854, 1712264851055091710, 2442194436365491910, 5, 2504528520814796534, 1811963841693621670, 3316621131204533342, 5, 0, 4472212026944396998, 3180792687221546246, 4021720998730283922, 3378225951665036358, 3154000063185820082, 0, 5, 2496483983156583306, 5, 0, 2001835648566172862, 3562353364507420834, 0, 4391014137078890382, 3544339103054826266, 4419091171859692958, 4309950550915316354] ++ tail) = some tail from by
      intro tail
      rfl) suffix1644
  | decide +kernel

theorem ok_root_2_11 : run_root_2 T4_11 suffix1644 = some suffix1644 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1644
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix62 = some suffix1644 := by
  have h12 : allH [] run_root_2 suffix1644 = some suffix1644 := rfl
  have h11 := prepend (f := run_root_2) ok_root_2_11 h12
  have h10 := prepend (f := run_root_2) ok_root_2_10 h11
  have h9 := prepend (f := run_root_2) ok_root_2_9 h10
  have h8 := prepend (f := run_root_2) ok_root_2_8 h9
  have h7 := prepend (f := run_root_2) ok_root_2_7 h8
  have h6 := prepend (f := run_root_2) ok_root_2_6 h7
  have h5 := prepend (f := run_root_2) ok_root_2_5 h6
  have h4 := prepend (f := run_root_2) ok_root_2_4 h5
  have h3 := prepend (f := run_root_2) ok_root_2_3 h4
  have h2 := prepend (f := run_root_2) ok_root_2_2 h3
  have h1 := prepend (f := run_root_2) ok_root_2_1 h2
  have h0 := prepend (f := run_root_2) ok_root_2_0 h1
  exact h0

noncomputable def run_root_3 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_5.v).add T2_1.v).add T3_3.v).add v.v) T1_5 T2_1 T3_3 v L5

theorem ok_root_3_0 : run_root_3 T4_0 suffix1644 = some suffix1644 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1644
  | decide +kernel

theorem ok_root_3_1 : run_root_3 T4_1 suffix1644 = some suffix1644 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1644
  | decide +kernel

theorem ok_root_3_2 : run_root_3 T4_2 suffix1644 = some suffix1651 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_2 ([0, 0, 2287836323514178678, 2675858293280218214, 2431951111902931890, 2810253558044851398, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1651
  | decide +kernel

theorem ok_root_3_3 : run_root_3 T4_3 suffix1651 = some suffix1762 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_3 ([3237170471833180490, 0, 1846483246441540490, 17, 1963576450189839018, 0, 2134713227414244446, 0, 2233792780185836774, 1855490179651153206, 2170742265060076630, 2278828647568764070, 1873504526529031318, 1963576458997066990, 2206771027719236766, 0, 2422943964610542934, 2017619671822445998, 2260813914395319910, 2440958208451140870, 2675145346216590734, 2089677145559518558, 2278828166817463814, 5, 2350886190083734782, 2594080518513991062, 0, 1594281040587525462, 0, 1693360017741835750, 1846482070232551102, 9, 2242799309652282878, 2314857032082893778, 2467979170493877350, 2224784764787747854, 2449964136530832638, 0, 2107691466600590518, 17, 2341878922051079270, 2008612420818988118, 2071662746932898990, 17, 17, 17, 2179749052048600166, 2269821327988100190, 17, 0, 2170741766953110782, 2476986876570946750, 2684152390785686846, 2179749026395974934, 2350885623357910454, 2522022752535415934, 2720181041717271806, 2278828106478767318, 2449964677670948214, 2657131093493111942, 2395922083244838070, 2603087588878015806, 2449965175669042294, 2639116274186079478, 0, 1720381881576197278, 1765417731896429830, 9, 17, 1927547232532155574, 1603287733137206566, 2017619559969328262, 2134713072946465854, 1882511244848499822, 0, 1846482301951364502, 1990597120810880622, 1405129014751915606, 1477185900397064102, 1999604577562561862, 2134712154217704998, 1630308884392627702, 1720380091229499222, 2125705822252535038, 2305849592716176814, 9, 1945560969977220702, 2224784919531957430, 2395921464962714974, 1954568546937638158, 2098683219810266638, 2855615173350136838, 0, 2476986988043520762, 2828267759199951842, 0, 0, 2314857255567428766, 2531029934693915966, 2377907564426218582, 2576065836444962022, 2170741681062399078, 2359892530546912566, 0, 3010157046965214194, 3109313338644241886, 3517994521642147406, 3198927933877398774, 3483298263837186706, 3369961532652788578, 4157531065516301630] ++ tail) = some tail from by
      intro tail
      rfl) suffix1762
  | decide +kernel

theorem ok_root_3_4 : run_root_3 T4_4 suffix1762 = some suffix1771 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_4 ([1814198591750069590, 0, 0, 1630309219333352322, 2108304758604950678, 2846323961483299458, 0, 13, 3253762777354774890] ++ tail) = some tail from by
      intro tail
      rfl) suffix1771
  | decide +kernel

theorem ok_root_3_5 : run_root_3 T4_5 suffix1771 = some suffix1771 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1771
  | decide +kernel

theorem ok_root_3_6 : run_root_3 T4_6 suffix1771 = some suffix1772 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_6 ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1772
  | decide +kernel

theorem ok_root_3_7 : run_root_3 T4_7 suffix1772 = some suffix1773 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_7 ([215186453464772614] ++ tail) = some tail from by
      intro tail
      rfl) suffix1773
  | decide +kernel

theorem ok_root_3_8 : run_root_3 T4_8 suffix1773 = some suffix1775 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_8 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1775
  | decide +kernel

noncomputable def run_root_3_9 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_1.v).add T3_3.v).add T4_9.v).add v.v) T1_5 T2_1 T3_3 T4_9 v

theorem ok_root_3_9_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.l.v).add T3_3.l.v).add T4_9.l.v).add T5_0.l.v) T1_5.l T2_1.l T3_3.l T4_9.l T5_0.l suffix1776 = some suffix1776 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.l.v).add T3_3.l.v).add T4_9.l.v).add T5_0.l.v) T1_5.l T2_1.l T3_3.l T4_9.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1776
  | decide +kernel

theorem ok_root_3_9_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.l.v).add T3_3.l.v).add T4_9.l.v).add T5_0.r.v) T1_5.l T2_1.l T3_3.l T4_9.l T5_0.r suffix1776 = some suffix1776 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.l.v).add T3_3.l.v).add T4_9.l.v).add T5_0.r.v) T1_5.l T2_1.l T3_3.l T4_9.l T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1776
  | decide +kernel

theorem ok_root_3_9_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.l.v).add T3_3.l.v).add T4_9.r.v).add T5_0.l.v) T1_5.l T2_1.l T3_3.l T4_9.r T5_0.l suffix1776 = some suffix1777 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.l.v).add T3_3.l.v).add T4_9.r.v).add T5_0.l.v) T1_5.l T2_1.l T3_3.l T4_9.r T5_0.l ([2287836242128447970] ++ tail) = some tail from by
      intro tail
      rfl) suffix1777
  | decide +kernel

theorem ok_root_3_9_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.l.v).add T3_3.l.v).add T4_9.r.v).add T5_0.r.v) T1_5.l T2_1.l T3_3.l T4_9.r T5_0.r suffix1777 = some suffix1777 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.l.v).add T3_3.l.v).add T4_9.r.v).add T5_0.r.v) T1_5.l T2_1.l T3_3.l T4_9.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1777
  | decide +kernel

theorem ok_root_3_9_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.l.v).add T3_3.r.v).add T4_9.l.v).add T5_0.l.v) T1_5.l T2_1.l T3_3.r T4_9.l T5_0.l suffix1777 = some suffix1777 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.l.v).add T3_3.r.v).add T4_9.l.v).add T5_0.l.v) T1_5.l T2_1.l T3_3.r T4_9.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1777
  | decide +kernel

theorem ok_root_3_9_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.l.v).add T3_3.r.v).add T4_9.l.v).add T5_0.r.v) T1_5.l T2_1.l T3_3.r T4_9.l T5_0.r suffix1777 = some suffix1777 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.l.v).add T3_3.r.v).add T4_9.l.v).add T5_0.r.v) T1_5.l T2_1.l T3_3.r T4_9.l T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1777
  | decide +kernel

theorem ok_root_3_9_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.l.v).add T3_3.r.v).add T4_9.r.v).add T5_0.l.v) T1_5.l T2_1.l T3_3.r T4_9.r T5_0.l suffix1777 = some suffix1777 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.l.v).add T3_3.r.v).add T4_9.r.v).add T5_0.l.v) T1_5.l T2_1.l T3_3.r T4_9.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1777
  | decide +kernel

theorem ok_root_3_9_0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.l.v).add T3_3.r.v).add T4_9.r.v).add T5_0.r.v) T1_5.l T2_1.l T3_3.r T4_9.r T5_0.r suffix1777 = some suffix1777 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.l.v).add T3_3.r.v).add T4_9.r.v).add T5_0.r.v) T1_5.l T2_1.l T3_3.r T4_9.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1777
  | decide +kernel

theorem ok_root_3_9_0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.r.v).add T3_3.l.v).add T4_9.l.v).add T5_0.l.v) T1_5.l T2_1.r T3_3.l T4_9.l T5_0.l suffix1777 = some suffix1829 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.r.v).add T3_3.l.v).add T4_9.l.v).add T5_0.l.v) T1_5.l T2_1.r T3_3.l T4_9.l T5_0.l ([0, 1892539667821675634, 159635636512142882, 0, 387, 387, 0, 387, 387, 387, 387, 387, 0, 387, 387, 387, 387, 387, 387, 123, 387, 387, 387, 387, 387, 387, 387, 387, 503, 387, 387, 387, 387, 387, 387, 387, 617616095300764570, 9, 2848801130704674822, 0, 503, 503, 387, 387, 387, 387, 387, 387, 503, 503, 503, 1858318252457787398] ++ tail) = some tail from by
      intro tail
      rfl) suffix1829
  | decide +kernel

theorem ok_root_3_9_0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.r.v).add T3_3.l.v).add T4_9.l.v).add T5_0.r.v) T1_5.l T2_1.r T3_3.l T4_9.l T5_0.r suffix1829 = some suffix1879 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.r.v).add T3_3.l.v).add T4_9.l.v).add T5_0.r.v) T1_5.l T2_1.r T3_3.l T4_9.l T5_0.r ([0, 7181536588585010, 8249510373032830, 0, 387, 387, 21, 7252308711397482, 123, 123, 123, 123, 123, 123, 123, 123, 387, 387, 7832627818411850, 7916199585797458, 123, 123, 123, 123, 123, 123, 123, 123, 7585941595318306, 5681352413181074, 21, 621099450862395398, 0, 503, 8303081825735938, 387, 135107018096185630, 387, 387, 846402517487214598, 387, 123, 9, 503, 423205367011823894, 9, 378187040233689206, 8223710679635106, 701487662151196678, 8127133928022790] ++ tail) = some tail from by
      intro tail
      rfl) suffix1879
  | decide +kernel

theorem ok_root_3_9_0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.r.v).add T3_3.l.v).add T4_9.r.v).add T5_0.l.v) T1_5.l T2_1.r T3_3.l T4_9.r T5_0.l suffix1879 = some suffix2030 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.r.v).add T3_3.l.v).add T4_9.r.v).add T5_0.l.v) T1_5.l T2_1.r T3_3.l T4_9.r T5_0.l ([0, 2612095311771404730, 1288187822268365706, 2269822310709095606, 0, 387, 387, 503, 503, 387, 503, 503, 0, 387, 387, 503, 503, 503, 503, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 503, 503, 503, 503, 503, 503, 387, 387, 387, 387, 387, 387, 503, 387, 17, 0, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 0, 833173523923469798, 503, 503, 503, 503, 17, 2765666412693173634, 1505552132219205330, 17, 2278829991926070154, 0, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 0, 503, 503, 503, 503, 503, 503, 503, 503, 387, 387, 503, 387, 503, 387, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 3616397315526133930, 0, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 3459422652712861702, 0, 503, 503, 503, 503, 503, 503, 17, 2891319033961416570] ++ tail) = some tail from by
      intro tail
      rfl) suffix2030
  | decide +kernel

theorem ok_root_3_9_0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.r.v).add T3_3.l.v).add T4_9.r.v).add T5_0.r.v) T1_5.l T2_1.r T3_3.l T4_9.r T5_0.r suffix2030 = some suffix2196 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.r.v).add T3_3.l.v).add T4_9.r.v).add T5_0.r.v) T1_5.l T2_1.r T3_3.l T4_9.r T5_0.r ([0, 474421673975077770, 1369613254447889894, 0, 387, 503, 503, 503, 503, 276940588938124066, 503, 503, 387, 387, 387, 387, 387, 387, 387, 503, 387, 503, 503, 503, 503, 503, 503, 503, 387, 387, 387, 387, 387, 123, 387, 503, 24818174726503242, 0, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 969571341332897182, 0, 153130598732785230, 357891032854071962, 1279629221858577894, 852521731260329206, 315545955836310690, 151385157642450882, 503, 503, 663942293552634378, 204803830071953786, 1238498477397514490, 1068487805397855234, 700296358405347410, 1460375577717382010, 0, 503, 503, 503, 503, 503, 503, 503, 503, 387, 387, 387, 503, 387, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 106586656412317634, 0, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 1006180681312648002, 0, 503, 503, 8013145671390298, 503, 503, 772406917452379586, 475433224647685938, 503, 98709377934233902, 503, 503, 494248060277706918, 278013713599304646, 295509142142703074, 1396133476232148598, 1114055966028634474] ++ tail) = some tail from by
      intro tail
      rfl) suffix2196
  | decide +kernel

theorem ok_root_3_9_0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.r.v).add T3_3.r.v).add T4_9.l.v).add T5_0.l.v) T1_5.l T2_1.r T3_3.r T4_9.l T5_0.l suffix2196 = some suffix2196 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.r.v).add T3_3.r.v).add T4_9.l.v).add T5_0.l.v) T1_5.l T2_1.r T3_3.r T4_9.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2196
  | decide +kernel

theorem ok_root_3_9_0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.r.v).add T3_3.r.v).add T4_9.l.v).add T5_0.r.v) T1_5.l T2_1.r T3_3.r T4_9.l T5_0.r suffix2196 = some suffix2197 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.r.v).add T3_3.r.v).add T4_9.l.v).add T5_0.r.v) T1_5.l T2_1.r T3_3.r T4_9.l T5_0.r ([7260847292891430] ++ tail) = some tail from by
      intro tail
      rfl) suffix2197
  | decide +kernel

theorem ok_root_3_9_0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.r.v).add T3_3.r.v).add T4_9.r.v).add T5_0.l.v) T1_5.l T2_1.r T3_3.r T4_9.r T5_0.l suffix2197 = some suffix2198 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.r.v).add T3_3.r.v).add T4_9.r.v).add T5_0.l.v) T1_5.l T2_1.r T3_3.r T4_9.r T5_0.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2198
  | decide +kernel

theorem ok_root_3_9_0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.r.v).add T3_3.r.v).add T4_9.r.v).add T5_0.r.v) T1_5.l T2_1.r T3_3.r T4_9.r T5_0.r suffix2198 = some suffix2202 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.r.v).add T3_3.r.v).add T4_9.r.v).add T5_0.r.v) T1_5.l T2_1.r T3_3.r T4_9.r T5_0.r ([0, 1114539751837852046, 1892277102088496786, 1172523596272265170] ++ tail) = some tail from by
      intro tail
      rfl) suffix2202
  | decide +kernel

theorem ok_root_3_9_0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.l.v).add T3_3.l.v).add T4_9.l.v).add T5_0.l.v) T1_5.r T2_1.l T3_3.l T4_9.l T5_0.l suffix2202 = some suffix2202 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.l.v).add T3_3.l.v).add T4_9.l.v).add T5_0.l.v) T1_5.r T2_1.l T3_3.l T4_9.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2202
  | decide +kernel

theorem ok_root_3_9_0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.l.v).add T3_3.l.v).add T4_9.l.v).add T5_0.r.v) T1_5.r T2_1.l T3_3.l T4_9.l T5_0.r suffix2202 = some suffix2202 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.l.v).add T3_3.l.v).add T4_9.l.v).add T5_0.r.v) T1_5.r T2_1.l T3_3.l T4_9.l T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2202
  | decide +kernel

theorem ok_root_3_9_0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.l.v).add T3_3.l.v).add T4_9.r.v).add T5_0.l.v) T1_5.r T2_1.l T3_3.l T4_9.r T5_0.l suffix2202 = some suffix2202 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.l.v).add T3_3.l.v).add T4_9.r.v).add T5_0.l.v) T1_5.r T2_1.l T3_3.l T4_9.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2202
  | decide +kernel

theorem ok_root_3_9_0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.l.v).add T3_3.l.v).add T4_9.r.v).add T5_0.r.v) T1_5.r T2_1.l T3_3.l T4_9.r T5_0.r suffix2202 = some suffix2202 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.l.v).add T3_3.l.v).add T4_9.r.v).add T5_0.r.v) T1_5.r T2_1.l T3_3.l T4_9.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2202
  | decide +kernel

theorem ok_root_3_9_0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.l.v).add T3_3.r.v).add T4_9.l.v).add T5_0.l.v) T1_5.r T2_1.l T3_3.r T4_9.l T5_0.l suffix2202 = some suffix2202 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.l.v).add T3_3.r.v).add T4_9.l.v).add T5_0.l.v) T1_5.r T2_1.l T3_3.r T4_9.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2202
  | decide +kernel

theorem ok_root_3_9_0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.l.v).add T3_3.r.v).add T4_9.l.v).add T5_0.r.v) T1_5.r T2_1.l T3_3.r T4_9.l T5_0.r suffix2202 = some suffix2202 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.l.v).add T3_3.r.v).add T4_9.l.v).add T5_0.r.v) T1_5.r T2_1.l T3_3.r T4_9.l T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2202
  | decide +kernel

theorem ok_root_3_9_0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.l.v).add T3_3.r.v).add T4_9.r.v).add T5_0.l.v) T1_5.r T2_1.l T3_3.r T4_9.r T5_0.l suffix2202 = some suffix2202 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.l.v).add T3_3.r.v).add T4_9.r.v).add T5_0.l.v) T1_5.r T2_1.l T3_3.r T4_9.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2202
  | decide +kernel

theorem ok_root_3_9_0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.l.v).add T3_3.r.v).add T4_9.r.v).add T5_0.r.v) T1_5.r T2_1.l T3_3.r T4_9.r T5_0.r suffix2202 = some suffix2202 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.l.v).add T3_3.r.v).add T4_9.r.v).add T5_0.r.v) T1_5.r T2_1.l T3_3.r T4_9.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2202
  | decide +kernel

theorem ok_root_3_9_0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.r.v).add T3_3.l.v).add T4_9.l.v).add T5_0.l.v) T1_5.r T2_1.r T3_3.l T4_9.l T5_0.l suffix2202 = some suffix2204 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.r.v).add T3_3.l.v).add T4_9.l.v).add T5_0.l.v) T1_5.r T2_1.r T3_3.l T4_9.l T5_0.l ([0, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2204
  | decide +kernel

theorem ok_root_3_9_0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.r.v).add T3_3.l.v).add T4_9.l.v).add T5_0.r.v) T1_5.r T2_1.r T3_3.l T4_9.l T5_0.r suffix2204 = some suffix2206 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.r.v).add T3_3.l.v).add T4_9.l.v).add T5_0.r.v) T1_5.r T2_1.r T3_3.l T4_9.l T5_0.r ([0, 1381811946714578950] ++ tail) = some tail from by
      intro tail
      rfl) suffix2206
  | decide +kernel

theorem ok_root_3_9_0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.r.v).add T3_3.l.v).add T4_9.r.v).add T5_0.l.v) T1_5.r T2_1.r T3_3.l T4_9.r T5_0.l suffix2206 = some suffix2220 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.r.v).add T3_3.l.v).add T4_9.r.v).add T5_0.l.v) T1_5.r T2_1.r T3_3.l T4_9.r T5_0.l ([0, 9, 2343019000079849530, 3424751864608571398, 2551573227974414574, 4310013111895680034, 3234471748137342266, 2434312932349706246, 3949664401968726430, 3189014308198322622, 9, 3779947189029007934, 3055404846351192878, 3019139100281983022] ++ tail) = some tail from by
      intro tail
      rfl) suffix2220
  | decide +kernel

theorem ok_root_3_9_0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.r.v).add T3_3.l.v).add T4_9.r.v).add T5_0.r.v) T1_5.r T2_1.r T3_3.l T4_9.r T5_0.r suffix2220 = some suffix2235 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.r.v).add T3_3.l.v).add T4_9.r.v).add T5_0.r.v) T1_5.r T2_1.r T3_3.l T4_9.r T5_0.r ([0, 1731294744841033954, 1561309878692401742, 836529852164084906, 2082549050464278282, 1461606584193914938, 1543137493963870214, 494349223870009734, 2010105167328031754, 1236260087186658882, 1957837369881563430, 2272271581671593186, 1768158861576902258, 2245083438313017726, 1615010584527377406] ++ tail) = some tail from by
      intro tail
      rfl) suffix2235
  | decide +kernel

theorem ok_root_3_9_0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.r.v).add T3_3.r.v).add T4_9.l.v).add T5_0.l.v) T1_5.r T2_1.r T3_3.r T4_9.l T5_0.l suffix2235 = some suffix2235 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.r.v).add T3_3.r.v).add T4_9.l.v).add T5_0.l.v) T1_5.r T2_1.r T3_3.r T4_9.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2235
  | decide +kernel

theorem ok_root_3_9_0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.r.v).add T3_3.r.v).add T4_9.l.v).add T5_0.r.v) T1_5.r T2_1.r T3_3.r T4_9.l T5_0.r suffix2235 = some suffix2235 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.r.v).add T3_3.r.v).add T4_9.l.v).add T5_0.r.v) T1_5.r T2_1.r T3_3.r T4_9.l T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2235
  | decide +kernel

theorem ok_root_3_9_0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.r.v).add T3_3.r.v).add T4_9.r.v).add T5_0.l.v) T1_5.r T2_1.r T3_3.r T4_9.r T5_0.l suffix2235 = some suffix2236 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.r.v).add T3_3.r.v).add T4_9.r.v).add T5_0.l.v) T1_5.r T2_1.r T3_3.r T4_9.r T5_0.l ([3171562412136357894] ++ tail) = some tail from by
      intro tail
      rfl) suffix2236
  | decide +kernel

theorem ok_root_3_9_0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.r.v).add T3_3.r.v).add T4_9.r.v).add T5_0.r.v) T1_5.r T2_1.r T3_3.r T4_9.r T5_0.r suffix2236 = some suffix2239 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.r.v).add T3_3.r.v).add T4_9.r.v).add T5_0.r.v) T1_5.r T2_1.r T3_3.r T4_9.r T5_0.r ([0, 2019077181884338766, 1299169744322778242] ++ tail) = some tail from by
      intro tail
      rfl) suffix2239
  | decide +kernel

theorem ok_root_3_9_0 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_1.v).add T3_3.v).add T4_9.v).add T5_0.v) T1_5 T2_1 T3_3 T4_9 T5_0 suffix1775 = some suffix2239 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_5 T2_1 T3_3 T4_9 T5_0 suffix1776 = some suffix2239
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2202)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1777)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1777)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1776)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1776)
            · exact ok_root_3_9_0_b0
            · exact ok_root_3_9_0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1777)
            · exact ok_root_3_9_0_b2
            · exact ok_root_3_9_0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1777)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1777)
            · exact ok_root_3_9_0_b4
            · exact ok_root_3_9_0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1777)
            · exact ok_root_3_9_0_b6
            · exact ok_root_3_9_0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2196)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1879)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1829)
            · exact ok_root_3_9_0_b8
            · exact ok_root_3_9_0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2030)
            · exact ok_root_3_9_0_b10
            · exact ok_root_3_9_0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2197)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2196)
            · exact ok_root_3_9_0_b12
            · exact ok_root_3_9_0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2198)
            · exact ok_root_3_9_0_b14
            · exact ok_root_3_9_0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2202)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2202)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2202)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2202)
            · exact ok_root_3_9_0_b16
            · exact ok_root_3_9_0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2202)
            · exact ok_root_3_9_0_b18
            · exact ok_root_3_9_0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2202)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2202)
            · exact ok_root_3_9_0_b20
            · exact ok_root_3_9_0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2202)
            · exact ok_root_3_9_0_b22
            · exact ok_root_3_9_0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2235)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2206)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2204)
            · exact ok_root_3_9_0_b24
            · exact ok_root_3_9_0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2220)
            · exact ok_root_3_9_0_b26
            · exact ok_root_3_9_0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2235)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2235)
            · exact ok_root_3_9_0_b28
            · exact ok_root_3_9_0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2236)
            · exact ok_root_3_9_0_b30
            · exact ok_root_3_9_0_b31

theorem ok_root_3_9_1 : run_root_3_9 T5_1 suffix2239 = some suffix2244 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_9 T5_1 ([0, 7602885124458642, 7075974265748282, 6680502167455666, 1380963848806209378] ++ tail) = some tail from by
      intro tail
      rfl) suffix2244
  | decide +kernel

theorem ok_root_3_9_2 : run_root_3_9 T5_2 suffix2244 = some suffix2244 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_9 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2244
  | decide +kernel

theorem ok_root_3_9_3 : run_root_3_9 T5_3 suffix2244 = some suffix2244 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_9 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2244
  | decide +kernel

theorem ok_root_3_9_4 : run_root_3_9 T5_4 suffix2244 = some suffix2244 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_9 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2244
  | decide +kernel

theorem ok_root_3_9_5 : run_root_3_9 T5_5 suffix2244 = some suffix2244 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_9 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2244
  | decide +kernel

theorem ok_root_3_9_6 : run_root_3_9 T5_6 suffix2244 = some suffix2244 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_9 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2244
  | decide +kernel

theorem ok_root_3_9_7 : run_root_3_9 T5_7 suffix2244 = some suffix2244 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_9 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2244
  | decide +kernel

theorem ok_root_3_9_8 : run_root_3_9 T5_8 suffix2244 = some suffix2244 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_9 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2244
  | decide +kernel

theorem ok_root_3_9_9 : run_root_3_9 T5_9 suffix2244 = some suffix2244 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_9 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2244
  | decide +kernel

theorem ok_root_3_9_10 : run_root_3_9 T5_10 suffix2244 = some suffix2244 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_9 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2244
  | decide +kernel

theorem ok_root_3_9_11 : run_root_3_9 T5_11 suffix2244 = some suffix2248 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_9 T5_11 ([0, 3441090495762776614, 3350684688688809930, 4300944142421934766] ++ tail) = some tail from by
      intro tail
      rfl) suffix2248
  | decide +kernel

theorem ok_root_3_9 : run_root_3 T4_9 suffix1775 = some suffix2248 := by
  have h12 : allH [] run_root_3_9 suffix2248 = some suffix2248 := rfl
  have h11 := prepend (f := run_root_3_9) ok_root_3_9_11 h12
  have h10 := prepend (f := run_root_3_9) ok_root_3_9_10 h11
  have h9 := prepend (f := run_root_3_9) ok_root_3_9_9 h10
  have h8 := prepend (f := run_root_3_9) ok_root_3_9_8 h9
  have h7 := prepend (f := run_root_3_9) ok_root_3_9_7 h8
  have h6 := prepend (f := run_root_3_9) ok_root_3_9_6 h7
  have h5 := prepend (f := run_root_3_9) ok_root_3_9_5 h6
  have h4 := prepend (f := run_root_3_9) ok_root_3_9_4 h5
  have h3 := prepend (f := run_root_3_9) ok_root_3_9_3 h4
  have h2 := prepend (f := run_root_3_9) ok_root_3_9_2 h3
  have h1 := prepend (f := run_root_3_9) ok_root_3_9_1 h2
  have h0 := prepend (f := run_root_3_9) ok_root_3_9_0 h1
  exact h0

theorem ok_root_3_10 : run_root_3 T4_10 suffix2248 = some suffix2286 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_10 ([0, 0, 17, 3089476914433567698, 17, 0, 2485995143548997134, 1738855646394892094, 17, 2540038700499697070, 1748373019757198750, 2522024250392554394, 1811185919979076622, 17, 2675146294285985930, 0, 3670440760170580322, 3386714692524669546, 3206570913404405858, 3369553322364114882, 3643420559498409106, 0, 2558950000545503946, 1938275703652883122, 2945424145334148470, 2612378053770500418, 1865778872017017298, 2568744012345251938, 2649325656487237210, 2055571673297459074, 3386714718237099362, 3251607674505114818, 0, 1640510929114242382, 2370972656343193986, 2325110849796372146, 0, 3643418827722303442] ++ tail) = some tail from by
      intro tail
      rfl) suffix2286
  | decide +kernel

theorem ok_root_3_11 : run_root_3 T4_11 suffix2286 = some suffix2287 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_11 ([3080469569217628650] ++ tail) = some tail from by
      intro tail
      rfl) suffix2287
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix1644 = some suffix2287 := by
  have h12 : allH [] run_root_3 suffix2287 = some suffix2287 := rfl
  have h11 := prepend (f := run_root_3) ok_root_3_11 h12
  have h10 := prepend (f := run_root_3) ok_root_3_10 h11
  have h9 := prepend (f := run_root_3) ok_root_3_9 h10
  have h8 := prepend (f := run_root_3) ok_root_3_8 h9
  have h7 := prepend (f := run_root_3) ok_root_3_7 h8
  have h6 := prepend (f := run_root_3) ok_root_3_6 h7
  have h5 := prepend (f := run_root_3) ok_root_3_5 h6
  have h4 := prepend (f := run_root_3) ok_root_3_4 h5
  have h3 := prepend (f := run_root_3) ok_root_3_3 h4
  have h2 := prepend (f := run_root_3) ok_root_3_2 h3
  have h1 := prepend (f := run_root_3) ok_root_3_1 h2
  have h0 := prepend (f := run_root_3) ok_root_3_0 h1
  exact h0

noncomputable def run_root_4 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_5.v).add T2_1.v).add T3_4.v).add v.v) T1_5 T2_1 T3_4 v L5

theorem ok_root_4_0 : run_root_4 T4_0 suffix2287 = some suffix2288 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_0 ([2828278154322136302] ++ tail) = some tail from by
      intro tail
      rfl) suffix2288
  | decide +kernel

theorem ok_root_4_1 : run_root_4 T4_1 suffix2288 = some suffix2290 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_1 ([0, 3520235344190700322] ++ tail) = some tail from by
      intro tail
      rfl) suffix2290
  | decide +kernel

theorem ok_root_4_2 : run_root_4 T4_2 suffix2290 = some suffix2341 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_2 ([0, 0, 0, 2909685259278752602, 3198975847461558274, 2702167652356979546, 2990398157382360002, 3405838042378803258, 0, 5, 5, 5, 3162071315679026018, 5, 3491938229299451986, 3573442526385805394, 0, 0, 3700379562769650818, 5, 4051748440261006334, 4060992713024083202, 0, 2729189031006853954, 2981390708923431834, 3689221848492415106, 2972383299131734906, 4049026153724254450, 0, 3323778698481507314, 3432568514651626306, 3770976739623180402, 3843596956920191074, 3332671363776584690, 3634896220587039698, 4113021672787810474, 4185835361080973434, 0, 4168499266224288486, 0, 4574359673666278214, 4547667448228222050, 4070848459321672382, 4610405787641525150, 4592791181691638914, 0, 5, 3556936206103091074, 0, 3916146861341153354, 4323093447688034066] ++ tail) = some tail from by
      intro tail
      rfl) suffix2341
  | decide +kernel

noncomputable def run_root_4_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_1.v).add T3_4.v).add T4_3.v).add v.v) T1_5 T2_1 T3_4 T4_3 v

theorem ok_root_4_3_0 : run_root_4_3 T5_0 suffix2341 = some suffix2344 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_3 T5_0 ([0, 3918127790009010082, 4170329841847563922] ++ tail) = some tail from by
      intro tail
      rfl) suffix2344
  | decide +kernel

theorem ok_root_4_3_1 : run_root_4_3 T5_1 suffix2344 = some suffix2344 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_3 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2344
  | decide +kernel

theorem ok_root_4_3_2 : run_root_4_3 T5_2 suffix2344 = some suffix2344 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_3 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2344
  | decide +kernel

theorem ok_root_4_3_3 : run_root_4_3 T5_3 suffix2344 = some suffix2344 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_3 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2344
  | decide +kernel

theorem ok_root_4_3_4 : run_root_4_3 T5_4 suffix2344 = some suffix2344 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_3 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2344
  | decide +kernel

theorem ok_root_4_3_5 : run_root_4_3 T5_5 suffix2344 = some suffix2344 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_3 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2344
  | decide +kernel

theorem ok_root_4_3_6 : run_root_4_3 T5_6 suffix2344 = some suffix2344 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_3 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2344
  | decide +kernel

theorem ok_root_4_3_7 : run_root_4_3 T5_7 suffix2344 = some suffix2344 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_3 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2344
  | decide +kernel

theorem ok_root_4_3_8 : run_root_4_3 T5_8 suffix2344 = some suffix2344 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_3 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2344
  | decide +kernel

theorem ok_root_4_3_9 : run_root_4_3 T5_9 suffix2344 = some suffix2353 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_3 T5_9 ([0, 1369102523828135978, 0, 1837475901283846978, 17, 1936555488072362138, 1585274622908999234, 2235266902038597638, 1884566076452589574] ++ tail) = some tail from by
      intro tail
      rfl) suffix2353
  | decide +kernel

theorem ok_root_4_3_10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.l.v).add T3_4.l.v).add T4_3.l.v).add T5_10.l.v) T1_5.l T2_1.l T3_4.l T4_3.l T5_10.l suffix2354 = some suffix2457 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.l.v).add T3_4.l.v).add T4_3.l.v).add T5_10.l.v) T1_5.l T2_1.l T3_4.l T4_3.l T5_10.l ([0, 2080670886818372522, 2341879733975170102, 0, 175, 175, 175, 175, 2640059358435645442, 1015556875540820466, 2215778647905774474, 2431951464412470278, 1702368058617179066, 0, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 2423103724240746506, 0, 175, 175, 175, 175, 1303, 175, 175, 175, 67, 175, 67, 1303, 67, 175, 67, 175, 175, 175, 175, 175, 175, 175, 175, 175, 1197966150430590834, 0, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 67, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 2792239679305833394, 2314857839758089138, 3324544688358168546, 2756721940386715370] ++ tail) = some tail from by
      intro tail
      rfl) suffix2457
  | decide +kernel

theorem ok_root_4_3_10_b1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.r.l.v) T1_5.l.l T2_1.l.l T3_4.l.l T4_3.l.l T5_10.r.l suffix2458 = some suffix2459 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.r.l.v) T1_5.l.l T2_1.l.l T3_4.l.l T4_3.l.l T5_10.r.l ([2675427486795308134] ++ tail) = some tail from by
      intro tail
      rfl) suffix2459
  | decide +kernel

theorem ok_root_4_3_10_b1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.r.r.v) T1_5.l.l T2_1.l.l T3_4.l.l T4_3.l.l T5_10.r.r suffix2459 = some suffix2460 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.r.r.v) T1_5.l.l T2_1.l.l T3_4.l.l T4_3.l.l T5_10.r.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2460
  | decide +kernel

theorem ok_root_4_3_10_b1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.r.l.v) T1_5.l.l T2_1.l.l T3_4.l.l T4_3.l.r T5_10.r.l suffix2460 = some suffix2473 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.r.l.v) T1_5.l.l T2_1.l.l T3_4.l.l T4_3.l.r T5_10.r.l ([0, 439, 175, 439, 439, 175, 439, 175, 175, 175, 175, 175, 175] ++ tail) = some tail from by
      intro tail
      rfl) suffix2473
  | decide +kernel

theorem ok_root_4_3_10_b1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.r.r.v) T1_5.l.l T2_1.l.l T3_4.l.l T4_3.l.r T5_10.r.r suffix2473 = some suffix2483 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.r.r.v) T1_5.l.l T2_1.l.l T3_4.l.l T4_3.l.r T5_10.r.r ([0, 439, 439, 439, 439, 439, 439, 439, 439, 439] ++ tail) = some tail from by
      intro tail
      rfl) suffix2483
  | decide +kernel

theorem ok_root_4_3_10_b1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.r.l.v) T1_5.l.l T2_1.l.l T3_4.l.r T4_3.l.l T5_10.r.l suffix2483 = some suffix2498 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.r.l.v) T1_5.l.l T2_1.l.l T3_4.l.r T4_3.l.l T5_10.r.l ([0, 439, 439, 439, 1303, 5, 175, 439, 1303, 5, 439, 439, 175, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2498
  | decide +kernel

theorem ok_root_4_3_10_b1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.r.r.v) T1_5.l.l T2_1.l.l T3_4.l.r T4_3.l.l T5_10.r.r suffix2498 = some suffix2505 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.r.r.v) T1_5.l.l T2_1.l.l T3_4.l.r T4_3.l.l T5_10.r.r ([0, 439, 439, 5, 439, 439, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2505
  | decide +kernel

theorem ok_root_4_3_10_b1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.r.l.v) T1_5.l.l T2_1.l.l T3_4.l.r T4_3.l.r T5_10.r.l suffix2505 = some suffix2526 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.r.l.v) T1_5.l.l T2_1.l.l T3_4.l.r T4_3.l.r T5_10.r.l ([0, 439, 439, 439, 439, 175, 175, 175, 175, 175, 439, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175] ++ tail) = some tail from by
      intro tail
      rfl) suffix2526
  | decide +kernel

theorem ok_root_4_3_10_b1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.r.r.v) T1_5.l.l T2_1.l.l T3_4.l.r T4_3.l.r T5_10.r.r suffix2526 = some suffix2550 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.r.r.v) T1_5.l.l T2_1.l.l T3_4.l.r T4_3.l.r T5_10.r.r ([0, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439] ++ tail) = some tail from by
      intro tail
      rfl) suffix2550
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay05_01
