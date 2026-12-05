import MUB6Joint.FirstArithmetic.Parts.Slab08_03.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab08_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_8.v).add T2_3.v).add v.v) T1_8 T2_3 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix7 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([365615033373163350, 1937440650735123478, 2028062398899280538, 0, 98881288136805398, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix7
  | decide +kernel

noncomputable def run_root_1 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_8.v).add T2_3.v).add T3_1.v).add v.v) T1_8 T2_3 T3_1 v L5

theorem ok_root_1_0 : run_root_1 T4_0 suffix7 = some suffix7 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7
  | decide +kernel

theorem ok_root_1_1 : run_root_1 T4_1 suffix7 = some suffix7 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7
  | decide +kernel

theorem ok_root_1_2 : run_root_1 T4_2 suffix7 = some suffix7 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7
  | decide +kernel

theorem ok_root_1_3 : run_root_1 T4_3 suffix7 = some suffix7 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7
  | decide +kernel

theorem ok_root_1_4 : run_root_1 T4_4 suffix7 = some suffix8 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_4 ([2020840806568421922] ++ tail) = some tail from by
      intro tail
      rfl) suffix8
  | decide +kernel

theorem ok_root_1_5 : run_root_1 T4_5 suffix8 = some suffix9 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_5 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix9
  | decide +kernel

theorem ok_root_1_6 : run_root_1 T4_6 suffix9 = some suffix9 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9
  | decide +kernel

theorem ok_root_1_7 : run_root_1 T4_7 suffix9 = some suffix11 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_7 ([2435043450073125686, 2542901408983355398] ++ tail) = some tail from by
      intro tail
      rfl) suffix11
  | decide +kernel

theorem ok_root_1_8 : run_root_1 T4_8 suffix11 = some suffix19 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_8 ([0, 0, 5, 1071854395169756906, 1490688954629223898, 1463667580169983058, 1238083425500403242, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix19
  | decide +kernel

noncomputable def run_root_1_9 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_8.v).add T2_3.v).add T3_1.v).add T4_9.v).add v.v) T1_8 T2_3 T3_1 T4_9 v

theorem ok_root_1_9_0 : run_root_1_9 T5_0 suffix19 = some suffix19 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_9 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix19
  | decide +kernel

theorem ok_root_1_9_1 : run_root_1_9 T5_1 suffix19 = some suffix22 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_9 T5_1 ([0, 1490688134433052786, 1607780856780298746] ++ tail) = some tail from by
      intro tail
      rfl) suffix22
  | decide +kernel

theorem ok_root_1_9_2_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_1.l.v).add T4_9.l.v).add T5_2.l.v) T1_8.l T2_3.l T3_1.l T4_9.l T5_2.l suffix23 = some suffix24 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_1.l.v).add T4_9.l.v).add T5_2.l.v) T1_8.l T2_3.l T3_1.l T4_9.l T5_2.l ([441349760051595530] ++ tail) = some tail from by
      intro tail
      rfl) suffix24
  | decide +kernel

theorem ok_root_1_9_2_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_1.l.v).add T4_9.l.v).add T5_2.r.v) T1_8.l T2_3.l T3_1.l T4_9.l T5_2.r suffix24 = some suffix25 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_1.l.v).add T4_9.l.v).add T5_2.r.v) T1_8.l T2_3.l T3_1.l T4_9.l T5_2.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix25
  | decide +kernel

theorem ok_root_1_9_2_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_1.l.v).add T4_9.r.v).add T5_2.l.v) T1_8.l T2_3.l T3_1.l T4_9.r T5_2.l suffix25 = some suffix26 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_1.l.v).add T4_9.r.v).add T5_2.l.v) T1_8.l T2_3.l T3_1.l T4_9.r T5_2.l ([171133618974656858] ++ tail) = some tail from by
      intro tail
      rfl) suffix26
  | decide +kernel

theorem ok_root_1_9_2_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_1.l.v).add T4_9.r.v).add T5_2.r.v) T1_8.l T2_3.l T3_1.l T4_9.r T5_2.r suffix26 = some suffix27 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_1.l.v).add T4_9.r.v).add T5_2.r.v) T1_8.l T2_3.l T3_1.l T4_9.r T5_2.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix27
  | decide +kernel

theorem ok_root_1_9_2_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_1.r.v).add T4_9.l.v).add T5_2.l.v) T1_8.l T2_3.l T3_1.r T4_9.l T5_2.l suffix27 = some suffix28 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_1.r.v).add T4_9.l.v).add T5_2.l.v) T1_8.l T2_3.l T3_1.r T4_9.l T5_2.l ([792630900143720498] ++ tail) = some tail from by
      intro tail
      rfl) suffix28
  | decide +kernel

theorem ok_root_1_9_2_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_1.r.v).add T4_9.l.v).add T5_2.r.v) T1_8.l T2_3.l T3_1.r T4_9.l T5_2.r suffix28 = some suffix29 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_1.r.v).add T4_9.l.v).add T5_2.r.v) T1_8.l T2_3.l T3_1.r T4_9.l T5_2.r ([666530187744364562] ++ tail) = some tail from by
      intro tail
      rfl) suffix29
  | decide +kernel

theorem ok_root_1_9_2_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_1.r.v).add T4_9.r.v).add T5_2.l.v) T1_8.l T2_3.l T3_1.r T4_9.r T5_2.l suffix29 = some suffix30 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_1.r.v).add T4_9.r.v).add T5_2.l.v) T1_8.l T2_3.l T3_1.r T4_9.r T5_2.l ([603479569304520890] ++ tail) = some tail from by
      intro tail
      rfl) suffix30
  | decide +kernel

theorem ok_root_1_9_2_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_1.r.v).add T4_9.r.v).add T5_2.r.v) T1_8.l T2_3.l T3_1.r T4_9.r T5_2.r suffix30 = some suffix40 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_1.r.v).add T4_9.r.v).add T5_2.r.v) T1_8.l T2_3.l T3_1.r T4_9.r T5_2.r ([0, 21, 21, 17, 17, 17, 17, 21, 576458091899636106, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix40
  | decide +kernel

theorem ok_root_1_9_2_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_1.l.v).add T4_9.l.v).add T5_2.l.v) T1_8.l T2_3.r T3_1.l T4_9.l T5_2.l suffix40 = some suffix41 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_1.l.v).add T4_9.l.v).add T5_2.l.v) T1_8.l T2_3.r T3_1.l T4_9.l T5_2.l ([864687622752340074] ++ tail) = some tail from by
      intro tail
      rfl) suffix41
  | decide +kernel

theorem ok_root_1_9_2_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_1.l.v).add T4_9.l.v).add T5_2.r.v) T1_8.l T2_3.r T3_1.l T4_9.l T5_2.r suffix41 = some suffix46 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_1.l.v).add T4_9.l.v).add T5_2.r.v) T1_8.l T2_3.r T3_1.l T4_9.l T5_2.r ([0, 981781229996452002, 21, 21, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix46
  | decide +kernel

theorem ok_root_1_9_2_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_1.l.v).add T4_9.r.v).add T5_2.l.v) T1_8.l T2_3.r T3_1.l T4_9.r T5_2.l suffix46 = some suffix47 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_1.l.v).add T4_9.r.v).add T5_2.l.v) T1_8.l T2_3.r T3_1.l T4_9.r T5_2.l ([666528723647662410] ++ tail) = some tail from by
      intro tail
      rfl) suffix47
  | decide +kernel

theorem ok_root_1_9_2_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_1.l.v).add T4_9.r.v).add T5_2.r.v) T1_8.l T2_3.r T3_1.l T4_9.r T5_2.r suffix47 = some suffix54 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_1.l.v).add T4_9.r.v).add T5_2.r.v) T1_8.l T2_3.r T3_1.l T4_9.r T5_2.r ([0, 873694581099219282, 21, 1193449759681759418, 21, 684543190989564338, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix54
  | decide +kernel

theorem ok_root_1_9_2_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_1.r.v).add T4_9.l.v).add T5_2.l.v) T1_8.l T2_3.r T3_1.r T4_9.l T5_2.l suffix54 = some suffix70 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_1.r.v).add T4_9.l.v).add T5_2.l.v) T1_8.l T2_3.r T3_1.r T4_9.l T5_2.l ([0, 1400616377685694370, 17, 1301536932338157642, 17, 17, 17, 1598774233034508170, 17, 1778918535856076482, 1008803175761516802, 1202458225933949042, 1319551262475999314, 5, 5, 1535724358038288274] ++ tail) = some tail from by
      intro tail
      rfl) suffix70
  | decide +kernel

theorem ok_root_1_9_2_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_1.r.v).add T4_9.l.v).add T5_2.r.v) T1_8.l T2_3.r T3_1.r T4_9.l T5_2.r suffix70 = some suffix98 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_1.r.v).add T4_9.l.v).add T5_2.r.v) T1_8.l T2_3.r T3_1.r T4_9.l T5_2.r ([0, 1301537297519269674, 1161925880886380162, 1166429076602456042, 972774464407603058, 17, 17, 17, 17, 1472673615216649962, 1310544230503343618, 1778919012739904786, 1688846727933715954, 1580760585959957690, 1017810727299889122, 792630548216404146, 21, 1229480150258153266, 1062847161622476394, 1035825194264770554, 765609457107355498, 9, 1116889455313000386, 801637739145651946, 1544732029881898458, 1418631498055668874, 1364587778319095498, 1125897315908851082] ++ tail) = some tail from by
      intro tail
      rfl) suffix98
  | decide +kernel

theorem ok_root_1_9_2_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_1.r.v).add T4_9.r.v).add T5_2.l.v) T1_8.l T2_3.r T3_1.r T4_9.r T5_2.l suffix98 = some suffix121 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_1.r.v).add T4_9.r.v).add T5_2.l.v) T1_8.l T2_3.r T3_1.r T4_9.r T5_2.l ([0, 17, 1247493470329112834, 1238485970166966722, 17, 17, 17, 1571752257145718882, 17, 1769910992752641962, 1805939420044109994, 873694941951445434, 792629856332958346, 17, 1098875219479607610, 1053838986580478490, 1454658641344813482, 1220471675390421314, 1175435240787208778, 1661824584834079002, 1463666415860938890, 1697852960594381322, 1445651630418987434] ++ tail) = some tail from by
      intro tail
      rfl) suffix121
  | decide +kernel

theorem ok_root_1_9_2_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_1.r.v).add T4_9.r.v).add T5_2.r.v) T1_8.l T2_3.r T3_1.r T4_9.r T5_2.r suffix121 = some suffix343 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_1.r.v).add T4_9.r.v).add T5_2.r.v) T1_8.l T2_3.r T3_1.r T4_9.r T5_2.r ([0, 1071853247995087026, 819651853479028834, 1026816993738484098, 711565234453711194, 17, 1089868183031662466, 1274515333651941626, 1008803200249178282, 1400615668807198690, 1166428694300657450, 1364586484981508330, 1071852715252099186, 1634803218579425010, 0, 17, 1, 17, 17, 17, 1, 17, 17, 2139205801579415066, 17, 17, 17, 17, 1229479295032403858, 17, 17, 17, 17, 1914026249971435002, 1, 1850975554318575306, 1742889326395229642, 17, 1, 2022112597747574258, 1986084032522962034, 1625795675325073442, 0, 17, 17, 17, 17, 1337565213424929066, 990788230802811162, 1220471313414769298, 17, 17, 17, 846673109849586378, 1787924807021340650, 5, 5, 1977076266039084818, 1887004436290078138, 1932039848263616666, 5, 603479140319201666, 21, 441349317217479282, 21, 855681037061269730, 468371761048029322, 738587248728623594, 216170043889699298, 936745113564334290, 0, 21, 21, 21, 21, 21, 21, 1490687833559615330, 1283522431122917050, 1337565136811370602, 21, 21, 21, 21, 1134903660649584698, 21, 21, 21, 801636694970141202, 144111415578593778, 0, 1553738382747441290, 1418630522767030338, 1481680590965090610, 1301536734677461274, 17, 17, 17, 17, 1832961362205939650, 1742889481344530250, 1787925125259118706, 1661824430173751330, 1923033543702443850, 1859983277776737978, 1877997323897755642, 1787925451584382850, 1337565763867441434, 1143911130214439162, 1211464802326469082, 945752578888600050, 1427637932466452666, 1256501318408353922, 1310544191621511546, 1062846405322660218, 1634803133262248018, 1490688074069030906, 1544730908631677202, 1328558246777080050, 1733882514009290722, 1616789082636662626, 1643810315114969250, 2039, 0, 1238486696569329650, 21, 1044831727640717570, 21, 1373594917251462986, 1161926043935737490, 1175436387283093594, 774616423939483618, 1634803236341798570, 1463666678151923122, 1481680573902972842, 1175436022513305314, 1787925868435084762, 1679839786616005754, 2039, 688415257814249478, 21, 21, 21, 21, 1008803596584327210, 612487250215557042, 657522756569622914, 21, 1274515485279197050, 945753030359217842, 2039, 315248901799602290, 1445652537348380330, 1161926198952793442, 2039, 2039, 0, 1409622781960980986, 1175435712906373658, 1355579354227788498, 1071852663418506050, 17, 1292529552158263722, 1454658777790343810, 1184442920139049706, 1742888871086336314, 1571752136718944546, 13, 1526627921456687682, 1841968277527718090, 1706860374497093778, 1805939213910747570, 1634802453614291418, 1098874613839121082, 729579598904699682, 990787999150672818, 21, 1193450429234670178, 855680650296208058, 1089867431294757730, 630500466561395774, 1445651458913692154, 1161924768221776434, 1364586390458256122, 981780439144180658, 1553738090379594122, 2039, 1472673030463785626, 1125895936197577530, 0, 801637106859125354, 21, 540428027279248430, 21, 936745421837666778, 180141194895329858, 657521986505149402, 8406316527074534, 1301536227670690066, 738586411378665714, 1166295970500479690, 5, 2039, 963766924786493282, 1292528907167763026, 836874433955101362, 21, 21, 21, 21, 198155482322054018, 21, 8661215213915494, 21, 603478551732947634, 21, 117089310270344558, 21, 2039, 2039, 216168956743585046, 7250119938260238] ++ tail) = some tail from by
      intro tail
      rfl) suffix343
  | decide +kernel

theorem ok_root_1_9_2_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_1.l.v).add T4_9.l.v).add T5_2.l.v) T1_8.r T2_3.l T3_1.l T4_9.l T5_2.l suffix343 = some suffix343 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_1.l.v).add T4_9.l.v).add T5_2.l.v) T1_8.r T2_3.l T3_1.l T4_9.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix343
  | decide +kernel

theorem ok_root_1_9_2_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_1.l.v).add T4_9.l.v).add T5_2.r.v) T1_8.r T2_3.l T3_1.l T4_9.l T5_2.r suffix343 = some suffix343 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_1.l.v).add T4_9.l.v).add T5_2.r.v) T1_8.r T2_3.l T3_1.l T4_9.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix343
  | decide +kernel

theorem ok_root_1_9_2_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_1.l.v).add T4_9.r.v).add T5_2.l.v) T1_8.r T2_3.l T3_1.l T4_9.r T5_2.l suffix343 = some suffix343 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_1.l.v).add T4_9.r.v).add T5_2.l.v) T1_8.r T2_3.l T3_1.l T4_9.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix343
  | decide +kernel

theorem ok_root_1_9_2_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_1.l.v).add T4_9.r.v).add T5_2.r.v) T1_8.r T2_3.l T3_1.l T4_9.r T5_2.r suffix343 = some suffix343 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_1.l.v).add T4_9.r.v).add T5_2.r.v) T1_8.r T2_3.l T3_1.l T4_9.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix343
  | decide +kernel

theorem ok_root_1_9_2_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_1.r.v).add T4_9.l.v).add T5_2.l.v) T1_8.r T2_3.l T3_1.r T4_9.l T5_2.l suffix343 = some suffix343 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_1.r.v).add T4_9.l.v).add T5_2.l.v) T1_8.r T2_3.l T3_1.r T4_9.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix343
  | decide +kernel

theorem ok_root_1_9_2_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_1.r.v).add T4_9.l.v).add T5_2.r.v) T1_8.r T2_3.l T3_1.r T4_9.l T5_2.r suffix343 = some suffix344 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_1.r.v).add T4_9.l.v).add T5_2.r.v) T1_8.r T2_3.l T3_1.r T4_9.l T5_2.r ([8890731503286626] ++ tail) = some tail from by
      intro tail
      rfl) suffix344
  | decide +kernel

theorem ok_root_1_9_2_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_1.r.v).add T4_9.r.v).add T5_2.l.v) T1_8.r T2_3.l T3_1.r T4_9.r T5_2.l suffix344 = some suffix344 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_1.r.v).add T4_9.r.v).add T5_2.l.v) T1_8.r T2_3.l T3_1.r T4_9.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix344
  | decide +kernel

theorem ok_root_1_9_2_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_1.r.v).add T4_9.r.v).add T5_2.r.v) T1_8.r T2_3.l T3_1.r T4_9.r T5_2.r suffix344 = some suffix345 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_1.r.v).add T4_9.r.v).add T5_2.r.v) T1_8.r T2_3.l T3_1.r T4_9.r T5_2.r ([8565198157343130] ++ tail) = some tail from by
      intro tail
      rfl) suffix345
  | decide +kernel

theorem ok_root_1_9_2_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_1.l.v).add T4_9.l.v).add T5_2.l.v) T1_8.r T2_3.r T3_1.l T4_9.l T5_2.l suffix345 = some suffix346 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_1.l.v).add T4_9.l.v).add T5_2.l.v) T1_8.r T2_3.r T3_1.l T4_9.l T5_2.l ([261205689899555426] ++ tail) = some tail from by
      intro tail
      rfl) suffix346
  | decide +kernel

theorem ok_root_1_9_2_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_1.l.v).add T4_9.l.v).add T5_2.r.v) T1_8.r T2_3.r T3_1.l T4_9.l T5_2.r suffix346 = some suffix347 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_1.l.v).add T4_9.l.v).add T5_2.r.v) T1_8.r T2_3.r T3_1.l T4_9.l T5_2.r ([8459207989889450] ++ tail) = some tail from by
      intro tail
      rfl) suffix347
  | decide +kernel

theorem ok_root_1_9_2_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_1.l.v).add T4_9.r.v).add T5_2.l.v) T1_8.r T2_3.r T3_1.l T4_9.r T5_2.l suffix347 = some suffix348 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_1.l.v).add T4_9.r.v).add T5_2.l.v) T1_8.r T2_3.r T3_1.l T4_9.r T5_2.l ([8783740106115890] ++ tail) = some tail from by
      intro tail
      rfl) suffix348
  | decide +kernel

theorem ok_root_1_9_2_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_1.l.v).add T4_9.r.v).add T5_2.r.v) T1_8.r T2_3.r T3_1.l T4_9.r T5_2.r suffix348 = some suffix349 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_1.l.v).add T4_9.r.v).add T5_2.r.v) T1_8.r T2_3.r T3_1.l T4_9.r T5_2.r ([8159908513761842] ++ tail) = some tail from by
      intro tail
      rfl) suffix349
  | decide +kernel

theorem ok_root_1_9_2_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_1.r.v).add T4_9.l.v).add T5_2.l.v) T1_8.r T2_3.r T3_1.r T4_9.l T5_2.l suffix349 = some suffix350 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_1.r.v).add T4_9.l.v).add T5_2.l.v) T1_8.r T2_3.r T3_1.r T4_9.l T5_2.l ([828563009734449418] ++ tail) = some tail from by
      intro tail
      rfl) suffix350
  | decide +kernel

theorem ok_root_1_9_2_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_1.r.v).add T4_9.l.v).add T5_2.r.v) T1_8.r T2_3.r T3_1.r T4_9.l T5_2.r suffix350 = some suffix363 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_1.r.v).add T4_9.l.v).add T5_2.r.v) T1_8.r T2_3.r T3_1.r T4_9.l T5_2.r ([0, 21, 21, 657523100669663458, 21, 684544183444756682, 72055003657549858, 1319517122073728706, 990789310192342994, 477379416671368874, 315091114140899858, 891288326932273394, 80579483123325002] ++ tail) = some tail from by
      intro tail
      rfl) suffix363
  | decide +kernel

theorem ok_root_1_9_2_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_1.r.v).add T4_9.r.v).add T5_2.l.v) T1_8.r T2_3.r T3_1.r T4_9.r T5_2.l suffix363 = some suffix375 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_1.r.v).add T4_9.r.v).add T5_2.l.v) T1_8.r T2_3.r T3_1.r T4_9.r T5_2.l ([0, 468371254870358682, 729580333720795674, 567450531993307922, 828658765754276434, 666528723672206226, 1400616081537931778, 1107882316136987042, 1373594062527675146, 990788334593788650, 837525996386130626, 459363943971208334] ++ tail) = some tail from by
      intro tail
      rfl) suffix375
  | decide +kernel

theorem ok_root_1_9_2_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_1.r.v).add T4_9.r.v).add T5_2.r.v) T1_8.r T2_3.r T3_1.r T4_9.r T5_2.r suffix375 = some suffix510 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_1.r.v).add T4_9.r.v).add T5_2.r.v) T1_8.r T2_3.r T3_1.r T4_9.r T5_2.r ([0, 21, 333263806938348018, 21, 45033284288523050, 21, 306241458129590834, 8459113182267802, 8941888859605962, 21, 0, 1107882367588538802, 828659379678575034, 927738236272155282, 21, 1202458140101491026, 954760375344519490, 1035824833411856946, 666529921606883954, 1418630522997315818, 1193450709182879930, 1274515128599714250, 936745319780940274, 1526717107294042234, 1337566129144879146, 1382601742927673690, 2047, 864688193893947986, 21, 21, 21, 5, 630501477093472786, 729580307883752178, 198155895401134986, 1193450734952438162, 864688194174892442, 972774176954325658, 459364072883338010, 1310544531388799266, 1017810830563088642, 1098875202668255778, 621493968609663618, 0, 21, 21, 21, 567451150979717426, 21, 21, 21, 846673804247267450, 21, 315248876176013890, 21, 1026818098529220514, 414329227920774818, 2039, 2039, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 486386572883720402, 21, 8600520428837594, 21, 0, 738586875585981330, 21, 1, 21, 846673502748523322, 315249038600588282, 666529341182946398, 8924969700093358, 1116888900889029338, 630500278521826178, 963766238378920962, 288226371381783918, 1229479140572224106, 2043, 1080860103392201634, 423334729276411142, 1, 21, 459364218262330406, 21, 21, 729579582076640218, 8942348160544006, 1, 21, 855680642108373866, 99076265378454686, 603478843530079454, 8564433158286862, 0, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 2039, 2039, 8001748906569134, 21, 21, 21, 21, 21, 21, 7857327090314334, 21, 21, 21, 8555853393836914, 21, 21, 21, 8899279011748626, 7734586499975690, 8371332300434542, 7162779616062330] ++ tail) = some tail from by
      intro tail
      rfl) suffix510
  | decide +kernel

theorem ok_root_1_9_2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_8.v).add T2_3.v).add T3_1.v).add T4_9.v).add T5_2.v) T1_8 T2_3 T3_1 T4_9 T5_2 suffix22 = some suffix510 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_8 T2_3 T3_1 T4_9 T5_2 suffix23 = some suffix510
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix343)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix40)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix27)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix25)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix24)
            · exact ok_root_1_9_2_b0
            · exact ok_root_1_9_2_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix26)
            · exact ok_root_1_9_2_b2
            · exact ok_root_1_9_2_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix29)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix28)
            · exact ok_root_1_9_2_b4
            · exact ok_root_1_9_2_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix30)
            · exact ok_root_1_9_2_b6
            · exact ok_root_1_9_2_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix54)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix46)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix41)
            · exact ok_root_1_9_2_b8
            · exact ok_root_1_9_2_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix47)
            · exact ok_root_1_9_2_b10
            · exact ok_root_1_9_2_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix98)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix70)
            · exact ok_root_1_9_2_b12
            · exact ok_root_1_9_2_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix121)
            · exact ok_root_1_9_2_b14
            · exact ok_root_1_9_2_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix345)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix343)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix343)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix343)
            · exact ok_root_1_9_2_b16
            · exact ok_root_1_9_2_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix343)
            · exact ok_root_1_9_2_b18
            · exact ok_root_1_9_2_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix344)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix343)
            · exact ok_root_1_9_2_b20
            · exact ok_root_1_9_2_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix344)
            · exact ok_root_1_9_2_b22
            · exact ok_root_1_9_2_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix349)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix347)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix346)
            · exact ok_root_1_9_2_b24
            · exact ok_root_1_9_2_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix348)
            · exact ok_root_1_9_2_b26
            · exact ok_root_1_9_2_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix363)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix350)
            · exact ok_root_1_9_2_b28
            · exact ok_root_1_9_2_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix375)
            · exact ok_root_1_9_2_b30
            · exact ok_root_1_9_2_b31

theorem ok_root_1_9_3 : run_root_1_9 T5_3 suffix510 = some suffix553 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_9 T5_3 ([0, 8706141854640010, 8582815484799210, 8423997513557746, 8370825437104298, 206245423791673350, 0, 21, 702559027193742986, 495393297585006626, 765608649545721306, 1152918809844376494, 918731301965575570, 21, 21, 21, 21, 7783355205927330, 0, 21, 21, 5, 881195108056167978, 21, 21, 21, 5, 51495967085558050, 21, 21, 21, 21, 6834426052351274, 0, 21, 21, 6930654036411878, 21, 21, 21, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix553
  | decide +kernel

theorem ok_root_1_9_4 : run_root_1_9 T5_4 suffix553 = some suffix553 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_9 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix553
  | decide +kernel

theorem ok_root_1_9_5 : run_root_1_9 T5_5 suffix553 = some suffix553 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_9 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix553
  | decide +kernel

theorem ok_root_1_9_6 : run_root_1_9 T5_6 suffix553 = some suffix553 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_9 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix553
  | decide +kernel

theorem ok_root_1_9_7 : run_root_1_9 T5_7 suffix553 = some suffix553 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_9 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix553
  | decide +kernel

theorem ok_root_1_9_8 : run_root_1_9 T5_8 suffix553 = some suffix553 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_9 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix553
  | decide +kernel

theorem ok_root_1_9_9 : run_root_1_9 T5_9 suffix553 = some suffix553 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_9 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix553
  | decide +kernel

theorem ok_root_1_9_10 : run_root_1_9 T5_10 suffix553 = some suffix553 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_9 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix553
  | decide +kernel

theorem ok_root_1_9_11 : run_root_1_9 T5_11 suffix553 = some suffix553 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_9 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix553
  | decide +kernel

theorem ok_root_1_9 : run_root_1 T4_9 suffix19 = some suffix553 := by
  have h12 : allH [] run_root_1_9 suffix553 = some suffix553 := rfl
  have h11 := prepend (f := run_root_1_9) ok_root_1_9_11 h12
  have h10 := prepend (f := run_root_1_9) ok_root_1_9_10 h11
  have h9 := prepend (f := run_root_1_9) ok_root_1_9_9 h10
  have h8 := prepend (f := run_root_1_9) ok_root_1_9_8 h9
  have h7 := prepend (f := run_root_1_9) ok_root_1_9_7 h8
  have h6 := prepend (f := run_root_1_9) ok_root_1_9_6 h7
  have h5 := prepend (f := run_root_1_9) ok_root_1_9_5 h6
  have h4 := prepend (f := run_root_1_9) ok_root_1_9_4 h5
  have h3 := prepend (f := run_root_1_9) ok_root_1_9_3 h4
  have h2 := prepend (f := run_root_1_9) ok_root_1_9_2 h3
  have h1 := prepend (f := run_root_1_9) ok_root_1_9_1 h2
  have h0 := prepend (f := run_root_1_9) ok_root_1_9_0 h1
  exact h0

theorem ok_root_1_10 : run_root_1 T4_10 suffix553 = some suffix576 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_10 ([0, 0, 441350042102819138, 0, 1517708820185262818, 0, 1328558305297254906, 1697852916639271274, 1409622789235427594, 720572639145519890, 81061891063565162, 1125895901435710170, 333262709987638090, 0, 972773497394318422, 0, 153118656918900038, 7768798462413926, 21, 0, 0, 187728408350816794, 6357742612122938] ++ tail) = some tail from by
      intro tail
      rfl) suffix576
  | decide +kernel

theorem ok_root_1_11 : run_root_1 T4_11 suffix576 = some suffix576 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix576
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix7 = some suffix576 := by
  have h12 : allH [] run_root_1 suffix576 = some suffix576 := rfl
  have h11 := prepend (f := run_root_1) ok_root_1_11 h12
  have h10 := prepend (f := run_root_1) ok_root_1_10 h11
  have h9 := prepend (f := run_root_1) ok_root_1_9 h10
  have h8 := prepend (f := run_root_1) ok_root_1_8 h9
  have h7 := prepend (f := run_root_1) ok_root_1_7 h8
  have h6 := prepend (f := run_root_1) ok_root_1_6 h7
  have h5 := prepend (f := run_root_1) ok_root_1_5 h6
  have h4 := prepend (f := run_root_1) ok_root_1_4 h5
  have h3 := prepend (f := run_root_1) ok_root_1_3 h4
  have h2 := prepend (f := run_root_1) ok_root_1_2 h3
  have h1 := prepend (f := run_root_1) ok_root_1_1 h2
  have h0 := prepend (f := run_root_1) ok_root_1_0 h1
  exact h0

noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_8.v).add T2_3.v).add T3_2.v).add v.v) T1_8 T2_3 T3_2 v L5

theorem ok_root_2_0 : run_root_2 T4_0 suffix576 = some suffix576 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix576
  | decide +kernel

theorem ok_root_2_1 : run_root_2 T4_1 suffix576 = some suffix576 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix576
  | decide +kernel

theorem ok_root_2_2 : run_root_2 T4_2 suffix576 = some suffix576 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix576
  | decide +kernel

theorem ok_root_2_3 : run_root_2 T4_3 suffix576 = some suffix576 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix576
  | decide +kernel

theorem ok_root_2_4 : run_root_2 T4_4 suffix576 = some suffix578 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_4 ([9, 2677873771328055834] ++ tail) = some tail from by
      intro tail
      rfl) suffix578
  | decide +kernel

theorem ok_root_2_5 : run_root_2 T4_5 suffix578 = some suffix580 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_5 ([9, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix580
  | decide +kernel

theorem ok_root_2_6 : run_root_2 T4_6 suffix580 = some suffix585 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_6 ([2515425249907582070, 3054859642422171818, 1114125331306988898, 6714785943176266, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix585
  | decide +kernel

theorem ok_root_2_7 : run_root_2 T4_7 suffix585 = some suffix587 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_7 ([1966510600867550110, 1471079659449974790] ++ tail) = some tail from by
      intro tail
      rfl) suffix587
  | decide +kernel

theorem ok_root_2_8 : run_root_2 T4_8 suffix587 = some suffix590 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_8 ([0, 1814948686011544262, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix590
  | decide +kernel

noncomputable def run_root_2_9 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_8.v).add T2_3.v).add T3_2.v).add T4_9.v).add v.v) T1_8 T2_3 T3_2 T4_9 v

theorem ok_root_2_9_0 : run_root_2_9 T5_0 suffix590 = some suffix590 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_9 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix590
  | decide +kernel

theorem ok_root_2_9_1 : run_root_2_9 T5_1 suffix590 = some suffix592 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_9 T5_1 ([0, 2778717489000118794] ++ tail) = some tail from by
      intro tail
      rfl) suffix592
  | decide +kernel

theorem ok_root_2_9_2_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_2.l.v).add T4_9.l.v).add T5_2.l.v) T1_8.l T2_3.l T3_2.l T4_9.l T5_2.l suffix593 = some suffix594 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_2.l.v).add T4_9.l.v).add T5_2.l.v) T1_8.l T2_3.l T3_2.l T4_9.l T5_2.l ([1238487615113320322] ++ tail) = some tail from by
      intro tail
      rfl) suffix594
  | decide +kernel

theorem ok_root_2_9_2_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_2.l.v).add T4_9.l.v).add T5_2.r.v) T1_8.l T2_3.l T3_2.l T4_9.l T5_2.r suffix594 = some suffix595 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_2.l.v).add T4_9.l.v).add T5_2.r.v) T1_8.l T2_3.l T3_2.l T4_9.l T5_2.r ([1193451661621790482] ++ tail) = some tail from by
      intro tail
      rfl) suffix595
  | decide +kernel

theorem ok_root_2_9_2_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_2.l.v).add T4_9.r.v).add T5_2.l.v) T1_8.l T2_3.l T3_2.l T4_9.r T5_2.l suffix595 = some suffix596 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_2.l.v).add T4_9.r.v).add T5_2.l.v) T1_8.l T2_3.l T3_2.l T4_9.r T5_2.l ([1220473129866356794] ++ tail) = some tail from by
      intro tail
      rfl) suffix596
  | decide +kernel

theorem ok_root_2_9_2_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_2.l.v).add T4_9.r.v).add T5_2.r.v) T1_8.l T2_3.l T3_2.l T4_9.r T5_2.r suffix596 = some suffix597 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_2.l.v).add T4_9.r.v).add T5_2.r.v) T1_8.l T2_3.l T3_2.l T4_9.r T5_2.r ([1071854402200619010] ++ tail) = some tail from by
      intro tail
      rfl) suffix597
  | decide +kernel

theorem ok_root_2_9_2_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_2.r.v).add T4_9.l.v).add T5_2.l.v) T1_8.l T2_3.l T3_2.r T4_9.l T5_2.l suffix597 = some suffix597 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_2.r.v).add T4_9.l.v).add T5_2.l.v) T1_8.l T2_3.l T3_2.r T4_9.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix597
  | decide +kernel

theorem ok_root_2_9_2_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_2.r.v).add T4_9.l.v).add T5_2.r.v) T1_8.l T2_3.l T3_2.r T4_9.l T5_2.r suffix597 = some suffix597 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_2.r.v).add T4_9.l.v).add T5_2.r.v) T1_8.l T2_3.l T3_2.r T4_9.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix597
  | decide +kernel

theorem ok_root_2_9_2_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_2.r.v).add T4_9.r.v).add T5_2.l.v) T1_8.l T2_3.l T3_2.r T4_9.r T5_2.l suffix597 = some suffix597 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_2.r.v).add T4_9.r.v).add T5_2.l.v) T1_8.l T2_3.l T3_2.r T4_9.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix597
  | decide +kernel

theorem ok_root_2_9_2_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_2.r.v).add T4_9.r.v).add T5_2.r.v) T1_8.l T2_3.l T3_2.r T4_9.r T5_2.r suffix597 = some suffix597 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_2.r.v).add T4_9.r.v).add T5_2.r.v) T1_8.l T2_3.l T3_2.r T4_9.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix597
  | decide +kernel

theorem ok_root_2_9_2_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_2.l.v).add T4_9.l.v).add T5_2.l.v) T1_8.l T2_3.r T3_2.l T4_9.l T5_2.l suffix597 = some suffix602 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_2.l.v).add T4_9.l.v).add T5_2.l.v) T1_8.l T2_3.r T3_2.l T4_9.l T5_2.l ([0, 17, 17, 5, 1787926263483463378] ++ tail) = some tail from by
      intro tail
      rfl) suffix602
  | decide +kernel

theorem ok_root_2_9_2_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_2.l.v).add T4_9.l.v).add T5_2.r.v) T1_8.l T2_3.r T3_2.l T4_9.l T5_2.r suffix602 = some suffix613 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_2.l.v).add T4_9.l.v).add T5_2.r.v) T1_8.l T2_3.r T3_2.l T4_9.l T5_2.r ([0, 17, 17, 17, 1, 1292530647751620426, 1098876129987384954, 1661825705770063306, 1508703696371659810, 1986085222336623818, 1923035239795061454] ++ tail) = some tail from by
      intro tail
      rfl) suffix613
  | decide +kernel

theorem ok_root_2_9_2_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_2.l.v).add T4_9.r.v).add T5_2.l.v) T1_8.l T2_3.r T3_2.l T4_9.r T5_2.l suffix613 = some suffix634 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_2.l.v).add T4_9.r.v).add T5_2.l.v) T1_8.l T2_3.r T3_2.l T4_9.r T5_2.l ([0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 1751897182602811338, 17, 1796932864765610234, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix634
  | decide +kernel

theorem ok_root_2_9_2_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_2.l.v).add T4_9.r.v).add T5_2.r.v) T1_8.l T2_3.r T3_2.l T4_9.r T5_2.r suffix634 = some suffix837 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_2.l.v).add T4_9.r.v).add T5_2.r.v) T1_8.l T2_3.r T3_2.l T4_9.r T5_2.r ([0, 17, 17, 17, 17, 17, 17, 9, 9, 1914026803212969466, 1823955145522316410, 1959062519718684482, 1832962086265947658, 17, 17, 17, 2355380260790584514, 1166429746063534138, 855681732351199130, 1116890020651256154, 666530521343306018, 17, 17, 9, 9, 0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 1932040897257510618, 17, 17, 17, 17, 17, 1382602322664241154, 17, 1202458251351619834, 17, 17, 17, 17, 1832961899047098218, 1751897303335548610, 1751896938024482858, 2039, 17, 1905019931129648666, 17, 2047, 0, 17, 17, 17, 17, 17, 17, 17, 17, 1968070128344782066, 1, 2039, 1760904948559201118, 17, 1, 17, 2256301671671439494, 1166429858327779194, 810646028830856874, 828659903002278090, 18012905925838978, 17, 1071855245145453930, 17, 261208148580427490, 1634804030868329914, 1427639049321591758, 2039, 2039, 1859984338582901938, 1787927577735131606, 2039, 1274518374337183950, 0, 17, 17, 17, 17, 17, 17, 17, 9, 17, 1877997452218714090, 17, 1814946756234684746, 17, 17, 17, 17, 17, 999796147399895618, 1211464895901870866, 774616002194000874, 17, 17, 9, 9, 1679839128919746834, 2039, 1607781302551333426, 1134903644512046126, 17, 2043, 17, 2043, 0, 17, 324257172427483434, 837666439134948210, 836387775018580770, 17, 17, 9, 9, 2039, 1364588188302177450, 1571752547262867818, 1651213465584294090, 17, 2273551323376161318, 2022113174763792410, 2299134407744206706, 342271159646620394, 8003191424125682, 8714540819131766, 223318430880996542, 567451724635687458, 241940691816180210, 9, 9, 2039, 2039, 387306441719852182, 979377612943858402, 2039, 936612378814017726, 1246756146210785906, 1785152952717539602, 3120993954401829550, 1887006544958317470, 0, 17, 17, 9, 9, 17, 17, 17, 9, 17, 17, 9, 17, 17, 9, 9, 17, 17, 9, 9, 17, 17, 9, 9, 0, 9, 9, 9, 17, 17, 9, 9, 9, 9, 9, 9, 9, 1859985392759440730, 2262887284735902938, 9, 9, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix837
  | decide +kernel

theorem ok_root_2_9_2_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_2.r.v).add T4_9.l.v).add T5_2.l.v) T1_8.l T2_3.r T3_2.r T4_9.l T5_2.l suffix837 = some suffix837 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_2.r.v).add T4_9.l.v).add T5_2.l.v) T1_8.l T2_3.r T3_2.r T4_9.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix837
  | decide +kernel

theorem ok_root_2_9_2_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_2.r.v).add T4_9.l.v).add T5_2.r.v) T1_8.l T2_3.r T3_2.r T4_9.l T5_2.r suffix837 = some suffix837 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_2.r.v).add T4_9.l.v).add T5_2.r.v) T1_8.l T2_3.r T3_2.r T4_9.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix837
  | decide +kernel

theorem ok_root_2_9_2_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_2.r.v).add T4_9.r.v).add T5_2.l.v) T1_8.l T2_3.r T3_2.r T4_9.r T5_2.l suffix837 = some suffix838 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_2.r.v).add T4_9.r.v).add T5_2.l.v) T1_8.l T2_3.r T3_2.r T4_9.r T5_2.l ([2886805308776253106] ++ tail) = some tail from by
      intro tail
      rfl) suffix838
  | decide +kernel

theorem ok_root_2_9_2_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_2.r.v).add T4_9.r.v).add T5_2.r.v) T1_8.l T2_3.r T3_2.r T4_9.r T5_2.r suffix838 = some suffix839 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_2.r.v).add T4_9.r.v).add T5_2.r.v) T1_8.l T2_3.r T3_2.r T4_9.r T5_2.r ([3201588739986723518] ++ tail) = some tail from by
      intro tail
      rfl) suffix839
  | decide +kernel

theorem ok_root_2_9_2_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_2.l.v).add T4_9.l.v).add T5_2.l.v) T1_8.r T2_3.l T3_2.l T4_9.l T5_2.l suffix839 = some suffix839 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_2.l.v).add T4_9.l.v).add T5_2.l.v) T1_8.r T2_3.l T3_2.l T4_9.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix839
  | decide +kernel


end MUB6Joint.Seed0Native.Slab08_03
