import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell07_06
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay07_06
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_7.v).add T2_6.v).add v.v) T1_7 T2_6 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix6 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([2076155827735730154, 2517050404140812634, 0, 1787203381465843842, 0, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix6
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix6 = some suffix9 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([2705937705884763922, 0, 4224363262622778414] ++ tail) = some tail from by
      intro tail
      rfl) suffix9
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix9 = some suffix12 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([4033977813722731262, 4403114180803040482, 3970944473826858674] ++ tail) = some tail from by
      intro tail
      rfl) suffix12
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix12 = some suffix25 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([3538186304846042930, 3556341028166310266, 3299794437038675946, 3889677223975721394, 3925784764807650122, 3511013313797298954, 3726992581479115490, 0, 13, 0, 0, 2462373889773430658, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix25
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix25 = some suffix82 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([3700122042016733674, 4491761437391199186, 4176930331809266878, 4455370656058862910, 3019760313988697150, 3253709999916084210, 3244438917862607802, 2299738527570046478, 2470558653911026814, 13, 800445562671460350, 449119720711638918, 1912323406459038698, 3898457607457088690, 0, 0, 368507926033665534, 2056561739728128882, 7991712079900566, 1894282619192528158, 0, 0, 2966183310418201386, 3407272189772156526, 0, 0, 2273548161092101754, 13, 2119620930377829398, 13, 2416964058464324718, 3046984221381544506, 0, 3092767886342096178, 3101695918767246654, 3474817389469354514, 4240438121447934402, 1255203797587144702, 0, 2217970474924240894, 13, 2569084669214109694, 3415514129596624582, 0, 2956254130469269358, 3906169362971627422, 9, 9, 0, 13, 0, 3519659871973501234, 3163752355882208390, 4131771187681046206, 4609056340494714122, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix82
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix82 = some suffix101 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([3985691788129184902, 3415197471207558974, 4103267449639161686, 3553345575471222174, 1, 2695501140541664422, 2974258124391320726, 755434864167276110, 1813305787274570706, 4609973383263584310, 3574470941371638946, 3146540929941833434, 1398381884369559550, 2325137485371276726, 3453084539837687066, 3038700606151534114, 0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix101
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix101 = some suffix117 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([2740505405957332998, 13, 2936354242331880886, 3601695003894195006, 9, 3674055668004487934, 2985093014796043426, 2516533918416258722, 2715492970109399046, 0, 810489229596542642, 0, 1642595602264425342, 13, 2308168996003858826, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix117
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix117 = some suffix168 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([0, 0, 13, 13, 2422945194507881750, 3054701986720006150, 3135749324972081158, 1568035210590494718, 1936555529843657722, 0, 0, 0, 3701964684584369430, 3751785433265076650, 0, 0, 0, 0, 0, 0, 0, 2039803569446941334, 2192961407638982662, 1679551264665571982, 1949793604859392006, 1238101954613457798, 9, 2282769345395626566, 1868341508553430162, 9, 2093495110233060086, 1525988935244854610, 441282003902834322, 0, 0, 1, 2048582968266502150, 1, 1643364846759309318, 1, 2534751211667836934, 2129533180086219222, 2417648911045234694, 1787198121654334102, 2363118138304733190, 0, 981063048304043378, 13, 7410388992203482, 826291781025786522, 1946887505389759306] ++ tail) = some tail from by
      intro tail
      rfl) suffix168
  | decide +kernel

noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_7.v).add T2_6.v).add T3_8.v).add v.v) T1_7 T2_6 T3_8 v L5

theorem ok_root_8_0 : run_root_8 T4_0 suffix168 = some suffix176 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_0 ([0, 1, 0, 2038147109481775262, 1308959759934291974, 7031856563292666, 6187723188136922, 1252008974860356654] ++ tail) = some tail from by
      intro tail
      rfl) suffix176
  | decide +kernel

theorem ok_root_8_1 : run_root_8 T4_1 suffix176 = some suffix178 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_1 ([2848239648636133382, 2910991203789258758] ++ tail) = some tail from by
      intro tail
      rfl) suffix178
  | decide +kernel

theorem ok_root_8_2 : run_root_8 T4_2 suffix178 = some suffix180 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_2 ([3271472143390023686, 3680657801250832390] ++ tail) = some tail from by
      intro tail
      rfl) suffix180
  | decide +kernel

theorem ok_root_8_3 : run_root_8 T4_3 suffix180 = some suffix182 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_3 ([0, 3299144145146222090] ++ tail) = some tail from by
      intro tail
      rfl) suffix182
  | decide +kernel

theorem ok_root_8_4 : run_root_8 T4_4 suffix182 = some suffix193 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_4 ([3227472823278639034, 0, 0, 4580168777539474958, 4301112358138413062, 3526326332794594698, 4239288966766034950, 3224584371706783682, 4607330041033847574, 0, 4501024463064801286] ++ tail) = some tail from by
      intro tail
      rfl) suffix193
  | decide +kernel

noncomputable def run_root_8_5 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_6.v).add T3_8.v).add T4_5.v).add v.v) T1_7 T2_6 T3_8 T4_5 v

theorem ok_root_8_5_0 : run_root_8_5 T5_0 suffix193 = some suffix193 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_5 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix193
  | decide +kernel

theorem ok_root_8_5_1 : run_root_8_5 T5_1 suffix193 = some suffix193 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_5 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix193
  | decide +kernel

theorem ok_root_8_5_2 : run_root_8_5 T5_2 suffix193 = some suffix193 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_5 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix193
  | decide +kernel

theorem ok_root_8_5_3 : run_root_8_5 T5_3 suffix193 = some suffix193 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_5 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix193
  | decide +kernel

theorem ok_root_8_5_4 : run_root_8_5 T5_4 suffix193 = some suffix193 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_5 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix193
  | decide +kernel

theorem ok_root_8_5_5 : run_root_8_5 T5_5 suffix193 = some suffix193 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_5 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix193
  | decide +kernel

theorem ok_root_8_5_6 : run_root_8_5 T5_6 suffix193 = some suffix193 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_5 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix193
  | decide +kernel

theorem ok_root_8_5_7 : run_root_8_5 T5_7 suffix193 = some suffix193 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_5 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix193
  | decide +kernel

theorem ok_root_8_5_8 : run_root_8_5 T5_8 suffix193 = some suffix194 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_5 T5_8 ([319764178847780574] ++ tail) = some tail from by
      intro tail
      rfl) suffix194
  | decide +kernel

theorem ok_root_8_5_9 : run_root_8_5 T5_9 suffix194 = some suffix207 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_5 T5_9 ([0, 2242799901356747314, 1792439929853799354, 0, 17, 2035634250222021782, 1819461631446805774, 17, 2458973169152433398, 815159253339131198, 2116699360336342070, 2323865463296306302, 1495203174508383790] ++ tail) = some tail from by
      intro tail
      rfl) suffix207
  | decide +kernel

theorem ok_root_8_5_10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_8.l.v).add T4_5.l.v).add T5_10.l.v) T1_7.l T2_6.l T3_8.l T4_5.l T5_10.l suffix208 = some suffix319 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_8.l.v).add T4_5.l.v).add T5_10.l.v) T1_7.l T2_6.l T3_8.l T4_5.l T5_10.l ([0, 17, 17, 0, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 17, 0, 1155, 1155, 183, 183, 1155, 183, 1155, 183, 183, 183, 183, 1155, 1155, 1155, 1155, 0, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 0, 1155, 1155, 1155, 1155, 287, 287, 283, 283, 1155, 1155, 1155, 1155, 1155, 183, 283, 283, 1155, 1155, 1155, 1155, 287, 287, 287, 283, 1155, 1155, 1155, 1155, 1155, 1155, 283, 17, 17, 17, 0, 1155, 1155, 1155, 183, 1155, 283, 183, 1155, 1155, 1155, 1155, 1155, 1155, 17, 3931650779492260058, 17, 0, 1155, 1155, 1155, 1155, 1155, 287, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix319
  | decide +kernel

theorem ok_root_8_5_10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_8.l.v).add T4_5.l.v).add T5_10.r.v) T1_7.l T2_6.l T3_8.l T4_5.l T5_10.r suffix319 = some suffix424 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_8.l.v).add T4_5.l.v).add T5_10.r.v) T1_7.l T2_6.l T3_8.l T4_5.l T5_10.r ([0, 4607647656428602118, 0, 1155, 1155, 1155, 4608122842919273054, 4267559522158690310, 0, 1155, 1155, 1155, 1155, 1155, 1155, 283, 283, 1155, 1155, 1155, 1155, 183, 183, 283, 283, 1155, 1155, 1155, 1155, 1155, 283, 1155, 1155, 1155, 1155, 1155, 1155, 283, 283, 0, 3409055988566261766, 1155, 1155, 1155, 1155, 1155, 3382051699763544070, 1155, 1155, 1155, 0, 4012714555587331714, 4608645244363596230, 0, 1155, 1155, 1155, 1155, 183, 183, 283, 283, 1155, 1155, 183, 183, 1155, 1155, 1155, 1155, 1155, 1155, 283, 1155, 1155, 1155, 1155, 1155, 0, 1155, 1155, 3611497391479980038, 4607928440443385130, 1155, 1155, 1155, 0, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 4610009611529126398, 0, 1155, 1155, 1155, 1155, 1155, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix424
  | decide +kernel

theorem ok_root_8_5_10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_8.l.v).add T4_5.r.v).add T5_10.l.v) T1_7.l T2_6.l T3_8.l T4_5.r T5_10.l suffix424 = some suffix614 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_8.l.v).add T4_5.r.v).add T5_10.l.v) T1_7.l T2_6.l T3_8.l T4_5.r T5_10.l ([0, 17, 0, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 17, 3634411136004021134, 1155, 1252006703628623590, 1148722149964382022, 0, 1155, 1155, 17, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 1155, 17, 1155, 1155, 1155, 17, 1155, 1155, 1155, 17, 1155, 0, 1155, 283, 1155, 283, 283, 283, 283, 283, 1155, 283, 1155, 283, 283, 283, 283, 283, 1155, 1155, 1155, 1155, 283, 283, 283, 283, 1155, 1155, 1155, 1155, 283, 283, 283, 283, 617034409361711102, 0, 5493348164919142, 447941413405981710, 283, 283, 6386314358193542, 283, 527163417974620158, 1155, 283, 283, 283, 491390076349513726, 2666686830350433406, 1155, 283, 6052183032045222, 286155037296557102, 17, 734329034908262398, 283, 283, 365429723967651838, 283, 17, 17, 0, 1155, 1155, 1155, 1155, 283, 283, 283, 283, 1155, 1155, 283, 1155, 283, 1155, 1155, 1155, 1155, 283, 283, 283, 1155, 1155, 283, 17, 1432149972072062638, 17, 4017217602822388678, 1927547024533716838, 2260814265463901414, 0, 1155, 1155, 3026426011206089990, 1155, 1155, 1155, 1155, 283, 1155, 1155, 1155, 1155, 1155, 283, 1155, 283, 1155, 1155, 2994901492213267838, 3598515662943444030, 1155, 1155, 17, 1155, 1441158703610285894, 0, 1180019358293512190, 3139191313186778530, 2130209582020575150, 2684451166707555838, 167720301025157118, 285961754817592670, 3323662577169821318, 1576265894619942646, 283, 860509538899324926, 527691345997266942, 1864497068876066598, 1900825524262088702, 824894719890771966, 267516840916271102, 17, 3319159591487352638, 1171319816027090942, 17, 0, 1155, 1155, 1155, 283, 1155, 1155, 1155, 1155, 17, 2053647669286743558] ++ tail) = some tail from by
      intro tail
      rfl) suffix614
  | decide +kernel

theorem ok_root_8_5_10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_8.l.v).add T4_5.r.v).add T5_10.r.v) T1_7.l T2_6.l T3_8.l T4_5.r T5_10.r suffix614 = some suffix836 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_8.l.v).add T4_5.r.v).add T5_10.r.v) T1_7.l T2_6.l T3_8.l T4_5.r T5_10.r ([0, 0, 1155, 3437087939220207902, 1155, 1155, 3800243014190756246, 1893729022941067890, 0, 283, 1155, 283, 1155, 283, 283, 283, 283, 283, 1155, 283, 283, 283, 283, 283, 283, 1155, 1155, 1155, 4171390370975840246, 283, 283, 283, 283, 1155, 1155, 283, 1155, 283, 283, 283, 283, 0, 2769711323052978486, 283, 2814747482593956110, 283, 4608485319425795558, 1958683848896148538, 283, 2832761486151176462, 283, 2265307383506539166, 1155, 283, 283, 3463266223786582118, 283, 2769711211358573078, 0, 5, 5, 283, 283, 283, 283, 283, 1142445621861415106, 283, 283, 283, 283, 3058935241184901814, 3419618876508338478, 283, 283, 283, 283, 3391704166396066898, 3765960198993214082, 283, 283, 283, 283, 0, 283, 283, 283, 283, 4607376720150141574, 0, 1155, 1155, 283, 1155, 283, 283, 283, 283, 1155, 1155, 283, 283, 283, 283, 1155, 1155, 1155, 1155, 283, 283, 283, 283, 283, 283, 283, 283, 0, 4608287193007736578, 283, 2886803913199661278, 283, 2093958705937642382, 1155, 283, 283, 3863954288642908166, 283, 4608832537416197918, 1155, 283, 0, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 3978041913486866950, 4454287578843621842, 0, 1155, 4608178739789915946, 4071762084767410718, 9, 283, 1155, 283, 283, 1155, 1155, 1155, 4607865752684583330, 283, 283, 283, 283, 1155, 4385067871685456614, 3909866217416747554, 9, 1155, 1155, 1155, 4607949895224760798, 0, 3710446122743652742, 9, 1155, 283, 0, 3495551634568387430, 283, 283, 845573856331561378, 9, 4026267772533980570, 283, 283, 283, 283, 3369675738078911334, 9, 9, 3850918371100056970, 4126213903484037966, 3256724313012121258, 9, 4027987516093569218, 0, 1155, 283, 283, 283, 283, 1155, 1155, 283, 283, 1155, 1155, 1155, 1155, 0, 1155, 283, 1155, 283, 0, 283, 283, 283, 283, 283, 283, 4084770862537760482, 283, 0, 283] ++ tail) = some tail from by
      intro tail
      rfl) suffix836
  | decide +kernel

theorem ok_root_8_5_10_b4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_7.l.l T2_6.l.l T3_8.r.l T4_5.l.l T5_10.l.l suffix837 = some suffix838 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_7.l.l T2_6.l.l T3_8.r.l T4_5.l.l T5_10.l.l ([2900325756650482266] ++ tail) = some tail from by
      intro tail
      rfl) suffix838
  | decide +kernel

theorem ok_root_8_5_10_b4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_7.l.l T2_6.l.l T3_8.r.l T4_5.l.l T5_10.l.r suffix838 = some suffix865 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_7.l.l T2_6.l.l T3_8.r.l T4_5.l.l T5_10.l.r ([0, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 287, 183, 183, 183, 183, 183, 183, 183, 183, 183] ++ tail) = some tail from by
      intro tail
      rfl) suffix865
  | decide +kernel

theorem ok_root_8_5_10_b4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_7.l.l T2_6.l.l T3_8.r.l T4_5.l.r T5_10.l.l suffix865 = some suffix897 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_7.l.l T2_6.l.l T3_8.r.l T4_5.l.r T5_10.l.l ([0, 1155, 287, 1155, 287, 287, 287, 287, 287, 1155, 1155, 1155, 1155, 1155, 183, 1155, 1155, 1155, 287, 1155, 287, 287, 287, 287, 287, 1155, 1155, 1155, 1155, 1155, 1155, 287] ++ tail) = some tail from by
      intro tail
      rfl) suffix897
  | decide +kernel

theorem ok_root_8_5_10_b4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_7.l.l T2_6.l.l T3_8.r.l T4_5.l.r T5_10.l.r suffix897 = some suffix930 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_7.l.l T2_6.l.l T3_8.r.l T4_5.l.r T5_10.l.r ([0, 183, 183, 283, 283, 183, 183, 283, 183, 183, 183, 283, 183, 183, 183, 183, 183, 287, 287, 283, 283, 287, 183, 283, 283, 1155, 183, 283, 283, 183, 183, 283, 183] ++ tail) = some tail from by
      intro tail
      rfl) suffix930
  | decide +kernel

theorem ok_root_8_5_10_b4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_7.l.l T2_6.l.l T3_8.r.r T4_5.l.l T5_10.l.l suffix930 = some suffix931 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_7.l.l T2_6.l.l T3_8.r.r T4_5.l.l T5_10.l.l ([2945361972113914458] ++ tail) = some tail from by
      intro tail
      rfl) suffix931
  | decide +kernel

theorem ok_root_8_5_10_b4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_7.l.l T2_6.l.l T3_8.r.r T4_5.l.l T5_10.l.r suffix931 = some suffix956 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_7.l.l T2_6.l.l T3_8.r.r T4_5.l.l T5_10.l.r ([0, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183] ++ tail) = some tail from by
      intro tail
      rfl) suffix956
  | decide +kernel

theorem ok_root_8_5_10_b4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_7.l.l T2_6.l.l T3_8.r.r T4_5.l.r T5_10.l.l suffix956 = some suffix982 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_7.l.l T2_6.l.l T3_8.r.r T4_5.l.r T5_10.l.l ([0, 287, 287, 287, 287, 287, 1291, 287, 1155, 183, 1155, 287, 183, 1155, 287, 287, 287, 287, 287, 287, 287, 287, 2540037142488292670, 287, 3089476743594425470, 287] ++ tail) = some tail from by
      intro tail
      rfl) suffix982
  | decide +kernel

theorem ok_root_8_5_10_b4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_7.l.l T2_6.l.l T3_8.r.r T4_5.l.r T5_10.l.r suffix982 = some suffix1015 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_7.l.l T2_6.l.l T3_8.r.r T4_5.l.r T5_10.l.r ([0, 183, 183, 183, 183, 183, 183, 287, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 287, 183, 287, 183, 287, 183, 183, 183, 183, 183, 183, 183, 183, 183] ++ tail) = some tail from by
      intro tail
      rfl) suffix1015
  | decide +kernel

theorem ok_root_8_5_10_b4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_7.l.l T2_6.l.r T3_8.r.l T4_5.l.l T5_10.l.l suffix1015 = some suffix1016 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_7.l.l T2_6.l.r T3_8.r.l T4_5.l.l T5_10.l.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1016
  | decide +kernel

theorem ok_root_8_5_10_b4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_7.l.l T2_6.l.r T3_8.r.l T4_5.l.l T5_10.l.r suffix1016 = some suffix1017 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_7.l.l T2_6.l.r T3_8.r.l T4_5.l.l T5_10.l.r ([3206570213706410378] ++ tail) = some tail from by
      intro tail
      rfl) suffix1017
  | decide +kernel

theorem ok_root_8_5_10_b4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_7.l.l T2_6.l.r T3_8.r.l T4_5.l.r T5_10.l.l suffix1017 = some suffix1018 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_7.l.l T2_6.l.r T3_8.r.l T4_5.l.r T5_10.l.l ([2377907530024758210] ++ tail) = some tail from by
      intro tail
      rfl) suffix1018
  | decide +kernel

theorem ok_root_8_5_10_b4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_7.l.l T2_6.l.r T3_8.r.l T4_5.l.r T5_10.l.r suffix1018 = some suffix1050 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_7.l.l T2_6.l.r T3_8.r.l T4_5.l.r T5_10.l.r ([0, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 1155, 183, 183, 183, 183, 183, 183, 183, 1155, 183, 183, 183, 183, 183, 183, 1155, 183, 183, 183, 183, 183] ++ tail) = some tail from by
      intro tail
      rfl) suffix1050
  | decide +kernel

theorem ok_root_8_5_10_b4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_7.l.l T2_6.l.r T3_8.r.r T4_5.l.l T5_10.l.l suffix1050 = some suffix1051 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_7.l.l T2_6.l.r T3_8.r.r T4_5.l.l T5_10.l.l ([2801246238644693802] ++ tail) = some tail from by
      intro tail
      rfl) suffix1051
  | decide +kernel

theorem ok_root_8_5_10_b4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_7.l.l T2_6.l.r T3_8.r.r T4_5.l.l T5_10.l.r suffix1051 = some suffix1052 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_7.l.l T2_6.l.r T3_8.r.r T4_5.l.l T5_10.l.r ([3323663950197528978] ++ tail) = some tail from by
      intro tail
      rfl) suffix1052
  | decide +kernel

theorem ok_root_8_5_10_b4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_7.l.l T2_6.l.r T3_8.r.r T4_5.l.r T5_10.l.l suffix1052 = some suffix1053 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_7.l.l T2_6.l.r T3_8.r.r T4_5.l.r T5_10.l.l ([2287835623485533222] ++ tail) = some tail from by
      intro tail
      rfl) suffix1053
  | decide +kernel

theorem ok_root_8_5_10_b4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_7.l.l T2_6.l.r T3_8.r.r T4_5.l.r T5_10.l.r suffix1053 = some suffix1086 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_7.l.l T2_6.l.r T3_8.r.r T4_5.l.r T5_10.l.r ([0, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183] ++ tail) = some tail from by
      intro tail
      rfl) suffix1086
  | decide +kernel

theorem ok_root_8_5_10_b4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_7.l.r T2_6.l.l T3_8.r.l T4_5.l.l T5_10.l.l suffix1086 = some suffix1087 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_7.l.r T2_6.l.l T3_8.r.l T4_5.l.l T5_10.l.l ([3368700534281657010] ++ tail) = some tail from by
      intro tail
      rfl) suffix1087
  | decide +kernel

theorem ok_root_8_5_10_b4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_7.l.r T2_6.l.l T3_8.r.l T4_5.l.l T5_10.l.r suffix1087 = some suffix1088 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_7.l.r T2_6.l.l T3_8.r.l T4_5.l.l T5_10.l.r ([4022048356321728634] ++ tail) = some tail from by
      intro tail
      rfl) suffix1088
  | decide +kernel

theorem ok_root_8_5_10_b4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_7.l.r T2_6.l.l T3_8.r.l T4_5.l.r T5_10.l.l suffix1088 = some suffix1089 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_7.l.r T2_6.l.l T3_8.r.l T4_5.l.r T5_10.l.l ([2810253948476120002] ++ tail) = some tail from by
      intro tail
      rfl) suffix1089
  | decide +kernel

theorem ok_root_8_5_10_b4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_7.l.r T2_6.l.l T3_8.r.l T4_5.l.r T5_10.l.r suffix1089 = some suffix1120 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_7.l.r T2_6.l.l T3_8.r.l T4_5.l.r T5_10.l.r ([0, 287, 287, 287, 287, 287, 287, 287, 283, 1155, 1155, 1155, 283, 287, 183, 287, 283, 287, 287, 287, 287, 287, 287, 287, 1155, 1155, 1155, 1155, 287, 287, 287] ++ tail) = some tail from by
      intro tail
      rfl) suffix1120
  | decide +kernel

theorem ok_root_8_5_10_b4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_7.l.r T2_6.l.l T3_8.r.r T4_5.l.l T5_10.l.l suffix1120 = some suffix1121 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_7.l.r T2_6.l.l T3_8.r.r T4_5.l.l T5_10.l.l ([3472494586604034698] ++ tail) = some tail from by
      intro tail
      rfl) suffix1121
  | decide +kernel

theorem ok_root_8_5_10_b4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_7.l.r T2_6.l.l T3_8.r.r T4_5.l.l T5_10.l.r suffix1121 = some suffix1122 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_7.l.r T2_6.l.l T3_8.r.r T4_5.l.l T5_10.l.r ([3815463100820232186] ++ tail) = some tail from by
      intro tail
      rfl) suffix1122
  | decide +kernel

theorem ok_root_8_5_10_b4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_7.l.r T2_6.l.l T3_8.r.r T4_5.l.r T5_10.l.l suffix1122 = some suffix1123 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_7.l.r T2_6.l.l T3_8.r.r T4_5.l.r T5_10.l.l ([2828268656348568590] ++ tail) = some tail from by
      intro tail
      rfl) suffix1123
  | decide +kernel

theorem ok_root_8_5_10_b4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_7.l.r T2_6.l.l T3_8.r.r T4_5.l.r T5_10.l.r suffix1123 = some suffix1156 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_7.l.r T2_6.l.l T3_8.r.r T4_5.l.r T5_10.l.r ([0, 287, 287, 287, 287, 287, 287, 287, 287, 287, 183, 287, 183, 287, 183, 287, 183, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287] ++ tail) = some tail from by
      intro tail
      rfl) suffix1156
  | decide +kernel

theorem ok_root_8_5_10_b4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_7.l.r T2_6.l.r T3_8.r.l T4_5.l.l T5_10.l.l suffix1156 = some suffix1156 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_7.l.r T2_6.l.r T3_8.r.l T4_5.l.l T5_10.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1156
  | decide +kernel

theorem ok_root_8_5_10_b4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_7.l.r T2_6.l.r T3_8.r.l T4_5.l.l T5_10.l.r suffix1156 = some suffix1157 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_7.l.r T2_6.l.r T3_8.r.l T4_5.l.l T5_10.l.r ([3580369459271367186] ++ tail) = some tail from by
      intro tail
      rfl) suffix1157
  | decide +kernel

theorem ok_root_8_5_10_b4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_7.l.r T2_6.l.r T3_8.r.l T4_5.l.r T5_10.l.l suffix1157 = some suffix1158 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_7.l.r T2_6.l.r T3_8.r.l T4_5.l.r T5_10.l.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1158
  | decide +kernel

theorem ok_root_8_5_10_b4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_7.l.r T2_6.l.r T3_8.r.l T4_5.l.r T5_10.l.r suffix1158 = some suffix1159 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_7.l.r T2_6.l.r T3_8.r.l T4_5.l.r T5_10.l.r ([3134512791185947402] ++ tail) = some tail from by
      intro tail
      rfl) suffix1159
  | decide +kernel

theorem ok_root_8_5_10_b4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_7.l.r T2_6.l.r T3_8.r.r T4_5.l.l T5_10.l.l suffix1159 = some suffix1159 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_7.l.r T2_6.l.r T3_8.r.r T4_5.l.l T5_10.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1159
  | decide +kernel

theorem ok_root_8_5_10_b4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_7.l.r T2_6.l.r T3_8.r.r T4_5.l.l T5_10.l.r suffix1159 = some suffix1160 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_7.l.r T2_6.l.r T3_8.r.r T4_5.l.l T5_10.l.r ([3733659101259897354] ++ tail) = some tail from by
      intro tail
      rfl) suffix1160
  | decide +kernel

theorem ok_root_8_5_10_b4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_7.l.r T2_6.l.r T3_8.r.r T4_5.l.r T5_10.l.l suffix1160 = some suffix1161 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_7.l.r T2_6.l.r T3_8.r.r T4_5.l.r T5_10.l.l ([2765217596089146414] ++ tail) = some tail from by
      intro tail
      rfl) suffix1161
  | decide +kernel

theorem ok_root_8_5_10_b4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_7.l.r T2_6.l.r T3_8.r.r T4_5.l.r T5_10.l.r suffix1161 = some suffix1162 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_7.l.r T2_6.l.r T3_8.r.r T4_5.l.r T5_10.l.r ([3242599388526607186] ++ tail) = some tail from by
      intro tail
      rfl) suffix1162
  | decide +kernel

theorem ok_root_8_5_10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_8.r.v).add T4_5.l.v).add T5_10.l.v) T1_7.l T2_6.l T3_8.r T4_5.l T5_10.l suffix836 = some suffix1162 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_6.l T3_8.r T4_5.l T5_10.l suffix837 = some suffix1162
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1086)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1015)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix930)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix865)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix838)
            · exact ok_root_8_5_10_b4_b0
            · exact ok_root_8_5_10_b4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix897)
            · exact ok_root_8_5_10_b4_b2
            · exact ok_root_8_5_10_b4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix956)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix931)
            · exact ok_root_8_5_10_b4_b4
            · exact ok_root_8_5_10_b4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix982)
            · exact ok_root_8_5_10_b4_b6
            · exact ok_root_8_5_10_b4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1050)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1017)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1016)
            · exact ok_root_8_5_10_b4_b8
            · exact ok_root_8_5_10_b4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1018)
            · exact ok_root_8_5_10_b4_b10
            · exact ok_root_8_5_10_b4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1052)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1051)
            · exact ok_root_8_5_10_b4_b12
            · exact ok_root_8_5_10_b4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1053)
            · exact ok_root_8_5_10_b4_b14
            · exact ok_root_8_5_10_b4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1156)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1120)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1088)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1087)
            · exact ok_root_8_5_10_b4_b16
            · exact ok_root_8_5_10_b4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1089)
            · exact ok_root_8_5_10_b4_b18
            · exact ok_root_8_5_10_b4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1122)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1121)
            · exact ok_root_8_5_10_b4_b20
            · exact ok_root_8_5_10_b4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1123)
            · exact ok_root_8_5_10_b4_b22
            · exact ok_root_8_5_10_b4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1159)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1157)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1156)
            · exact ok_root_8_5_10_b4_b24
            · exact ok_root_8_5_10_b4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1158)
            · exact ok_root_8_5_10_b4_b26
            · exact ok_root_8_5_10_b4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1160)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1159)
            · exact ok_root_8_5_10_b4_b28
            · exact ok_root_8_5_10_b4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1161)
            · exact ok_root_8_5_10_b4_b30
            · exact ok_root_8_5_10_b4_b31

theorem ok_root_8_5_10_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.r.l.v) T1_7.l.l T2_6.l.l T3_8.r.l T4_5.l.l T5_10.r.l suffix1163 = some suffix1191 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.r.l.v) T1_7.l.l T2_6.l.l T3_8.r.l T4_5.l.l T5_10.r.l ([0, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183] ++ tail) = some tail from by
      intro tail
      rfl) suffix1191
  | decide +kernel

theorem ok_root_8_5_10_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.r.r.v) T1_7.l.l T2_6.l.l T3_8.r.l T4_5.l.l T5_10.r.r suffix1191 = some suffix1192 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.r.r.v) T1_7.l.l T2_6.l.l T3_8.r.l T4_5.l.l T5_10.r.r ([4114595481816432646] ++ tail) = some tail from by
      intro tail
      rfl) suffix1192
  | decide +kernel

theorem ok_root_8_5_10_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.r.l.v) T1_7.l.l T2_6.l.l T3_8.r.l T4_5.l.r T5_10.r.l suffix1192 = some suffix1225 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.r.l.v) T1_7.l.l T2_6.l.l T3_8.r.l T4_5.l.r T5_10.r.l ([0, 183, 183, 183, 283, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 287, 283, 283, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183] ++ tail) = some tail from by
      intro tail
      rfl) suffix1225
  | decide +kernel

theorem ok_root_8_5_10_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.r.r.v) T1_7.l.l T2_6.l.l T3_8.r.l T4_5.l.r T5_10.r.r suffix1225 = some suffix1257 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.r.r.v) T1_7.l.l T2_6.l.l T3_8.r.l T4_5.l.r T5_10.r.r ([0, 1155, 3503438341848842246, 283, 3210967939489021958, 183, 1, 183, 3147864776838283270, 183, 3692457516251217926, 183, 3327982158981169158, 183, 183, 183, 183, 1155, 1155, 3638687316880416774, 183, 3899614882527010822, 283, 3593607331660701702, 183, 4286766266860158982, 283, 3908762557168271366, 183, 183, 183, 183] ++ tail) = some tail from by
      intro tail
      rfl) suffix1257
  | decide +kernel

theorem ok_root_8_5_10_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.r.l.v) T1_7.l.l T2_6.l.l T3_8.r.r T4_5.l.l T5_10.r.l suffix1257 = some suffix1287 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.r.l.v) T1_7.l.l T2_6.l.l T3_8.r.r T4_5.l.l T5_10.r.l ([0, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183] ++ tail) = some tail from by
      intro tail
      rfl) suffix1287
  | decide +kernel

theorem ok_root_8_5_10_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.r.r.v) T1_7.l.l T2_6.l.l T3_8.r.r T4_5.l.l T5_10.r.r suffix1287 = some suffix1288 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.r.r.v) T1_7.l.l T2_6.l.l T3_8.r.r T4_5.l.l T5_10.r.r ([3943573019591892998] ++ tail) = some tail from by
      intro tail
      rfl) suffix1288
  | decide +kernel

theorem ok_root_8_5_10_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.r.l.v) T1_7.l.l T2_6.l.l T3_8.r.r T4_5.l.r T5_10.r.l suffix1288 = some suffix1321 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.r.l.v) T1_7.l.l T2_6.l.l T3_8.r.r T4_5.l.r T5_10.r.l ([0, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183] ++ tail) = some tail from by
      intro tail
      rfl) suffix1321
  | decide +kernel

theorem ok_root_8_5_10_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.r.r.v) T1_7.l.l T2_6.l.l T3_8.r.r T4_5.l.r T5_10.r.r suffix1321 = some suffix1354 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.r.r.v) T1_7.l.l T2_6.l.l T3_8.r.r T4_5.l.r T5_10.r.r ([0, 183, 183, 183, 3093777600962150406, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 1, 183, 287, 183, 183, 183, 287, 183, 183, 183, 183, 183, 183, 183, 183] ++ tail) = some tail from by
      intro tail
      rfl) suffix1354
  | decide +kernel

theorem ok_root_8_5_10_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.r.l.v) T1_7.l.l T2_6.l.r T3_8.r.l T4_5.l.l T5_10.r.l suffix1354 = some suffix1378 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.r.l.v) T1_7.l.l T2_6.l.r T3_8.r.l T4_5.l.l T5_10.r.l ([0, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183] ++ tail) = some tail from by
      intro tail
      rfl) suffix1378
  | decide +kernel

theorem ok_root_8_5_10_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.r.r.v) T1_7.l.l T2_6.l.r T3_8.r.l T4_5.l.l T5_10.r.r suffix1378 = some suffix1379 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.r.r.v) T1_7.l.l T2_6.l.r T3_8.r.l T4_5.l.l T5_10.r.r ([4608979607567294798] ++ tail) = some tail from by
      intro tail
      rfl) suffix1379
  | decide +kernel

theorem ok_root_8_5_10_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.r.l.v) T1_7.l.l T2_6.l.r T3_8.r.l T4_5.l.r T5_10.r.l suffix1379 = some suffix1412 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.r.l.v) T1_7.l.l T2_6.l.r T3_8.r.l T4_5.l.r T5_10.r.l ([0, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183] ++ tail) = some tail from by
      intro tail
      rfl) suffix1412
  | decide +kernel

theorem ok_root_8_5_10_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.r.r.v) T1_7.l.l T2_6.l.r T3_8.r.l T4_5.l.r T5_10.r.r suffix1412 = some suffix1443 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.r.r.v) T1_7.l.l T2_6.l.r T3_8.r.l T4_5.l.r T5_10.r.r ([0, 183, 183, 183, 3530441480221564934, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 4394817082820575238, 183, 183, 183, 183, 183, 183, 4608753974770947554, 183, 183, 183, 183] ++ tail) = some tail from by
      intro tail
      rfl) suffix1443
  | decide +kernel

theorem ok_root_8_5_10_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.r.l.v) T1_7.l.l T2_6.l.r T3_8.r.r T4_5.l.l T5_10.r.l suffix1443 = some suffix1444 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.r.l.v) T1_7.l.l T2_6.l.r T3_8.r.r T4_5.l.l T5_10.r.l ([4607497896811266346] ++ tail) = some tail from by
      intro tail
      rfl) suffix1444
  | decide +kernel

theorem ok_root_8_5_10_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.r.r.v) T1_7.l.l T2_6.l.r T3_8.r.r T4_5.l.l T5_10.r.r suffix1444 = some suffix1445 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.r.r.v) T1_7.l.l T2_6.l.r T3_8.r.r T4_5.l.l T5_10.r.r ([4609287522454679734] ++ tail) = some tail from by
      intro tail
      rfl) suffix1445
  | decide +kernel

theorem ok_root_8_5_10_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.r.l.v) T1_7.l.l T2_6.l.r T3_8.r.r T4_5.l.r T5_10.r.l suffix1445 = some suffix1478 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.r.l.v) T1_7.l.l T2_6.l.r T3_8.r.r T4_5.l.r T5_10.r.l ([0, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183] ++ tail) = some tail from by
      intro tail
      rfl) suffix1478
  | decide +kernel

theorem ok_root_8_5_10_b5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.r.r.v) T1_7.l.l T2_6.l.r T3_8.r.r T4_5.l.r T5_10.r.r suffix1478 = some suffix1511 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.r.r.v) T1_7.l.l T2_6.l.r T3_8.r.r T4_5.l.r T5_10.r.r ([0, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183] ++ tail) = some tail from by
      intro tail
      rfl) suffix1511
  | decide +kernel

theorem ok_root_8_5_10_b5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.r.l.v) T1_7.l.r T2_6.l.l T3_8.r.l T4_5.l.l T5_10.r.l suffix1511 = some suffix1512 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.r.l.v) T1_7.l.r T2_6.l.l T3_8.r.l T4_5.l.l T5_10.r.l ([4563531572925437122] ++ tail) = some tail from by
      intro tail
      rfl) suffix1512
  | decide +kernel

theorem ok_root_8_5_10_b5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.r.r.v) T1_7.l.r T2_6.l.l T3_8.r.l T4_5.l.l T5_10.r.r suffix1512 = some suffix1513 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.r.r.v) T1_7.l.r T2_6.l.l T3_8.r.l T4_5.l.l T5_10.r.r ([4609772315478651302] ++ tail) = some tail from by
      intro tail
      rfl) suffix1513
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay07_06
