import MUB6Joint.FirstArithmetic.Parts.Slab09_01.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab09_01
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_9.v).add T2_1.v).add v.v) T1_9 T2_1 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix15 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([0, 8862302780574958, 828323688769137814, 8651737085086942, 918448457916672954, 0, 1508094553383521282, 0, 17, 522413543700147278, 0, 17, 1930672056419249106, 2193249073274847206, 3083410719274704198] ++ tail) = some tail from by
      intro tail
      rfl) suffix15
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix15 = some suffix38 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([0, 261206141468512174, 0, 485671884904902182, 530470386658700958, 1106966323359165734, 1151795611438550374, 0, 1, 8334622528319486, 647959801206181470, 647783879295356774, 683831024313110526, 1264741843394850622, 1663581448726732798, 0, 1372454400792325494, 0, 521499341741764606, 1053029024191270910, 1426617859412828158, 1795991140841385982, 3691371761133165258] ++ tail) = some tail from by
      intro tail
      rfl) suffix38
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix38 = some suffix251 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([7215048228502630, 6907082950433306, 1570705143323576978, 0, 710878254527425790, 0, 590102581038182398, 2052529816116131234, 0, 8404879654055558, 8184977336954630, 7965762130685318, 13, 656755894136581542, 683610366125067758, 8334425052777926, 0, 21, 125454283560594662, 44503839410171078, 98432685419019742, 8475041888058910, 611667121179372742, 584742280295853254, 5, 44468654719794238, 1255514741798473086, 782610392755035382, 755703143889788302, 0, 8247202755743166, 8044978490379878, 7829985312517390, 8519108788514550, 0, 44477451155689222, 1, 8492694613880678, 1, 8255569536740870, 21, 8273273282842134, 21, 548713483762650638, 80559025000697774, 521762254667042406, 143627166471122942, 98485462454693438, 8273196358905470, 8536623715602062, 8326118836735670, 1, 1, 44451062558125886, 1, 8492702776307654, 1, 917885507653127654, 944959881841208926, 1, 584689503946935830, 98415127868698622, 557764663038152334, 269534596165586942, 0, 8106770670472990, 1, 7983354526330150, 0, 21, 8229190007098646, 21, 8273307827236070, 21, 21, 8185234884161030, 8220556510637606, 21, 21, 98379909045227054, 8026991377206918, 8466271749090942, 8123928579239630, 8044531965496502, 21, 8132655936703606, 7777045638106286, 0, 21, 7733202661437286, 21, 0, 1016850349893979678, 1034970301251268286, 1, 2027805094650208254, 7415216026836830, 0, 116412104901206014, 656553583561346614, 323028009876180990, 620691911965912798, 521248309342957566, 5, 7371862492470974, 8202448518315614, 7548075966021374, 5, 1114395966325694462, 0, 1, 96627231163895806, 0, 0, 8255594660892502, 0, 990048654388333862, 0, 548898200978791630, 8633491746479042, 1498832266274278982, 783252505856032366, 0, 7983796303679206, 7733571676916982, 0, 8580784200085430, 8326230061772318, 21, 494898986459655902, 323771452028833790, 8651110212750998, 8440674053238518, 8652084976439134, 548880746088288254, 1, 89619291722821630, 170368121492836350, 990119023190626038, 926998732092313598, 530954171221200694, 476709318404427774, 558292539491528702, 755985718116388862, 997831976755265534, 1125880107308482558, 1507798495707274998, 0, 21, 8361457601735838, 8133330497195254, 8283190286159070, 21, 21, 21, 8299927204269630, 8036615702548102, 8168934601887446, 21, 21, 8633577586347670, 8282532804218654, 8941723756244686, 8564432437153702, 8264837590158350, 7904897956031606, 8485095978535850, 8107654360935502, 0, 21, 25901901821726718, 278227166944112638, 21, 7716967114476862, 8812431520173086, 8214508523756966, 0, 1098214209619537846, 1228423582080528382, 9, 9, 1714386972221493246, 2633262462276234374, 2831192886195305966, 0, 9, 458233858482515966, 557966971991293934, 782523495990276094, 9, 1124912004568543230, 8466614118440550, 7794842586324830, 278911950689795558, 368281531399794414, 9, 9, 9, 1650527378917662310, 9, 0, 1124098787746910206, 1462001258923847678, 322045341994176510, 655602804892307454, 9, 0, 9, 9, 2326535100794563442, 2993534416531331922, 0, 998359401295425198] ++ tail) = some tail from by
      intro tail
      rfl) suffix251
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix251 = some suffix307 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([0, 9, 1848625203483997898, 5, 762466290941032402, 0, 790402188684817786, 6889937634538882, 5, 5, 5, 123412245068641994, 5, 21, 0, 0, 0, 6881047009712186, 0, 0, 7921910582098802, 5, 0, 6402081010591482, 0, 5, 7047390472535034, 0, 0, 8071972134287698, 737575851188549882, 0, 0, 21, 21, 21, 21, 8118034860828562, 7735040379087402, 0, 7948499752442578, 7232657644944226, 26280183849810410, 7532548548000450, 5, 1307498193641987050, 1965507880835717602, 6082331658783870, 2020360969756706434, 1740803979570432098, 0, 797135605450302906, 0, 0, 0, 691648589062993602] ++ tail) = some tail from by
      intro tail
      rfl) suffix307
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix307 = some suffix435 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([0, 2154527025820332910, 2136160809733059398, 2028030562874159854, 0, 0, 9, 1150989483726860862, 5, 5, 1, 1, 1695107011860598790, 5, 1, 267571787405980738, 5, 5, 861163112479322150, 0, 79167820285342430, 5, 21, 898488985011572742, 6820076673266222, 970071384207847430, 6353712339136814, 5, 573869172467593222, 6503365919240798, 21, 5, 6143297067815302, 21, 5611039420838038, 6045952011219926, 5958390353932766, 1334757459926970822, 195540140494418294, 1902386866577387526, 0, 1, 781184396809732102, 1, 933901927730745350, 1, 1, 1, 1, 159160089145328054, 1077494044524032006, 465105530356052390, 1, 95986437391028598, 1820996781118926854, 1150057125778935814, 754110029522530582, 6670456991355702, 879788529549308302, 6353840659567390, 772124270513975302, 1622785698416906246, 726718919904489478, 807695634688635946, 6459341578154934, 816368694337729526, 6213137149645678, 663703601943359494, 627314298455830534, 311895232239104990, 6256988970800322, 14728147081498630, 0, 6810799459874002, 6626081548539034, 0, 78657837783712598, 339505718659711702, 21, 871071620198752902, 447785795560555994, 1014852354876834302, 9, 6397899188314798, 1, 21, 132058806852772938, 609537394959459394, 21, 780410139095499686, 438277133104752106, 474350215531840302, 6547071924643410, 276358678522647094, 6327135231387050, 21, 6591387389264718, 6283575597982470, 21, 6432920267907822, 33164315824689742, 21, 6292216938058678, 0, 2360641755092612122, 0, 5, 5, 1086558267791470598, 5, 5, 681278432184315910, 5, 5268095073497270, 0, 312000464628789830, 5966984910230270, 122893346643628726, 6010845015536614, 5, 1363214095350186566, 205938524533368818, 0, 0, 7075102591758846, 0, 0, 8681565556303082] ++ tail) = some tail from by
      intro tail
      rfl) suffix435
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix435 = some suffix490 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([0, 1857210194097299462, 1, 0, 0, 1, 978990812473091498, 1, 9, 1379573817941104114, 9, 9, 780594925767411370, 1262123869899211590, 9, 9, 717667452948285194, 1181168924690326198, 708325993569347090, 1766601726234903890, 1253138592156301370, 1721095207704650858, 9, 889112325382980214, 771631822943060390, 159177376388072730, 888400000761660826, 1149995382040650702, 762729700062144298, 1149705153921049326, 789496202539312642, 1289193571295951002, 1360903711070144362, 708563634110472766, 240321119769642274, 987566874321200586, 0, 123253831836797258, 663193437839710810, 9, 789311647793494594, 9, 1892355382738972678, 0, 1, 636123568940155454, 9, 0, 6890671970757830, 21, 0, 1299018970410309074, 690962651970861354, 1163488945216952914, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix490
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix490 = some suffix504 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([0, 1603966514624076122, 0, 1068055811282557690, 9, 1095112357195856634, 9, 5637002445179958, 1954569844193888210, 0, 772072038125805398, 0, 555529546632273190, 6828520127991166] ++ tail) = some tail from by
      intro tail
      rfl) suffix504
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix504 = some suffix510 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([1720382968696904306, 0, 392050661664011070, 0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix510
  | decide +kernel

noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_9.v).add T2_1.v).add T3_8.v).add v.v) T1_9 T2_1 T3_8 v L5

theorem ok_root_8_0 : run_root_8 T4_0 suffix510 = some suffix510 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix510
  | decide +kernel

theorem ok_root_8_1 : run_root_8 T4_1 suffix510 = some suffix510 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix510
  | decide +kernel

theorem ok_root_8_2 : run_root_8 T4_2 suffix510 = some suffix510 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix510
  | decide +kernel

theorem ok_root_8_3 : run_root_8 T4_3 suffix510 = some suffix510 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix510
  | decide +kernel

theorem ok_root_8_4 : run_root_8 T4_4 suffix510 = some suffix510 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix510
  | decide +kernel

theorem ok_root_8_5 : run_root_8 T4_5 suffix510 = some suffix511 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_5 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix511
  | decide +kernel

noncomputable def run_root_8_6 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_9.v).add T2_1.v).add T3_8.v).add T4_6.v).add v.v) T1_9 T2_1 T3_8 T4_6 v

theorem ok_root_8_6_0 : run_root_8_6 T5_0 suffix511 = some suffix511 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_6 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix511
  | decide +kernel

theorem ok_root_8_6_1 : run_root_8_6 T5_1 suffix511 = some suffix511 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_6 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix511
  | decide +kernel

theorem ok_root_8_6_2 : run_root_8_6 T5_2 suffix511 = some suffix511 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_6 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix511
  | decide +kernel

theorem ok_root_8_6_3 : run_root_8_6 T5_3 suffix511 = some suffix511 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_6 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix511
  | decide +kernel

theorem ok_root_8_6_4 : run_root_8_6 T5_4 suffix511 = some suffix511 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_6 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix511
  | decide +kernel

theorem ok_root_8_6_5 : run_root_8_6 T5_5 suffix511 = some suffix511 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_6 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix511
  | decide +kernel

theorem ok_root_8_6_6 : run_root_8_6 T5_6 suffix511 = some suffix511 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_6 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix511
  | decide +kernel

theorem ok_root_8_6_7 : run_root_8_6 T5_7 suffix511 = some suffix512 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_6 T5_7 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix512
  | decide +kernel

theorem ok_root_8_6_8_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_8.l.v).add T4_6.l.v).add T5_8.l.v) T1_9.l T2_1.l T3_8.l T4_6.l T5_8.l suffix513 = some suffix514 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_8.l.v).add T4_6.l.v).add T5_8.l.v) T1_9.l T2_1.l T3_8.l T4_6.l T5_8.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix514
  | decide +kernel

theorem ok_root_8_6_8_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_8.l.v).add T4_6.l.v).add T5_8.r.v) T1_9.l T2_1.l T3_8.l T4_6.l T5_8.r suffix514 = some suffix517 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_8.l.v).add T4_6.l.v).add T5_8.r.v) T1_9.l T2_1.l T3_8.l T4_6.l T5_8.r ([0, 3433627336022032390, 3743218277513793542] ++ tail) = some tail from by
      intro tail
      rfl) suffix517
  | decide +kernel

theorem ok_root_8_6_8_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_8.l.v).add T4_6.r.v).add T5_8.l.v) T1_9.l T2_1.l T3_8.l T4_6.r T5_8.l suffix517 = some suffix536 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_8.l.v).add T4_6.r.v).add T5_8.l.v) T1_9.l T2_1.l T3_8.l T4_6.r T5_8.l ([0, 1, 880625249071522302, 0, 1, 1, 1, 2911703730214354950, 1, 3180996504217534470, 0, 1416192964696253318, 1759495679150113358, 1461932648402772758, 484818654544308098, 1939472539282559046, 1956352240686138254, 1795489026381422598, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix536
  | decide +kernel

theorem ok_root_8_6_8_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_8.l.v).add T4_6.r.v).add T5_8.r.v) T1_9.l T2_1.l T3_8.l T4_6.r T5_8.r suffix536 = some suffix662 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_8.l.v).add T4_6.r.v).add T5_8.r.v) T1_9.l T2_1.l T3_8.l T4_6.r T5_8.r ([0, 1919759713502691334, 1441159740028015262, 231192109525967978, 5286055648331586, 0, 1, 3509023580160425990, 2505183950526808070, 2324111977992097798, 3717257604697874438, 3914905385716744198, 2035, 2035, 1, 2622338753169244166, 1, 1, 2956563560300904454, 2947142773165113350, 1, 2882347705788739590, 2648124688000373486, 1, 4139034809105272838, 3225289230807515142, 3125505999561314694, 1, 1, 1, 3234348846463574022, 0, 3571361113737433246, 2125706595105444662, 2008612412008707538, 4229360600753557510, 4075762610328932966, 2035, 2413935279551976850, 2522525019266613254, 3806792649640615942, 2946500358188580870, 9, 2485994607535772930, 3886612915355472478, 17, 2846282156978050170, 2666137708060382842, 2774225306271142438, 4022020323882688518, 3242599371504558262, 2972382843976635302, 0, 1105022378052011122, 681116665239078298, 267792651567433754, 21, 2031, 2035, 70214810009905322, 6803380435528130, 1551160216699912646, 1253447652438368926, 357723907188369098, 1659888722764865750, 1024054343346524306, 601762711953819122, 187123683106047746, 1658186677634262210, 1423418954972583370, 600007890709604538, 1730626901634507898, 1432628464316396962, 762924727418570786, 438225749664229706, 1982722928246407790, 1802073167903793990, 951477778080310946, 2136232343745085886, 1937462631835517574, 897795222357083842, 0, 67800283433310010, 21, 21, 21, 2035, 4915472927079018, 6486308921150138, 21, 842991165944480670, 355793037092377898, 21, 21, 645250597471216190, 266107515004847362, 6609935796185178, 21, 1333073879948982082, 17, 21, 21, 1297044954097850242, 1378109038880348426, 5321625032530634, 4986901261269986, 1585275846140171338, 17, 698867180706195354, 21, 1684390239745786742, 1675347022861932042, 564040666886719458, 131026599749323098, 320731939305047046, 2587241994101030918, 2388041308613836806, 1150744470775832870, 447074621772850118, 3598384157785600006, 2918339785350223234, 1883067591764583714, 1675347125437663274, 3053448346026525230, 2144724971826569766, 1837477228131558690] ++ tail) = some tail from by
      intro tail
      rfl) suffix662
  | decide +kernel

theorem ok_root_8_6_8_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_8.r.v).add T4_6.l.v).add T5_8.l.v) T1_9.l T2_1.l T3_8.r T4_6.l T5_8.l suffix662 = some suffix667 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_8.r.v).add T4_6.l.v).add T5_8.l.v) T1_9.l T2_1.l T3_8.r T4_6.l T5_8.l ([0, 3835406390619217926, 21, 1, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix667
  | decide +kernel

theorem ok_root_8_6_8_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_8.r.v).add T4_6.l.v).add T5_8.r.v) T1_9.l T2_1.l T3_8.r T4_6.l T5_8.r suffix667 = some suffix679 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_8.r.v).add T4_6.l.v).add T5_8.r.v) T1_9.l T2_1.l T3_8.r T4_6.l T5_8.r ([0, 4168205840448536582, 4518623362270806374, 4610059272353219150, 4186157433625969970, 1, 4608538806342934598, 4607583803562701558, 21, 4608616712846820578, 21, 4608687868064318038] ++ tail) = some tail from by
      intro tail
      rfl) suffix679
  | decide +kernel

theorem ok_root_8_6_8_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_8.r.v).add T4_6.r.v).add T5_8.l.v) T1_9.l T2_1.l T3_8.r T4_6.r T5_8.l suffix679 = some suffix736 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_8.r.v).add T4_6.r.v).add T5_8.l.v) T1_9.l T2_1.l T3_8.r T4_6.r T5_8.l ([0, 3529905864365645830, 0, 1, 3934292206232821766, 3281983765589438470, 3317818808253620230, 1, 4394292077162131462, 3755727634877788166, 3926855143865380870, 3254610144244199430, 1, 3638053408537350150, 1, 1, 3546500085122408454, 1, 4447614430747369478, 3871937612475199494, 4078830215962427398, 1, 1, 3745388051062272006, 0, 1958766768462008750, 1589357249951085134, 774056183161624322, 350577080742574114, 2373395987730281454, 2193251749366682810, 738589751996856554, 2228551480846209030, 927029037715846450, 2562054407000691382, 1364282186185840162, 2344849280978977358, 2592366939990655622, 998097070199539610, 2778501064725614998, 2661240348629922326, 981072231831320666, 2569738992200245278, 2985015394361839622, 1516930219695805738, 4611235014431453518, 3125435521724061102, 3218616557140819974, 2453687498753323014, 4124389597536899078, 3066000159419667506, 4150114096632725510, 3227317312245506710, 4610122746005307974, 4016207172417312058, 4348870477860458502, 4061116116599050622] ++ tail) = some tail from by
      intro tail
      rfl) suffix736
  | decide +kernel

theorem ok_root_8_6_8_b7_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_6.r.l.v).add T5_8.r.l.v) T1_9.l.l T2_1.l.l T3_8.r.l T4_6.r.l T5_8.r.l suffix737 = some suffix770 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_6.r.l.v).add T5_8.r.l.v) T1_9.l.l T2_1.l.l T3_8.r.l T4_6.r.l T5_8.r.l ([0, 4141184663787675654, 4465038508404359174, 2031, 2035, 4610261935212167278, 4609927048198701518, 2031, 2035, 1, 4005892034666323974, 3299434811177893894, 3380182576123887622, 4213831544760946694, 4483853446034898950, 3773055440817319942, 3998085236239298566, 4275439920822419462, 4608076857494741022, 2035, 2035, 4609391701350260894, 4608995366214509038, 2283, 2283, 1, 4131219171447046150, 3483220747753299974, 2035, 4267215393759166470, 4555102275862503430, 3907227091918241798, 2303] ++ tail) = some tail from by
      intro tail
      rfl) suffix770
  | decide +kernel

theorem ok_root_8_6_8_b7_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_6.r.l.v).add T5_8.r.r.v) T1_9.l.l T2_1.l.l T3_8.r.l T4_6.r.l T5_8.r.r suffix770 = some suffix801 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_6.r.l.v).add T5_8.r.r.v) T1_9.l.l T2_1.l.l T3_8.r.l T4_6.r.l T5_8.r.r ([0, 4608642698770473278, 4040986715055023194, 2035, 3054553261386290810, 4213231808380126234, 3798627963602486786, 2287, 2287, 4266713209804619782, 2035, 3316136947795247814, 4609654524428624102, 3988659445445824918, 3780974266033873926, 4607539724770537918, 4409029007894901734, 2287, 1837667543607477798, 4608590170573841246, 4383123946857153842, 2287, 2287, 4436878568146362374, 4607390281886556398, 2299, 3697461559898907254, 4608757958109618470, 4608361618653741710, 4608679090010734606, 4607961319657071174] ++ tail) = some tail from by
      intro tail
      rfl) suffix801
  | decide +kernel

theorem ok_root_8_6_8_b7_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_6.r.r.v).add T5_8.r.l.v) T1_9.l.l T2_1.l.l T3_8.r.l T4_6.r.r T5_8.r.l suffix801 = some suffix834 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_6.r.r.v).add T5_8.r.l.v) T1_9.l.l T2_1.l.l T3_8.r.l T4_6.r.r T5_8.r.l ([0, 2031, 2031, 8004218679118202, 2031, 2031, 2031, 234186413426752130, 2031, 1958185969970769926, 2035, 512530746356315690, 2035, 2453950183491244830, 2035, 1008524135317378826, 2031, 2031, 2035, 646464455577610434, 2295, 2031, 2283, 476457967291599362, 2031, 2434147218439364758, 2035, 1159980366951777770, 2035, 2966723850471206918, 2035, 1201449547445343778, 2031] ++ tail) = some tail from by
      intro tail
      rfl) suffix834
  | decide +kernel

theorem ok_root_8_6_8_b7_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_6.r.r.v).add T5_8.r.r.v) T1_9.l.l T2_1.l.l T3_8.r.l T4_6.r.r T5_8.r.r suffix834 = some suffix867 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_6.r.r.v).add T5_8.r.r.v) T1_9.l.l T2_1.l.l T3_8.r.l T4_6.r.r T5_8.r.r ([0, 2027, 2027, 2027, 2027, 2027, 2027, 2027, 2027, 2035, 2299, 2035, 2299, 2035, 2287, 2035, 2299, 2287, 2287, 2295, 2295, 2287, 2287, 2287, 2287, 2035, 2299, 2035, 2295, 2035, 2287, 2035, 2295] ++ tail) = some tail from by
      intro tail
      rfl) suffix867
  | decide +kernel

theorem ok_root_8_6_8_b7_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_6.r.l.v).add T5_8.r.l.v) T1_9.l.l T2_1.l.l T3_8.r.r T4_6.r.l T5_8.r.l suffix867 = some suffix899 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_6.r.l.v).add T5_8.r.l.v) T1_9.l.l T2_1.l.l T3_8.r.r T4_6.r.l T5_8.r.l ([0, 4610740841119322726, 4421241816009139190, 4161322300681024406, 3989683502030919010, 21, 4178245348001662362, 4062242842381161914, 3845603498054457090, 4610697488104894574, 4610455097439940998, 3917583461006709262, 4187816279626748494, 4610793403289400110, 5, 4052804806941611170, 4610015695597920846, 4609698521004368766, 2283, 2287, 21, 21, 4611356704293360802, 4412696410995955250, 21, 4609734298446406014, 4502541591168487430, 4610262300359282966, 21, 21, 4484975209144652382, 4610846660548113230] ++ tail) = some tail from by
      intro tail
      rfl) suffix899
  | decide +kernel

theorem ok_root_8_6_8_b7_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_6.r.l.v).add T5_8.r.r.v) T1_9.l.l T2_1.l.l T3_8.r.r T4_6.r.l T5_8.r.r suffix899 = some suffix925 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_6.r.l.v).add T5_8.r.r.v) T1_9.l.l T2_1.l.l T3_8.r.r T4_6.r.l T5_8.r.r ([0, 3970486028956509634, 3511576263726032714, 3227409682467154026, 3502758180278134802, 4583169092991664838, 9, 4214546824872473518, 3691473958790669834, 4016520382160172490, 3637694645725570858, 4474282256703235306, 4041699197897213570, 2287, 2287, 4177528466228102722, 3889658729697093554, 3565021324552022170, 4609434758946620078, 4609126397584032742, 4609795390371381950, 4357109502162150634, 4609953341795230718, 4303426946053318002, 4610507349718381738, 4051524434057832082] ++ tail) = some tail from by
      intro tail
      rfl) suffix925
  | decide +kernel

theorem ok_root_8_6_8_b7_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_6.r.r.v).add T5_8.r.l.v) T1_9.l.l T2_1.l.l T3_8.r.r T4_6.r.r T5_8.r.l suffix925 = some suffix957 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_6.r.r.v).add T5_8.r.l.v) T1_9.l.l T2_1.l.l T3_8.r.r T4_6.r.r T5_8.r.l ([0, 2517509574102251402, 2445451211525396730, 1211466549169527434, 927739308931488774, 17, 2850774799956048258, 17, 1679839854089034674, 2751266210560611626, 2733295294568469986, 1670552460151756778, 1436435339202795770, 5, 2985531636973573922, 5, 2283, 2287, 1098877334989470442, 2031, 3256099628986324970, 3373192313269721458, 1887006278006667986, 1724876141757938798, 3210449169751741254, 2303, 1724508368623638314, 2031, 3309668394550170986, 3444775808080549418, 2228963465987364890, 2129919097914267946] ++ tail) = some tail from by
      intro tail
      rfl) suffix957
  | decide +kernel

theorem ok_root_8_6_8_b7_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_6.r.r.v).add T5_8.r.r.v) T1_9.l.l T2_1.l.l T3_8.r.r T4_6.r.r T5_8.r.r suffix957 = some suffix990 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_6.r.r.v).add T5_8.r.r.v) T1_9.l.l T2_1.l.l T3_8.r.r T4_6.r.r T5_8.r.r ([0, 2364218287770491610, 2300235507094235978, 576457842430221854, 378025942709293054, 2814490289367546522, 2678713797494180570, 1544731234084076814, 1400615195848212182, 2742372051242194682, 2688037657250273466, 1116784820827986570, 666529569800535286, 3066701249232508946, 3021374397899790650, 1877883777519196802, 1724874979473939494, 2287, 2287, 2287, 2287, 2287, 2287, 1526716912204693190, 1508182754277445630, 2287, 2287, 2295, 2287, 2303, 2287, 2303, 2287] ++ tail) = some tail from by
      intro tail
      rfl) suffix990
  | decide +kernel

theorem ok_root_8_6_8_b7_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_6.r.l.v).add T5_8.r.l.v) T1_9.l.l T2_1.l.r T3_8.r.l T4_6.r.l T5_8.r.l suffix990 = some suffix991 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_6.r.l.v).add T5_8.r.l.v) T1_9.l.l T2_1.l.r T3_8.r.l T4_6.r.l T5_8.r.l ([3227192576529580038] ++ tail) = some tail from by
      intro tail
      rfl) suffix991
  | decide +kernel

theorem ok_root_8_6_8_b7_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_6.r.l.v).add T5_8.r.r.v) T1_9.l.l T2_1.l.r T3_8.r.l T4_6.r.l T5_8.r.r suffix991 = some suffix992 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_6.r.l.v).add T5_8.r.r.v) T1_9.l.l T2_1.l.r T3_8.r.l T4_6.r.l T5_8.r.r ([3298352506128965750] ++ tail) = some tail from by
      intro tail
      rfl) suffix992
  | decide +kernel

theorem ok_root_8_6_8_b7_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_6.r.r.v).add T5_8.r.l.v) T1_9.l.l T2_1.l.r T3_8.r.l T4_6.r.r T5_8.r.l suffix992 = some suffix1017 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_6.r.r.v).add T5_8.r.l.v) T1_9.l.l T2_1.l.r T3_8.r.l T4_6.r.r T5_8.r.l ([0, 2489289204891455494, 2344962825036099590, 1161101869892842294, 764600384953185286, 2750862398234563030, 2705746996899090950, 1697178882781746410, 1444942024988956042, 2687174609224503302, 1570691667126653430, 2939758375996494110, 5, 2749601030484303878, 2695118047732277254, 1623991866671190878, 1389444046360069146, 3101558757109624838, 3128254762299346950, 1804940694402405134, 1534456436132828102, 2902573549557415942, 1894058311373500806, 3209337006102867974, 2191920083083727318] ++ tail) = some tail from by
      intro tail
      rfl) suffix1017
  | decide +kernel

theorem ok_root_8_6_8_b7_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_6.r.r.v).add T5_8.r.r.v) T1_9.l.l T2_1.l.r T3_8.r.l T4_6.r.r T5_8.r.r suffix1017 = some suffix1048 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_6.r.r.v).add T5_8.r.r.v) T1_9.l.l T2_1.l.r T3_8.r.l T4_6.r.r T5_8.r.r ([0, 2164457942865735806, 2001799985109271262, 178881745121498378, 7207822174312202, 2651580252802781782, 2534068246945420294, 1107119091992237682, 575614836629575658, 2623904205052022790, 1219248220354384454, 845123867335906110, 2930641002542666046, 1831952324348613730, 1606666601220805898, 2631390328427929606, 2531312565865193638, 1087227882487874826, 636190620898895442, 2035, 2299, 2035, 2299, 2893170500598685702, 2892598677612167174, 1695504103767962158, 1424742768643826414, 3272070587212132358, 3352677700619399214, 2011503462390436366, 1740838893156045422] ++ tail) = some tail from by
      intro tail
      rfl) suffix1048
  | decide +kernel

theorem ok_root_8_6_8_b7_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_6.r.l.v).add T5_8.r.l.v) T1_9.l.l T2_1.l.r T3_8.r.r T4_6.r.l T5_8.r.l suffix1048 = some suffix1049 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_6.r.l.v).add T5_8.r.l.v) T1_9.l.l T2_1.l.r T3_8.r.r T4_6.r.l T5_8.r.l ([4304203188543688862] ++ tail) = some tail from by
      intro tail
      rfl) suffix1049
  | decide +kernel

theorem ok_root_8_6_8_b7_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_6.r.l.v).add T5_8.r.r.v) T1_9.l.l T2_1.l.r T3_8.r.r T4_6.r.l T5_8.r.r suffix1049 = some suffix1050 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_6.r.l.v).add T5_8.r.r.v) T1_9.l.l T2_1.l.r T3_8.r.r T4_6.r.l T5_8.r.r ([4546692799478813294] ++ tail) = some tail from by
      intro tail
      rfl) suffix1050
  | decide +kernel

theorem ok_root_8_6_8_b7_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_6.r.r.v).add T5_8.r.l.v) T1_9.l.l T2_1.l.r T3_8.r.r T4_6.r.r T5_8.r.l suffix1050 = some suffix1063 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_6.r.r.v).add T5_8.r.l.v) T1_9.l.l T2_1.l.r T3_8.r.r T4_6.r.r T5_8.r.l ([0, 5, 2913052707042366514, 5, 3282155083747299830, 3381093246275949086, 2228489186220971258, 2102300311346484626, 5, 3417350148735374434, 5, 3425966703975076158, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1063
  | decide +kernel

theorem ok_root_8_6_8_b7_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_6.r.r.v).add T5_8.r.r.v) T1_9.l.l T2_1.l.r T3_8.r.r T4_6.r.r T5_8.r.r suffix1063 = some suffix1088 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_6.r.r.v).add T5_8.r.r.v) T1_9.l.l T2_1.l.r T3_8.r.r T4_6.r.r T5_8.r.r ([0, 2940047470144525490, 2994063577775609202, 1796300985828644730, 1589152540203686050, 5, 3210403175982962394, 5, 5, 5, 2303, 2299, 2303, 2299, 3565898052579366114, 3836025249397216674, 2417665595156731794, 2381592276800379074, 3547387697486106950, 3736265765309935982, 2426211841806963810, 2353969289624556794, 5, 3700667443769775094, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1088
  | decide +kernel

theorem ok_root_8_6_8_b7_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_6.r.l.v).add T5_8.r.l.v) T1_9.l.r T2_1.l.l T3_8.r.l T4_6.r.l T5_8.r.l suffix1088 = some suffix1115 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_6.r.l.v).add T5_8.r.l.v) T1_9.l.r T2_1.l.l T3_8.r.l T4_6.r.l T5_8.r.l ([0, 4436721147927429126, 4598181870842425550, 4012996866713096198, 3670441180307673830, 4608609364048494830, 4608173528090108470, 2283, 2283, 1, 3689546659859283974, 3886922105478643718, 1, 4608363074014158902, 4059461485743341574, 2303, 4021721478896800550, 3724484980923167350, 3404728887906931874, 21, 4607435179901997710, 4607401364735283462, 4138815257633412054, 3679448719032304166, 1, 4247755450061570054, 4517118030746845270] ++ tail) = some tail from by
      intro tail
      rfl) suffix1115
  | decide +kernel

theorem ok_root_8_6_8_b7_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_6.r.l.v).add T5_8.r.r.v) T1_9.l.r T2_1.l.l T3_8.r.l T4_6.r.l T5_8.r.r suffix1115 = some suffix1145 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_6.r.l.v).add T5_8.r.r.v) T1_9.l.r T2_1.l.l T3_8.r.l T4_6.r.l T5_8.r.r ([0, 4138814339508663166, 17, 3332670650060191058, 3116497472910120690, 4607724459354280854, 4607284148056773890, 2287, 2287, 4454066657483030694, 17, 3661433792753517142, 3377706569527522466, 4607953660652618110, 4607531018804413150, 2311, 4174842905043649502, 17, 3197562918651835938, 17, 4400022954377024578, 17, 3733490801803875826, 3472281671405254490, 17, 17, 4607224057034703342, 17, 4003707114948109150, 3688454754543932754] ++ tail) = some tail from by
      intro tail
      rfl) suffix1145
  | decide +kernel

theorem ok_root_8_6_8_b7_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_6.r.r.v).add T5_8.r.l.v) T1_9.l.r T2_1.l.l T3_8.r.l T4_6.r.r T5_8.r.l suffix1145 = some suffix1174 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_6.r.r.v).add T5_8.r.l.v) T1_9.l.r T2_1.l.l T3_8.r.l T4_6.r.r T5_8.r.l ([0, 2405828195605308562, 2269822902309590498, 1262621975460145226, 1005367040920095106, 2283, 2283, 1263325662473652506, 2283, 2748387641130131894, 2693557195419271790, 1442405321458140874, 3316553677670899790, 2283, 1740768796544050682, 2283, 2711395670873543946, 2585074463866689170, 1567674879391766794, 3171158656531039434, 3044441599614793362, 9, 1613080311077337578, 2882312306097644526, 1883093979674470082, 3432657707048698286, 3481291202398847646, 2127269123655337466, 2018588996361758450] ++ tail) = some tail from by
      intro tail
      rfl) suffix1174
  | decide +kernel

theorem ok_root_8_6_8_b7_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_6.r.r.v).add T5_8.r.r.v) T1_9.l.r T2_1.l.l T3_8.r.l T4_6.r.r T5_8.r.r suffix1174 = some suffix1207 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_6.r.r.v).add T5_8.r.r.v) T1_9.l.r T2_1.l.l T3_8.r.l T4_6.r.r T5_8.r.r ([0, 2188757224631195610, 2143720648771819802, 644322606768847658, 716080524094422046, 2287, 2287, 2295, 2295, 2549045599176434834, 2422944152564078234, 1198582021021738994, 1031332859349178722, 2295, 2299, 2295, 2295, 2485994748355352522, 17, 1495203602882820610, 17, 2819260849954650170, 2693159545319373122, 1450167683335666570, 1585274865294302178, 2720182152727680442, 17, 1765419795759609794, 17, 3143520363022886234, 2945361425544066826, 1882671767041820722, 1891519932558088546] ++ tail) = some tail from by
      intro tail
      rfl) suffix1207
  | decide +kernel

theorem ok_root_8_6_8_b7_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_6.r.l.v).add T5_8.r.l.v) T1_9.l.r T2_1.l.l T3_8.r.r T4_6.r.l T5_8.r.l suffix1207 = some suffix1240 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_6.r.l.v).add T5_8.r.l.v) T1_9.l.r T2_1.l.l T3_8.r.r T4_6.r.l T5_8.r.l ([0, 21, 4608977799336936318, 2283, 2291, 21, 21, 4610429355885216874, 2291, 21, 21, 4591650909218545670, 2291, 21, 21, 21, 4609963223931708214, 21, 21, 4608653858835964630, 2291, 21, 21, 21, 4609127576817042858, 21, 21, 21, 4608253560241758654, 21, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1240
  | decide +kernel

theorem ok_root_8_6_8_b7_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_6.r.l.v).add T5_8.r.r.v) T1_9.l.r T2_1.l.l T3_8.r.r T4_6.r.l T5_8.r.r suffix1240 = some suffix1273 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_6.r.l.v).add T5_8.r.r.v) T1_9.l.r T2_1.l.l T3_8.r.r T4_6.r.l T5_8.r.r ([0, 4608616687227946162, 4599261544233944562, 2287, 4355873650041190354, 4609319919369184690, 4221790406165489402, 4492463780283770682, 3987717574516582522, 4608713985768940222, 4608370508745327606, 2291, 4608128676337714314, 21, 4609056165855249650, 4609566845854712954, 4609161633038394842, 4607909159741899978, 4607530498404898306, 2291, 4300942993532630954, 21, 4608370018465121970, 2291, 4608189629461383266, 21, 4607671730132829210, 4607707730196161334, 4571159465649243338, 21, 21, 4608723008891159682, 4608287099943544274] ++ tail) = some tail from by
      intro tail
      rfl) suffix1273
  | decide +kernel

theorem ok_root_8_6_8_b7_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_6.r.r.v).add T5_8.r.l.v) T1_9.l.r T2_1.l.l T3_8.r.r T4_6.r.r T5_8.r.l suffix1273 = some suffix1306 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_6.r.r.v).add T5_8.r.l.v) T1_9.l.r T2_1.l.l T3_8.r.r T4_6.r.r T5_8.r.l ([0, 2283, 2283, 1444652480973761146, 2283, 4170330773104383770, 2291, 2049136567779834738, 2291, 4105993637572366342, 2283, 1985040697547806282, 2283, 3989536479834543014, 2291, 2481095324270073730, 2303, 3852235199482307890, 2283, 9, 2283, 4276944591029528242, 2291, 9, 2291, 4392702881574674438, 2283, 2389199181338674730, 2283, 4610158703604830790, 2291, 2939918166782252714, 2303] ++ tail) = some tail from by
      intro tail
      rfl) suffix1306
  | decide +kernel

theorem ok_root_8_6_8_b7_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_6.r.r.v).add T5_8.r.r.v) T1_9.l.r T2_1.l.l T3_8.r.r T4_6.r.r T5_8.r.r suffix1306 = some suffix1339 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_6.r.r.v).add T5_8.r.r.v) T1_9.l.r T2_1.l.l T3_8.r.r T4_6.r.r T5_8.r.r ([0, 2287, 2287, 2291, 2287, 2291, 2287, 2291, 2287, 2291, 2287, 2295, 2287, 2291, 2287, 2303, 2287, 2291, 2291, 2291, 2307, 2291, 2291, 2291, 2291, 2291, 2307, 2303, 2307, 2291, 2291, 2291, 2291] ++ tail) = some tail from by
      intro tail
      rfl) suffix1339
  | decide +kernel

theorem ok_root_8_6_8_b7_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_6.r.l.v).add T5_8.r.l.v) T1_9.l.r T2_1.l.r T3_8.r.l T4_6.r.l T5_8.r.l suffix1339 = some suffix1340 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_6.r.l.v).add T5_8.r.l.v) T1_9.l.r T2_1.l.r T3_8.r.l T4_6.r.l T5_8.r.l ([3780097717613436934] ++ tail) = some tail from by
      intro tail
      rfl) suffix1340
  | decide +kernel

theorem ok_root_8_6_8_b7_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_6.r.l.v).add T5_8.r.r.v) T1_9.l.r T2_1.l.r T3_8.r.l T4_6.r.l T5_8.r.r suffix1340 = some suffix1341 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_6.r.l.v).add T5_8.r.r.v) T1_9.l.r T2_1.l.r T3_8.r.l T4_6.r.l T5_8.r.r ([4120800998377898222] ++ tail) = some tail from by
      intro tail
      rfl) suffix1341
  | decide +kernel

theorem ok_root_8_6_8_b7_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_6.r.r.v).add T5_8.r.l.v) T1_9.l.r T2_1.l.r T3_8.r.l T4_6.r.r T5_8.r.l suffix1341 = some suffix1355 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_6.r.r.v).add T5_8.r.l.v) T1_9.l.r T2_1.l.r T3_8.r.l T4_6.r.r T5_8.r.l ([0, 3009956845178257414, 3027316046603206662, 1847940394732348498, 3316825824666165254, 3415342049553367046, 2173228710718600014, 2037663325169632262, 3388689578693058566, 2497241594014183782, 3233681287640883438, 3536631693452271622, 3697965319669809158, 2397089277841220698] ++ tail) = some tail from by
      intro tail
      rfl) suffix1355
  | decide +kernel

theorem ok_root_8_6_8_b7_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_6.r.r.v).add T5_8.r.r.v) T1_9.l.r T2_1.l.r T3_8.r.l T4_6.r.r T5_8.r.r suffix1355 = some suffix1385 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_6.r.r.v).add T5_8.r.r.v) T1_9.l.r T2_1.l.r T3_8.r.l T4_6.r.r T5_8.r.r ([0, 3035434866476228718, 2792239687608746910, 1676262649280783666, 1468358194767685194, 2303, 2299, 2295, 2299, 3162458790723133446, 3242696794532126726, 2126917281636876982, 1982190765255689094, 3491770932921655302, 3671189103272574982, 2406641836078617078, 2306828170807214750, 3017419986268078926, 17, 2107904525723174258, 17, 3562355515552432646, 3260613700568704138, 2315342787440371002, 2251808229726815914, 17, 3743009683110043654, 3679448805753004422, 2720983413847548582, 2702186163218858862] ++ tail) = some tail from by
      intro tail
      rfl) suffix1385
  | decide +kernel

theorem ok_root_8_6_8_b7_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_6.r.l.v).add T5_8.r.l.v) T1_9.l.r T2_1.l.r T3_8.r.r T4_6.r.l T5_8.r.l suffix1385 = some suffix1386 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_6.r.l.v).add T5_8.r.l.v) T1_9.l.r T2_1.l.r T3_8.r.r T4_6.r.l T5_8.r.l ([4609375225611583702] ++ tail) = some tail from by
      intro tail
      rfl) suffix1386
  | decide +kernel

theorem ok_root_8_6_8_b7_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_6.r.l.v).add T5_8.r.r.v) T1_9.l.r T2_1.l.r T3_8.r.r T4_6.r.l T5_8.r.r suffix1386 = some suffix1387 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_6.r.l.v).add T5_8.r.r.v) T1_9.l.r T2_1.l.r T3_8.r.r T4_6.r.l T5_8.r.r ([4608349751913705882] ++ tail) = some tail from by
      intro tail
      rfl) suffix1387
  | decide +kernel

theorem ok_root_8_6_8_b7_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_6.r.r.v).add T5_8.r.l.v) T1_9.l.r T2_1.l.r T3_8.r.r T4_6.r.r T5_8.r.l suffix1387 = some suffix1412 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_6.r.r.v).add T5_8.r.l.v) T1_9.l.r T2_1.l.r T3_8.r.r T4_6.r.r T5_8.r.l ([0, 3745423866802286598, 3970181434119237638, 2516390636270129934, 2416959652462908310, 3818004111014498870, 4070016230793155166, 2759852244684772650, 2768727330879706562, 3754061351476457478, 2840218449475539422, 5, 5, 3924653384171397126, 4194174401921843206, 2776579118946329422, 2748994571304461318, 4483970104513810438, 4609516358135820542, 3254919264498357078, 3434641088734827462, 3897376365297655814, 3154512052577095998, 4348395652867584006, 3502080339696685574] ++ tail) = some tail from by
      intro tail
      rfl) suffix1412
  | decide +kernel

theorem ok_root_8_6_8_b7_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_6.r.r.v).add T5_8.r.r.v) T1_9.l.r T2_1.l.r T3_8.r.r T4_6.r.r T5_8.r.r suffix1412 = some suffix1445 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_6.r.r.v).add T5_8.r.r.v) T1_9.l.r T2_1.l.r T3_8.r.r T4_6.r.r T5_8.r.r ([0, 2303, 2303, 2303, 2303, 2303, 2303, 2303, 2303, 3951814917518577670, 4257443613934063622, 2857837032695140862, 2911220478859285054, 4168690734188204406, 4600666330402656638, 3029518115131102338, 2902313265973434338, 2303, 2311, 2303, 2307, 2303, 2311, 2303, 2303, 4139963711904636934, 4517355500640837638, 3207886745220665790, 2873846316965708978, 4609111566808870990, 4608565736712978886, 3735774905011016222, 3599518966050985574] ++ tail) = some tail from by
      intro tail
      rfl) suffix1445
  | decide +kernel

theorem ok_root_8_6_8_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_8.r.v).add T4_6.r.v).add T5_8.r.v) T1_9.l T2_1.l T3_8.r T4_6.r T5_8.r suffix736 = some suffix1445 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_9.l T2_1.l T3_8.r T4_6.r T5_8.r suffix737 = some suffix1445
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix1088)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix990)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix867)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix801)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix770)
            · exact ok_root_8_6_8_b7_b0
            · exact ok_root_8_6_8_b7_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix834)
            · exact ok_root_8_6_8_b7_b2
            · exact ok_root_8_6_8_b7_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix925)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix899)
            · exact ok_root_8_6_8_b7_b4
            · exact ok_root_8_6_8_b7_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix957)
            · exact ok_root_8_6_8_b7_b6
            · exact ok_root_8_6_8_b7_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1048)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix992)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix991)
            · exact ok_root_8_6_8_b7_b8
            · exact ok_root_8_6_8_b7_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1017)
            · exact ok_root_8_6_8_b7_b10
            · exact ok_root_8_6_8_b7_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1050)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1049)
            · exact ok_root_8_6_8_b7_b12
            · exact ok_root_8_6_8_b7_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1063)
            · exact ok_root_8_6_8_b7_b14
            · exact ok_root_8_6_8_b7_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1339)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1207)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1145)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1115)
            · exact ok_root_8_6_8_b7_b16
            · exact ok_root_8_6_8_b7_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1174)
            · exact ok_root_8_6_8_b7_b18
            · exact ok_root_8_6_8_b7_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1273)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1240)
            · exact ok_root_8_6_8_b7_b20
            · exact ok_root_8_6_8_b7_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1306)
            · exact ok_root_8_6_8_b7_b22
            · exact ok_root_8_6_8_b7_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1385)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1341)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1340)
            · exact ok_root_8_6_8_b7_b24
            · exact ok_root_8_6_8_b7_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1355)
            · exact ok_root_8_6_8_b7_b26
            · exact ok_root_8_6_8_b7_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1387)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1386)
            · exact ok_root_8_6_8_b7_b28
            · exact ok_root_8_6_8_b7_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1412)
            · exact ok_root_8_6_8_b7_b30
            · exact ok_root_8_6_8_b7_b31

theorem ok_root_8_6_8_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_1.r.v).add T3_8.l.v).add T4_6.l.v).add T5_8.l.v) T1_9.l T2_1.r T3_8.l T4_6.l T5_8.l suffix1445 = some suffix1445 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_1.r.v).add T3_8.l.v).add T4_6.l.v).add T5_8.l.v) T1_9.l T2_1.r T3_8.l T4_6.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1445
  | decide +kernel


end MUB6Joint.Seed0Native.Slab09_01
