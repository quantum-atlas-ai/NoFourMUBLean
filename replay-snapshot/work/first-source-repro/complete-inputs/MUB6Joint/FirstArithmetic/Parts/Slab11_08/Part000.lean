import MUB6Joint.FirstArithmetic.Parts.Slab11_08.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab11_08
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_11.v).add T2_8.v).add v.v) T1_11 T2_8 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix26 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([6915819806280410, 0, 0, 13, 13, 3317754351940234162, 3164491227595148114, 3146476829043755866, 13, 13, 13, 0, 0, 0, 2542484306319305594, 0, 0, 0, 0, 2125731713113834986, 2495000588080408474, 9, 1361345727630895130, 0, 2107849298948106794, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix26
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix26 = some suffix39 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([0, 0, 935345751795911950, 0, 0, 13, 0, 13, 0, 0, 3324382305751001378, 2972381779021097394, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix39
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix39 = some suffix46 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([2415943711976758010, 0, 0, 0, 0, 0, 2756210171904653786] ++ tail) = some tail from by
      intro tail
      rfl) suffix46
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix46 = some suffix56 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([0, 5, 3916619080332709894, 2865917557875929710, 3056608552055447558, 2460031074365863822, 4598786554364507882, 4428586553185588222, 3571361471972751746, 3490402634500356586] ++ tail) = some tail from by
      intro tail
      rfl) suffix56
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix56 = some suffix64 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([3898190940022277078, 4608714194185262186, 0, 5, 21, 4078405998202486790, 5, 3672844055378653862] ++ tail) = some tail from by
      intro tail
      rfl) suffix64
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix64 = some suffix68 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([4609942391064207926, 1551927171499423502, 5, 3001607327343179154] ++ tail) = some tail from by
      intro tail
      rfl) suffix68
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix68 = some suffix71 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix71
  | decide +kernel

noncomputable def run_root_7 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_11.v).add T2_8.v).add T3_7.v).add v.v) T1_11 T2_8 T3_7 v L5

theorem ok_root_7_0 : run_root_7 T4_0 suffix71 = some suffix71 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix71
  | decide +kernel

theorem ok_root_7_1 : run_root_7 T4_1 suffix71 = some suffix71 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix71
  | decide +kernel

theorem ok_root_7_2 : run_root_7 T4_2 suffix71 = some suffix71 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix71
  | decide +kernel

theorem ok_root_7_3 : run_root_7 T4_3 suffix71 = some suffix71 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix71
  | decide +kernel

theorem ok_root_7_4 : run_root_7 T4_4 suffix71 = some suffix71 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix71
  | decide +kernel

theorem ok_root_7_5 : run_root_7 T4_5 suffix71 = some suffix71 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix71
  | decide +kernel

theorem ok_root_7_6 : run_root_7 T4_6 suffix71 = some suffix71 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix71
  | decide +kernel

theorem ok_root_7_7 : run_root_7 T4_7 suffix71 = some suffix72 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_7 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix72
  | decide +kernel

theorem ok_root_7_8 : run_root_7 T4_8 suffix72 = some suffix283 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_8 ([0, 4320130726136949130, 4337903232138742218, 0, 4437061589214226394, 4607688880603661570, 4265704901296514682, 4607556372952936934, 4383339450846095402, 0, 4300943488606364962, 4354986443784332674, 3958669607831647498, 4003705913460384662, 4373000554363569626, 4336972242742846618, 13, 4003705595876111278, 4472079316878706250, 4445058303338824922, 21, 4607346125075776518, 4607407345288324250, 21, 13, 4508125827115135118, 4607635554223162714, 4607662595504751438, 3832568728599867982, 4139824013615098002, 4526122641205863874, 3940997128104022814, 3807397667737553082, 0, 13, 3949662400079385674, 13, 4264914335097038186, 13, 3922640360210470018, 13, 4354985846868166098, 13, 3841575815673640194, 13, 4147820555685410354, 13, 13, 13, 4192855968099522250, 4363993140898099654, 13, 4607389873369871302, 13, 4337129177334067758, 13, 4607679517584028794, 4255906423264563942, 13, 4607310338985465034, 13, 13, 13, 4184596127258203682, 0, 13, 4607811716408837258, 13, 0, 4608032074160054902, 4455414637263701114, 4608599155855237502, 13, 0, 4140030722510967110, 13, 4410633727645795206, 13, 13, 3942444083908253098, 0, 4608757751976125102, 4607205855865037054, 3216490738430111750, 0, 4048741952843280942, 4327965180977439686, 3985691206258684446, 4418036830279648246, 4607426196662108438, 3859590613749256990, 1, 4147821049686181042, 4345979974665822782, 3697460610938090326, 3643664423575441454, 0, 3733489798094320850, 3877605372826039150, 3850583465601922378, 4003706282517029894, 3481287991613511042, 9, 3634410451840849434, 3796540588374475930, 3661431993523467658, 3778525940396864586, 3778525648133600770, 3913634040748479706, 13, 3481288142004385026, 3544338179994982130, 3670439463633192370, 3949662468530754510, 4138814108289208798, 4102784941605295186, 4309951031383409294, 3697460576200971370, 3877605115614638630, 3904626244791309594, 4129806874942661366, 3868597421738734762, 4030727425032155894, 4021719886202393914, 4201864348113793958, 13, 3733489545094083470, 3796539509977937458, 3976684075077465186, 0, 4111793069037969758, 4264915610827670046, 4102786153677980214, 3994699203697672814, 4193060601983328262, 4147821745479009070, 4562153701722079326, 3670439953745830590, 9, 3922641764613383086, 4337132518950084622, 1, 4607259662896070670, 3869047376189014022, 4364241325707419654, 4336972792591462462, 4544138564185424166, 4337651062084272134, 4021720690497413126, 3518475223024181254, 4373001753212657942, 3968743230452047878, 4607540064190054742, 4022397126304845830, 4607856229902614982, 4203276490950852614, 4202066233752481798, 4607390255521419830, 1, 4058091044925747206, 3334072803592675334, 0, 4291935881272226366, 1, 4508108753357796062, 21, 4075762670039306950, 4211056111454138374, 4354985932592051078, 4607311486190084254, 4201863579348972390, 4454065661105959150, 4409029247863895050, 4607267401954161134, 13, 4183849241577132350, 4219877522658964730, 4544137391836213798, 1, 21, 1, 4355328774061945158, 1, 4607636043401425470, 4545008844672024582, 4337340986628764286, 1, 4607548228013749006, 4607839233514017078, 13, 4328553819005652998, 4481517206156342246, 4607891559436210470, 0, 1, 1, 4112831359991439366, 4598683222600933382, 3833414024946401286, 4355708685367353350, 3762215252135526406, 1, 1, 4167300813244833798, 3789473296863289350, 0, 4455934414352433158, 3708107971817377798, 4609047335311470758, 1, 2975087504922673158] ++ tail) = some tail from by
      intro tail
      rfl) suffix283
  | decide +kernel

noncomputable def run_root_7_9 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_11.v).add T2_8.v).add T3_7.v).add T4_9.v).add v.v) T1_11 T2_8 T3_7 T4_9 v

theorem ok_root_7_9_0 : run_root_7_9 T5_0 suffix283 = some suffix300 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_9 T5_0 ([0, 3619002946867554714, 0, 13, 13, 13, 13, 13, 4114398905131838018, 13, 4087025463319686238, 4078194186411649794, 4609258886297758846, 0, 4356528958291495282, 4402629280901794546, 4609250686387367206] ++ tail) = some tail from by
      intro tail
      rfl) suffix300
  | decide +kernel

theorem ok_root_7_9_1 : run_root_7_9 T5_1 suffix300 = some suffix475 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_9 T5_1 ([0, 0, 21, 21, 21, 21, 21, 21, 21, 4483632502503115242, 21, 0, 13, 4608023019777173322, 4330167067620624794, 21, 13, 4608057989551720466, 4195076671102782050, 4609170565915593098, 13, 13, 13, 21, 13, 13, 13, 13, 4509607365609793538, 21, 21, 21, 4365430605016852674, 4608431771772667746, 4303400556377721362, 4609557576543570170, 13, 21, 13, 21, 13, 13, 13, 4015328510009592226, 0, 21, 21, 21, 4607935480030095066, 4607997572468417970, 4608995331434104930, 21, 21, 21, 21, 4607996399754356682, 4607865154285987458, 4609003483131554114, 4608810750936451106, 21, 21, 4608379588095878642, 4608512049316103290, 21, 21, 21, 21, 21, 21, 4608598708569990962, 4608502699038467474, 4609592640681846994, 21, 0, 21, 21, 4330941123377908666, 4610023889488755426, 21, 4177660406557780706, 21, 21, 4502350587665517458, 21, 21, 3781704278744066802, 4123969054465075874, 0, 21, 21, 4609821596588038794, 21, 21, 21, 21, 3825623172294863170, 4609026962078905754, 21, 3618906190070810906, 0, 4607793977711314914, 21, 21, 21, 13, 4607741527855490922, 4329806428050024914, 4608669575194142978, 13, 4607345849396914026, 13, 21, 13, 4607556406041307234, 13, 4608493318100216306, 21, 21, 21, 21, 13, 4608493335825630906, 4123247775299144066, 4609399427215984786, 13, 4608031789647980242, 21, 13, 4428366650574252026, 13, 4609328671572887994, 3492406086569426942, 4609708233589742858, 0, 21, 21, 4455810460534908962, 21, 21, 21, 13, 3907066197285619778, 13, 21, 21, 21, 21, 21, 0, 21, 21, 4447339823155586690, 21, 21, 21, 21, 21, 4610060570913916950, 0, 21, 21, 3951588337185106214, 0, 21, 3880079783868385298, 4564547762575910354, 21, 21, 13, 4123212590894073738, 13, 4277100237570451770, 21, 3908090941309167370, 4610086838984247334] ++ tail) = some tail from by
      intro tail
      rfl) suffix475
  | decide +kernel

theorem ok_root_7_9_2 : run_root_7_9 T5_2 suffix475 = some suffix633 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_9 T5_2 ([0, 4609285534237377986, 4609461734951270354, 21, 21, 0, 21, 21, 4607751067115775490, 4608068473914008674, 4608617619108394994, 21, 21, 21, 21, 0, 21, 21, 21, 21, 3886612056650794698, 4111792725423138106, 4418036713811765234, 4607391252144596538, 3967676858110170754, 4129806934380143954, 21, 21, 3778525343308093370, 3949662752064661106, 4228885134061480218, 4562152421498505130, 21, 21, 21, 21, 4264914206231291330, 4598181425032938350, 4607610041525348106, 21, 4282928681551459770, 21, 21, 21, 4120798631394834186, 2875, 4607424756393502842, 4607812965643380394, 0, 21, 21, 4562153710772331182, 21, 21, 21, 5, 4327966040196187226, 4607692007706505630, 4607735055493019090, 21, 21, 4607752725366702406, 21, 21, 21, 21, 21, 4607558747237737110, 4572371398793809926, 21, 5, 4608397493176510714, 4608609570163013586, 21, 21, 4608564533648999626, 4608996384154165886, 21, 21, 21, 21, 21, 21, 0, 21, 21, 21, 21, 4607469106578412682, 4607848365141811830, 21, 21, 21, 21, 21, 21, 4607319005852153330, 2875, 4608110954191611794, 21, 21, 21, 21, 21, 4608128907549406158, 21, 21, 21, 21, 21, 21, 21, 4608022838802642218, 4608388877406479102, 21, 21, 0, 21, 21, 4608390450226954262, 21, 21, 21, 21, 21, 4608280069274304862, 4221838037409771526, 21, 21, 21, 21, 21, 21, 4608952987016880238, 4033179219026542598, 21, 21, 4609320906313312346, 21, 4316822802507239522, 0, 21, 21, 21, 21, 21, 4611092461388493582, 0, 21, 21, 21, 4609856944128353426, 4610561907182936246, 21, 21, 21, 4089213213508988934, 4610393797665978450] ++ tail) = some tail from by
      intro tail
      rfl) suffix633
  | decide +kernel

theorem ok_root_7_9_3 : run_root_7_9 T5_3 suffix633 = some suffix634 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_9 T5_3 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix634
  | decide +kernel

theorem ok_root_7_9_4 : run_root_7_9 T5_4 suffix634 = some suffix634 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_9 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix634
  | decide +kernel

theorem ok_root_7_9_5 : run_root_7_9 T5_5 suffix634 = some suffix634 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_9 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix634
  | decide +kernel

theorem ok_root_7_9_6 : run_root_7_9 T5_6 suffix634 = some suffix634 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_9 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix634
  | decide +kernel

theorem ok_root_7_9_7 : run_root_7_9 T5_7 suffix634 = some suffix634 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_9 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix634
  | decide +kernel

theorem ok_root_7_9_8 : run_root_7_9 T5_8 suffix634 = some suffix634 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_9 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix634
  | decide +kernel

theorem ok_root_7_9_9 : run_root_7_9 T5_9 suffix634 = some suffix634 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_9 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix634
  | decide +kernel

theorem ok_root_7_9_10 : run_root_7_9 T5_10 suffix634 = some suffix634 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_9 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix634
  | decide +kernel

theorem ok_root_7_9_11 : run_root_7_9 T5_11 suffix634 = some suffix634 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_9 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix634
  | decide +kernel

theorem ok_root_7_9 : run_root_7 T4_9 suffix283 = some suffix634 := by
  have h12 : allH [] run_root_7_9 suffix634 = some suffix634 := rfl
  have h11 := prepend (f := run_root_7_9) ok_root_7_9_11 h12
  have h10 := prepend (f := run_root_7_9) ok_root_7_9_10 h11
  have h9 := prepend (f := run_root_7_9) ok_root_7_9_9 h10
  have h8 := prepend (f := run_root_7_9) ok_root_7_9_8 h9
  have h7 := prepend (f := run_root_7_9) ok_root_7_9_7 h8
  have h6 := prepend (f := run_root_7_9) ok_root_7_9_6 h7
  have h5 := prepend (f := run_root_7_9) ok_root_7_9_5 h6
  have h4 := prepend (f := run_root_7_9) ok_root_7_9_4 h5
  have h3 := prepend (f := run_root_7_9) ok_root_7_9_3 h4
  have h2 := prepend (f := run_root_7_9) ok_root_7_9_2 h3
  have h1 := prepend (f := run_root_7_9) ok_root_7_9_1 h2
  have h0 := prepend (f := run_root_7_9) ok_root_7_9_0 h1
  exact h0

theorem ok_root_7_10 : run_root_7 T4_10 suffix634 = some suffix638 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_10 ([0, 0, 4609339283642653838, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix638
  | decide +kernel

theorem ok_root_7_11 : run_root_7 T4_11 suffix638 = some suffix638 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix638
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix71 = some suffix638 := by
  have h12 : allH [] run_root_7 suffix638 = some suffix638 := rfl
  have h11 := prepend (f := run_root_7) ok_root_7_11 h12
  have h10 := prepend (f := run_root_7) ok_root_7_10 h11
  have h9 := prepend (f := run_root_7) ok_root_7_9 h10
  have h8 := prepend (f := run_root_7) ok_root_7_8 h9
  have h7 := prepend (f := run_root_7) ok_root_7_7 h8
  have h6 := prepend (f := run_root_7) ok_root_7_6 h7
  have h5 := prepend (f := run_root_7) ok_root_7_5 h6
  have h4 := prepend (f := run_root_7) ok_root_7_4 h5
  have h3 := prepend (f := run_root_7) ok_root_7_3 h4
  have h2 := prepend (f := run_root_7) ok_root_7_2 h3
  have h1 := prepend (f := run_root_7) ok_root_7_1 h2
  have h0 := prepend (f := run_root_7) ok_root_7_0 h1
  exact h0

noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_11.v).add T2_8.v).add T3_8.v).add v.v) T1_11 T2_8 T3_8 v L5

theorem ok_root_8_0 : run_root_8 T4_0 suffix638 = some suffix638 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix638
  | decide +kernel

theorem ok_root_8_1 : run_root_8 T4_1 suffix638 = some suffix638 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix638
  | decide +kernel

theorem ok_root_8_2 : run_root_8 T4_2 suffix638 = some suffix638 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix638
  | decide +kernel

theorem ok_root_8_3 : run_root_8 T4_3 suffix638 = some suffix638 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix638
  | decide +kernel

theorem ok_root_8_4 : run_root_8 T4_4 suffix638 = some suffix638 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix638
  | decide +kernel

theorem ok_root_8_5 : run_root_8 T4_5 suffix638 = some suffix638 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix638
  | decide +kernel

theorem ok_root_8_6 : run_root_8 T4_6 suffix638 = some suffix638 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix638
  | decide +kernel

theorem ok_root_8_7 : run_root_8 T4_7 suffix638 = some suffix639 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_7 ([1088521064162685930] ++ tail) = some tail from by
      intro tail
      rfl) suffix639
  | decide +kernel

noncomputable def run_root_8_8 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_11.v).add T2_8.v).add T3_8.v).add T4_8.v).add v.v) T1_11 T2_8 T3_8 T4_8 v

theorem ok_root_8_8_0 : run_root_8_8 T5_0 suffix639 = some suffix643 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_8 T5_0 ([0, 13, 4607846539462052322, 4580877709590579698] ++ tail) = some tail from by
      intro tail
      rfl) suffix643
  | decide +kernel

theorem ok_root_8_8_1 : run_root_8_8 T5_1 suffix643 = some suffix771 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_8 T5_1 ([0, 13, 3996073864066761858, 0, 13, 13, 13, 13, 13, 13, 13, 13, 13, 0, 13, 4607600722415346890, 13, 13, 4608145642263774226, 13, 3145131028829484570, 13, 0, 13, 13, 4094189883850745594, 13, 13, 13, 13, 13, 13, 3843004253000566378, 13, 13, 13, 13, 13, 13, 13, 13, 13, 3924482462900208542, 0, 13, 13, 13, 4517950460844033450, 13, 13, 13, 13, 13, 13, 13, 13, 4491628152135312562, 13, 13, 13, 4131630452964730458, 13, 13, 13, 13, 0, 4608361429599675278, 4248697655630202202, 13, 13, 4402075129541329686, 13, 3628221253516305874, 4609232139394097694, 4321397364056089690, 3844165336578860450, 4267934710470271510, 13, 3727837006602757370, 13, 0, 13, 13, 13, 13, 13, 13, 13, 13, 13, 0, 13, 3916451629487408762, 13, 3336318508070266642, 3226767567870535146, 13, 0, 13, 13, 13, 3708758280871888346, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 3646437961406817610, 13, 13, 13, 13, 13, 13, 13, 13, 13, 0, 13, 13, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix771
  | decide +kernel

theorem ok_root_8_8_2 : run_root_8_8 T5_2 suffix771 = some suffix927 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_8 T5_2 ([0, 4609786387918603330, 2433554248306602446, 0, 4130272127878325498, 2954920414267364546, 2550252817590321902, 0, 13, 13, 9, 13, 3098481912279836562, 13, 13, 3360148547124282554, 9, 13, 2945631886064809274, 13, 3323784738361943610, 13, 13, 1676896768708512274, 0, 2919042787210323450, 9, 2712193545873400662, 3063483422138139674, 2785356823295693342, 9, 2019662131323914762, 3460093222082052486, 4410484229585175198, 3970091679013249030, 2876366407054255778, 3081781567605420782, 2659139335284867086, 0, 13, 3333390510029017566, 13, 3815231797066129982, 9, 13, 2118716193272006338, 13, 3270084246864843566, 13, 2875, 13, 13, 13, 1893376975991695546, 13, 3653599013299712006, 13, 4239146211156312070, 13, 2397912548099318590, 13, 2650553957652104202, 13, 3734359370796888254, 13, 2875, 13, 13, 13, 2915, 0, 9, 3518950118102474758, 2991720093490593974, 2650424159025561606, 3518729571599483086, 2975009393160237062, 9, 1462106257393030794, 1534670785648530834, 1, 3537518515031867398, 2300273351454830950, 3190432673225596934, 1, 3304473684522303494, 3092384127019528198, 1822244135656981086, 1534943310627065862, 1904158095522321158, 1805326649453974302, 13, 2281794498656757898, 1391608848695367338, 0, 2947661829339402798, 2858737451466690566, 1905018260501166506, 4610643732135428726, 2956780770417627142, 0, 3555530710753181702, 4213662817039073654, 3610709705524445190, 3138195309303743842, 3181810736874992134, 2785979038842937350, 0, 13, 3708258119326937094, 13, 4194831682654339078, 13, 3055842344465014790, 13, 3592456683556806662, 13, 3924227710850510854, 13, 4608994653016444958, 13, 13, 13, 3065244911661786242, 13, 13, 1, 13, 17, 13, 17, 13, 1, 13, 4555611550290104326, 13, 17, 13, 3682686660659626638, 3417463480156733446, 13, 2615610626296325994, 2148213567853323578, 4151672350840119358, 3381847085519897690, 3566028476843058078, 17, 13, 2913244025444198034, 17, 3363992473047085062, 0, 13, 2832680609822009122, 13, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix927
  | decide +kernel

theorem ok_root_8_8_3 : run_root_8_8 T5_3 suffix927 = some suffix928 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_8 T5_3 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix928
  | decide +kernel

theorem ok_root_8_8_4 : run_root_8_8 T5_4 suffix928 = some suffix928 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_8 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix928
  | decide +kernel

theorem ok_root_8_8_5 : run_root_8_8 T5_5 suffix928 = some suffix928 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_8 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix928
  | decide +kernel

theorem ok_root_8_8_6 : run_root_8_8 T5_6 suffix928 = some suffix928 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_8 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix928
  | decide +kernel

theorem ok_root_8_8_7 : run_root_8_8 T5_7 suffix928 = some suffix928 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_8 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix928
  | decide +kernel

theorem ok_root_8_8_8 : run_root_8_8 T5_8 suffix928 = some suffix928 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_8 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix928
  | decide +kernel

theorem ok_root_8_8_9 : run_root_8_8 T5_9 suffix928 = some suffix928 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_8 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix928
  | decide +kernel

theorem ok_root_8_8_10 : run_root_8_8 T5_10 suffix928 = some suffix928 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_8 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix928
  | decide +kernel

theorem ok_root_8_8_11 : run_root_8_8 T5_11 suffix928 = some suffix928 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_8 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix928
  | decide +kernel

theorem ok_root_8_8 : run_root_8 T4_8 suffix639 = some suffix928 := by
  have h12 : allH [] run_root_8_8 suffix928 = some suffix928 := rfl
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

noncomputable def run_root_8_9 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_11.v).add T2_8.v).add T3_8.v).add T4_9.v).add v.v) T1_11 T2_8 T3_8 T4_9 v

theorem ok_root_8_9_0 : run_root_8_9 T5_0 suffix928 = some suffix967 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_9 T5_0 ([0, 0, 13, 3969975854143777786, 13, 0, 4205069031504530918, 4607276213849959470, 0, 4598399526102973410, 4293170700487313978, 4608915357076655606, 4375352596678773738, 17, 13, 4608303985997279198, 4294076697413340430, 4608457952862103970, 4609663188342975330, 17, 4608145597347211938, 4608441072402804142, 4609364112900377694, 13, 0, 4610533872190598630, 4610463477910962038, 9, 4610349686712208846, 0, 13, 17, 4445831293085027226, 4607900130255826686, 4609144176504130958, 4229552958139935910, 4608976999498620678, 0, 4610191383151075014] ++ tail) = some tail from by
      intro tail
      rfl) suffix967
  | decide +kernel

theorem ok_root_8_9_1_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_8.l.v).add T4_9.l.v).add T5_1.l.v) T1_11.l T2_8.l T3_8.l T4_9.l T5_1.l suffix968 = some suffix989 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_8.l.v).add T4_9.l.v).add T5_1.l.v) T1_11.l T2_8.l T3_8.l T4_9.l T5_1.l ([0, 13, 4536158373231274306, 3942980645237017434, 4501374222765800178, 13, 13, 13, 4536567391292622978, 4141297358222174970, 4555742873425824314, 13, 4014598435345320386, 3871195729981828126, 4168785149351762826, 13, 13, 13, 3772318848168733250, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix989
  | decide +kernel

theorem ok_root_8_9_1_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_8.l.v).add T4_9.l.v).add T5_1.r.v) T1_11.l T2_8.l T3_8.l T4_9.l T5_1.r suffix989 = some suffix1009 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_8.l.v).add T4_9.l.v).add T5_1.r.v) T1_11.l T2_8.l T3_8.l T4_9.l T5_1.r ([0, 4608216603083253746, 4609408490300332490, 4338259474291517690, 4608317672337500098, 4384315816801290890, 4609426116862851514, 4608748646221399818, 4609057093730555282, 4609848208775452922, 4438332624901707994, 5, 4158792788023879778, 4609153017434146506, 4231721194725009890, 4610147138465585394, 13, 3835694699554396418, 3709822607521848058, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1009
  | decide +kernel

theorem ok_root_8_9_1_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_8.l.v).add T4_9.r.v).add T5_1.l.v) T1_11.l T2_8.l T3_8.l T4_9.r T5_1.l suffix1009 = some suffix1018 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_8.l.v).add T4_9.r.v).add T5_1.l.v) T1_11.l T2_8.l T3_8.l T4_9.r T5_1.l ([0, 4114953059368123630, 4538326797976083566, 4385344958459837614, 4610599921710775226, 4178377287894523430, 5, 13, 3925969000660740938] ++ tail) = some tail from by
      intro tail
      rfl) suffix1018
  | decide +kernel

theorem ok_root_8_9_1_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_8.l.v).add T4_9.r.v).add T5_1.r.v) T1_11.l T2_8.l T3_8.l T4_9.r T5_1.r suffix1018 = some suffix1019 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_8.l.v).add T4_9.r.v).add T5_1.r.v) T1_11.l T2_8.l T3_8.l T4_9.r T5_1.r ([4609733825114257762] ++ tail) = some tail from by
      intro tail
      rfl) suffix1019
  | decide +kernel

theorem ok_root_8_9_1_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_8.r.v).add T4_9.l.v).add T5_1.l.v) T1_11.l T2_8.l T3_8.r T4_9.l T5_1.l suffix1019 = some suffix1020 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_8.r.v).add T4_9.l.v).add T5_1.l.v) T1_11.l T2_8.l T3_8.r T4_9.l T5_1.l ([1739916453786677246] ++ tail) = some tail from by
      intro tail
      rfl) suffix1020
  | decide +kernel

theorem ok_root_8_9_1_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_8.r.v).add T4_9.l.v).add T5_1.r.v) T1_11.l T2_8.l T3_8.r T4_9.l T5_1.r suffix1020 = some suffix1020 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_8.r.v).add T4_9.l.v).add T5_1.r.v) T1_11.l T2_8.l T3_8.r T4_9.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1020
  | decide +kernel

theorem ok_root_8_9_1_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_8.r.v).add T4_9.r.v).add T5_1.l.v) T1_11.l T2_8.l T3_8.r T4_9.r T5_1.l suffix1020 = some suffix1020 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_8.r.v).add T4_9.r.v).add T5_1.l.v) T1_11.l T2_8.l T3_8.r T4_9.r T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1020
  | decide +kernel

theorem ok_root_8_9_1_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_8.r.v).add T4_9.r.v).add T5_1.r.v) T1_11.l T2_8.l T3_8.r T4_9.r T5_1.r suffix1020 = some suffix1020 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_8.r.v).add T4_9.r.v).add T5_1.r.v) T1_11.l T2_8.l T3_8.r T4_9.r T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1020
  | decide +kernel

theorem ok_root_8_9_1_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_8.l.v).add T4_9.l.v).add T5_1.l.v) T1_11.l T2_8.r T3_8.l T4_9.l T5_1.l suffix1020 = some suffix1023 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_8.l.v).add T4_9.l.v).add T5_1.l.v) T1_11.l T2_8.r T3_8.l T4_9.l T5_1.l ([0, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1023
  | decide +kernel

theorem ok_root_8_9_1_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_8.l.v).add T4_9.l.v).add T5_1.r.v) T1_11.l T2_8.r T3_8.l T4_9.l T5_1.r suffix1023 = some suffix1046 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_8.l.v).add T4_9.l.v).add T5_1.r.v) T1_11.l T2_8.r T3_8.l T4_9.l T5_1.r ([0, 13, 4383137141020829930, 13, 4600330269299210978, 13, 13, 4095821557599439682, 13, 4077868732219541570, 13, 4276871540140780034, 13, 3236601599431780818, 13, 3467028449792293722, 13, 3654565551300446522, 13, 3844394034241677986, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1046
  | decide +kernel

theorem ok_root_8_9_1_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_8.l.v).add T4_9.r.v).add T5_1.l.v) T1_11.l T2_8.r T3_8.l T4_9.r T5_1.l suffix1046 = some suffix1047 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_8.l.v).add T4_9.r.v).add T5_1.l.v) T1_11.l T2_8.r T3_8.l T4_9.r T5_1.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1047
  | decide +kernel

theorem ok_root_8_9_1_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_8.l.v).add T4_9.r.v).add T5_1.r.v) T1_11.l T2_8.r T3_8.l T4_9.r T5_1.r suffix1047 = some suffix1051 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_8.l.v).add T4_9.r.v).add T5_1.r.v) T1_11.l T2_8.r T3_8.l T4_9.r T5_1.r ([0, 3871908212963134226, 4583894768437967810, 4088226130301135866] ++ tail) = some tail from by
      intro tail
      rfl) suffix1051
  | decide +kernel

theorem ok_root_8_9_1_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_8.r.v).add T4_9.l.v).add T5_1.l.v) T1_11.l T2_8.r T3_8.r T4_9.l T5_1.l suffix1051 = some suffix1051 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_8.r.v).add T4_9.l.v).add T5_1.l.v) T1_11.l T2_8.r T3_8.r T4_9.l T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1051
  | decide +kernel

theorem ok_root_8_9_1_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_8.r.v).add T4_9.l.v).add T5_1.r.v) T1_11.l T2_8.r T3_8.r T4_9.l T5_1.r suffix1051 = some suffix1052 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_8.r.v).add T4_9.l.v).add T5_1.r.v) T1_11.l T2_8.r T3_8.r T4_9.l T5_1.r ([1636711769668837374] ++ tail) = some tail from by
      intro tail
      rfl) suffix1052
  | decide +kernel

theorem ok_root_8_9_1_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_8.r.v).add T4_9.r.v).add T5_1.l.v) T1_11.l T2_8.r T3_8.r T4_9.r T5_1.l suffix1052 = some suffix1052 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_8.r.v).add T4_9.r.v).add T5_1.l.v) T1_11.l T2_8.r T3_8.r T4_9.r T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1052
  | decide +kernel

theorem ok_root_8_9_1_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_8.r.v).add T4_9.r.v).add T5_1.r.v) T1_11.l T2_8.r T3_8.r T4_9.r T5_1.r suffix1052 = some suffix1052 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_8.r.v).add T4_9.r.v).add T5_1.r.v) T1_11.l T2_8.r T3_8.r T4_9.r T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1052
  | decide +kernel

theorem ok_root_8_9_1_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_8.l.v).add T4_9.l.v).add T5_1.l.v) T1_11.r T2_8.l T3_8.l T4_9.l T5_1.l suffix1052 = some suffix1085 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_8.l.v).add T4_9.l.v).add T5_1.l.v) T1_11.r T2_8.l T3_8.l T4_9.l T5_1.l ([0, 4293628097550625034, 4537077564377581490, 4357707634478516890, 4601209877897013634, 4059484897543252466, 4177079865324456178, 4222590849765370778, 4367198619293162162, 13, 13, 13, 3736677078965946866, 13, 13, 13, 3556665035366894226, 4474088741641988178, 21, 4610252269325806106, 21, 4320922374022195538, 4303594070927362082, 4565093119419550498, 4529675651158718954, 13, 13, 3655818993356229226, 3710082091394541994, 13, 13, 3619733021866666730, 3629026094328891978] ++ tail) = some tail from by
      intro tail
      rfl) suffix1085
  | decide +kernel

theorem ok_root_8_9_1_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_8.l.v).add T4_9.l.v).add T5_1.r.v) T1_11.r T2_8.l T3_8.l T4_9.l T5_1.r suffix1085 = some suffix1115 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_8.l.v).add T4_9.l.v).add T5_1.r.v) T1_11.r T2_8.l T3_8.l T4_9.l T5_1.r ([0, 4609434612342949378, 4609892533333283874, 4610437426413426706, 21, 4483913978494203818, 4475668148258870794, 4466766260763367842, 3988350893180225498, 4574170688794207666, 4070158955795769674, 4611110009576028178, 3583413954826332410, 3836253250962438122, 3737182854540433986, 3990132221989099970, 21, 21, 4502495724584314522, 4611506014838207634, 4611426660191959218, 3998955545070409586, 3871925805577553738, 4322932281327363266, 21, 21, 3619860565953480826, 3845770623193192210, 3737561086230112690, 3701954888348514490] ++ tail) = some tail from by
      intro tail
      rfl) suffix1115
  | decide +kernel

theorem ok_root_8_9_1_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_8.l.v).add T4_9.r.v).add T5_1.l.v) T1_11.r T2_8.l T3_8.l T4_9.r T5_1.l suffix1115 = some suffix1135 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_8.l.v).add T4_9.r.v).add T5_1.l.v) T1_11.r T2_8.l T3_8.l T4_9.r T5_1.l ([0, 4610758104505498710, 4610899057215740666, 4611207262965611894, 4494017122476760050, 4610846014096866734, 4430851889491352570, 3764028529564093306, 3917291654584027906, 3683007716853722134, 3782315607292169130, 21, 21, 4610846374505340038, 4611286128065141602, 4611207563512454526, 4286878151243471802, 21, 3863406788239346702, 3863661875234458458] ++ tail) = some tail from by
      intro tail
      rfl) suffix1135
  | decide +kernel

theorem ok_root_8_9_1_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_8.l.v).add T4_9.r.v).add T5_1.r.v) T1_11.r T2_8.l T3_8.l T4_9.r T5_1.r suffix1135 = some suffix1136 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_8.l.v).add T4_9.r.v).add T5_1.r.v) T1_11.r T2_8.l T3_8.l T4_9.r T5_1.r ([4610102977477826946] ++ tail) = some tail from by
      intro tail
      rfl) suffix1136
  | decide +kernel

theorem ok_root_8_9_1_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_8.r.v).add T4_9.l.v).add T5_1.l.v) T1_11.r T2_8.l T3_8.r T4_9.l T5_1.l suffix1136 = some suffix1158 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_8.r.v).add T4_9.l.v).add T5_1.l.v) T1_11.r T2_8.l T3_8.r T4_9.l T5_1.l ([0, 13, 3799111748252076586, 4033527626563714246, 4115265321156459506, 13, 13, 4149829568797944386, 4087597210749167962, 4493017933413276710, 4421694813377018642, 13, 3907664331953601138, 4439036310736821566, 4232622931445816306, 13, 13, 13, 3548014077694773986, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1158
  | decide +kernel

theorem ok_root_8_9_1_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_8.r.v).add T4_9.l.v).add T5_1.r.v) T1_11.r T2_8.l T3_8.r T4_9.l T5_1.r suffix1158 = some suffix1173 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_8.r.v).add T4_9.l.v).add T5_1.r.v) T1_11.r T2_8.l T3_8.r T4_9.l T5_1.r ([0, 3935050968055806330, 5, 13, 3201887818293311946, 3408771925563571002, 5, 4196523628823124074, 4106856711300585946, 3417365708539292018, 3494744938980702410, 3593577839658326666, 3391206643017791946, 13, 3485658574460771170] ++ tail) = some tail from by
      intro tail
      rfl) suffix1173
  | decide +kernel

theorem ok_root_8_9_1_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_8.r.v).add T4_9.r.v).add T5_1.l.v) T1_11.r T2_8.l T3_8.r T4_9.r T5_1.l suffix1173 = some suffix1180 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_8.r.v).add T4_9.r.v).add T5_1.l.v) T1_11.r T2_8.l T3_8.r T4_9.r T5_1.l ([0, 4187411236071153166, 5, 4610811216170990966, 4250752176835533746, 3863415584474672302, 3827694651008924666] ++ tail) = some tail from by
      intro tail
      rfl) suffix1180
  | decide +kernel

theorem ok_root_8_9_1_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_8.r.v).add T4_9.r.v).add T5_1.r.v) T1_11.r T2_8.l T3_8.r T4_9.r T5_1.r suffix1180 = some suffix1181 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_8.r.v).add T4_9.r.v).add T5_1.r.v) T1_11.r T2_8.l T3_8.r T4_9.r T5_1.r ([4610041688176941482] ++ tail) = some tail from by
      intro tail
      rfl) suffix1181
  | decide +kernel

theorem ok_root_8_9_1_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_8.l.v).add T4_9.l.v).add T5_1.l.v) T1_11.r T2_8.r T3_8.l T4_9.l T5_1.l suffix1181 = some suffix1182 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_8.l.v).add T4_9.l.v).add T5_1.l.v) T1_11.r T2_8.r T3_8.l T4_9.l T5_1.l ([3466285179782228378] ++ tail) = some tail from by
      intro tail
      rfl) suffix1182
  | decide +kernel

theorem ok_root_8_9_1_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_8.l.v).add T4_9.l.v).add T5_1.r.v) T1_11.r T2_8.r T3_8.l T4_9.l T5_1.r suffix1182 = some suffix1215 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_8.l.v).add T4_9.l.v).add T5_1.r.v) T1_11.r T2_8.r T3_8.l T4_9.l T5_1.r ([0, 13, 3853559563607222186, 3592685036184070610, 3998409224862558538, 13, 3282125778474027290, 13, 3444906275472603762, 13, 3493218816574589138, 13, 3637936536476707354, 13, 13, 13, 13, 13, 3710205237149951778, 3485086827987921290, 21, 13, 3336591186123647114, 3318524010661808666, 3418227750787451330, 13, 3417312931436742770, 13, 3485447467466246578, 13, 13, 13, 3156755063680608858] ++ tail) = some tail from by
      intro tail
      rfl) suffix1215
  | decide +kernel

theorem ok_root_8_9_1_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_8.l.v).add T4_9.r.v).add T5_1.l.v) T1_11.r T2_8.r T3_8.l T4_9.r T5_1.l suffix1215 = some suffix1216 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_8.l.v).add T4_9.r.v).add T5_1.l.v) T1_11.r T2_8.r T3_8.l T4_9.r T5_1.l ([3601481129357281786] ++ tail) = some tail from by
      intro tail
      rfl) suffix1216
  | decide +kernel

theorem ok_root_8_9_1_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_8.l.v).add T4_9.r.v).add T5_1.r.v) T1_11.r T2_8.r T3_8.l T4_9.r T5_1.r suffix1216 = some suffix1229 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_8.l.v).add T4_9.r.v).add T5_1.r.v) T1_11.r T2_8.r T3_8.l T4_9.r T5_1.r ([0, 3746207645360933554, 4269232132377385690, 3494190784332417842, 3647911460564540282, 3854610695384771402, 3363982219089636290, 21, 21, 3476457860556466898, 3436242484069227114, 3611882576879757986, 3292127003709565706] ++ tail) = some tail from by
      intro tail
      rfl) suffix1229
  | decide +kernel

theorem ok_root_8_9_1_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_8.r.v).add T4_9.l.v).add T5_1.l.v) T1_11.r T2_8.r T3_8.r T4_9.l T5_1.l suffix1229 = some suffix1230 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_8.r.v).add T4_9.l.v).add T5_1.l.v) T1_11.r T2_8.r T3_8.r T4_9.l T5_1.l ([3646376388251707850] ++ tail) = some tail from by
      intro tail
      rfl) suffix1230
  | decide +kernel

theorem ok_root_8_9_1_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_8.r.v).add T4_9.l.v).add T5_1.r.v) T1_11.r T2_8.r T3_8.r T4_9.l T5_1.r suffix1230 = some suffix1251 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_8.r.v).add T4_9.l.v).add T5_1.r.v) T1_11.r T2_8.r T3_8.r T4_9.l T5_1.r ([0, 13, 13, 13, 2904817488183868242, 13, 13, 13, 13, 13, 3102975914478049914, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1251
  | decide +kernel

theorem ok_root_8_9_1_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_8.r.v).add T4_9.r.v).add T5_1.l.v) T1_11.r T2_8.r T3_8.r T4_9.r T5_1.l suffix1251 = some suffix1252 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_8.r.v).add T4_9.r.v).add T5_1.l.v) T1_11.r T2_8.r T3_8.r T4_9.r T5_1.l ([3961672342414395986] ++ tail) = some tail from by
      intro tail
      rfl) suffix1252
  | decide +kernel


end MUB6Joint.Seed0Native.Slab11_08
