import KernelAtlas.X.SC175.HintParts.Cell01_03.Base

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay01_03
open NoFourMUBs.KernelAtlas
private noncomputable def d4379 : List Nat := [1697160804584921418, 2076086150094658042, 1787203381465843842, 13, 17, 17, 5, 17, 1832089843344943658, 2983502818953710606, 2668206864732236802]
noncomputable def suffix4379 : List Nat := d4379 ++ suffix4390
private noncomputable def low4379 : Nat := 0x25076001b79fac02a59e2006b873303996ce401752d2a2a0000000000000044000000000000005000000000000004400000000000001100000000000000358cd6c01a5a60882733ef56a6e0067e978d86c28400194a
noncomputable def p4379 : Nat := low4379 + (2^62)^11 * p4390
theorem ok4379 : unpackL 62 11 p4379 = suffix4379 :=
  PackedSteps.concat (w := 62) (n := 11) (m := 0)
    (lo := low4379) (hi := p4390) (front := d4379) (back := suffix4390)
    (by decide +kernel) (by decide +kernel) ok4390

private noncomputable def d4358 : List Nat := [0, 0, 8240506674514362, 99077201798666546, 0, 8056195929991450, 0, 17, 0, 2903974975234905938, 1715755957774378218, 17, 17, 990681973312522674, 1670039421873490418, 13, 3424635680228149746, 0, 2748911018177874810, 0, 2927344163964218878]
noncomputable def suffix4358 : List Nat := d4358 ++ suffix4379
private noncomputable def low4358 : Nat := 0x28a00401e4666dfe00000000000000026261801b5a64b7a0000000000000002f86c001b52089f2000000000000003572d2c0185ab09f236fe700602b426c800000000000001100000000000000457cf96f40066e4eaa133f76a8e005d48000000000000000000000000000004400000000000000000727c452297a468000000000000000057ff8c2aa3264c801d46b2791a89ba0000000000000000000000000000000
noncomputable def p4358 : Nat := low4358 + (2^62)^21 * p4379
theorem ok4358 : unpackL 62 32 p4358 = suffix4358 :=
  PackedSteps.concat (w := 62) (n := 21) (m := 11)
    (lo := low4358) (hi := p4379) (front := d4358) (back := suffix4379)
    (by decide +kernel) (by decide +kernel) ok4379

private noncomputable def d4356 : List Nat := [4346576181003642570, 3580366127029095242]
noncomputable def suffix4356 : List Nat := d4356 ++ suffix4358
private noncomputable def low4356 : Nat := 0xc6c010177da42d2bc522401e9e566ca
noncomputable def p4356 : Nat := low4356 + (2^62)^2 * p4358
theorem ok4356 : unpackL 62 34 p4356 = suffix4356 :=
  PackedSteps.concat (w := 62) (n := 2) (m := 32)
    (lo := low4356) (hi := p4358) (front := d4356) (back := suffix4358)
    (by decide +kernel) (by decide +kernel) ok4358

private noncomputable def d4354 : List Nat := [3228411132681699782, 2742390779789303814]
noncomputable def suffix4354 : List Nat := d4354 ++ suffix4356
private noncomputable def low4354 : Nat := 0x983bb789a297801accd9ed20068c1c6
noncomputable def p4354 : Nat := low4354 + (2^62)^2 * p4356
theorem ok4354 : unpackL 62 36 p4354 = suffix4354 :=
  PackedSteps.concat (w := 62) (n := 2) (m := 34)
    (lo := low4354) (hi := p4356) (front := d4354) (back := suffix4356)
    (by decide +kernel) (by decide +kernel) ok4356

private noncomputable def d4344 : List Nat := [0, 0, 1643811494262100558, 2121191866583597430, 360286278961047130, 17, 0, 2418428729717146094, 17, 3156491182814766466]
noncomputable def suffix4344 : List Nat := d4344 ++ suffix4354
private noncomputable def low4344 : Nat := 0xaf387007214e9608000000000000011863ff077158f07b800000000000000000000000000000444fffe763aeba65a75bff30e70a705d96cffdd84132524e0000000000000000000000000000000
noncomputable def p4344 : Nat := low4344 + (2^62)^10 * p4354
theorem ok4344 : unpackL 62 46 p4344 = suffix4344 :=
  PackedSteps.concat (w := 62) (n := 10) (m := 36)
    (lo := low4344) (hi := p4354) (front := d4344) (back := suffix4354)
    (by decide +kernel) (by decide +kernel) ok4354

private noncomputable def d4343 : List Nat := [0]
noncomputable def suffix4343 : List Nat := d4343 ++ suffix4344
private noncomputable def low4343 : Nat := 0x0
noncomputable def p4343 : Nat := low4343 + (2^62)^1 * p4344
theorem ok4343 : unpackL 62 47 p4343 = suffix4343 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 46)
    (lo := low4343) (hi := p4344) (front := d4343) (back := suffix4344)
    (by decide +kernel) (by decide +kernel) ok4344

private noncomputable def d4339 : List Nat := [0, 2679004069348214530, 2526180749113820314, 1805939730283484810]
noncomputable def suffix4339 : List Nat := d4339 ++ suffix4343
private noncomputable def low4339 : Nat := 0x643ff277353f5a2a30ecc01cd5c049a94b6f007454e1c08000000000000000
noncomputable def p4339 : Nat := low4339 + (2^62)^4 * p4343
theorem ok4339 : unpackL 62 51 p4339 = suffix4339 :=
  PackedSteps.concat (w := 62) (n := 4) (m := 47)
    (lo := low4339) (hi := p4343) (front := d4339) (back := suffix4343)
    (by decide +kernel) (by decide +kernel) ok4343

private noncomputable def d4338 : List Nat := [495392358756460466]
noncomputable def suffix4338 : List Nat := d4338 ++ suffix4339
private noncomputable def low4338 : Nat := 0x6dffcb9c01f27b2
noncomputable def p4338 : Nat := low4338 + (2^62)^1 * p4339
theorem ok4338 : unpackL 62 52 p4338 = suffix4338 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 51)
    (lo := low4338) (hi := p4339) (front := d4338) (back := suffix4339)
    (by decide +kernel) (by decide +kernel) ok4339

private noncomputable def d4337 : List Nat := [8406739248859386]
noncomputable def suffix4337 : List Nat := d4337 ++ suffix4338
private noncomputable def low4337 : Nat := 0x1ddde282a5c8fa
noncomputable def p4337 : Nat := low4337 + (2^62)^1 * p4338
theorem ok4337 : unpackL 62 53 p4337 = suffix4337 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 52)
    (lo := low4337) (hi := p4338) (front := d4337) (back := suffix4338)
    (by decide +kernel) (by decide +kernel) ok4338

private noncomputable def d4336 : List Nat := [8257043020286426]
noncomputable def suffix4336 : List Nat := d4336 ++ suffix4337
private noncomputable def low4336 : Nat := 0x1d55bca41e89da
noncomputable def p4336 : Nat := low4336 + (2^62)^1 * p4337
theorem ok4336 : unpackL 62 54 p4336 = suffix4336 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 53)
    (lo := low4336) (hi := p4337) (front := d4336) (back := suffix4337)
    (by decide +kernel) (by decide +kernel) ok4337

private noncomputable def d4335 : List Nat := [1859577635376866602]
noncomputable def suffix4335 : List Nat := d4335 ++ suffix4336
private noncomputable def low4335 : Nat := 0x19ce8c01c4e6252a
noncomputable def p4335 : Nat := low4335 + (2^62)^1 * p4336
theorem ok4335 : unpackL 62 55 p4335 = suffix4335 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 54)
    (lo := low4335) (hi := p4336) (front := d4335) (back := suffix4336)
    (by decide +kernel) (by decide +kernel) ok4336

private noncomputable def d4334 : List Nat := [675536291608045050]
noncomputable def suffix4334 : List Nat := d4334 ++ suffix4335
private noncomputable def low4334 : Nat := 0x95ffcad962ea5fa
noncomputable def p4334 : Nat := low4334 + (2^62)^1 * p4335
theorem ok4334 : unpackL 62 56 p4334 = suffix4334 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 55)
    (lo := low4334) (hi := p4335) (front := d4334) (back := suffix4335)
    (by decide +kernel) (by decide +kernel) ok4335

private noncomputable def d4333 : List Nat := [1886300166045050722]
noncomputable def suffix4333 : List Nat := d4333 ++ suffix4334
private noncomputable def low4333 : Nat := 0x1a2d7c01c8e02762
noncomputable def p4333 : Nat := low4333 + (2^62)^1 * p4334
theorem ok4333 : unpackL 62 57 p4333 = suffix4333 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 56)
    (lo := low4333) (hi := p4334) (front := d4333) (back := suffix4334)
    (by decide +kernel) (by decide +kernel) ok4334

private noncomputable def d4332 : List Nat := [360283760025405506]
noncomputable def suffix4332 : List Nat := d4332 ++ suffix4333
private noncomputable def low4332 : Nat := 0x4fffc2bbea80842
noncomputable def p4332 : Nat := low4332 + (2^62)^1 * p4333
theorem ok4332 : unpackL 62 58 p4332 = suffix4332 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 57)
    (lo := low4332) (hi := p4333) (front := d4332) (back := suffix4333)
    (by decide +kernel) (by decide +kernel) ok4333

private noncomputable def d4324 : List Nat := [0, 882701900738857082, 17, 17, 17, 17, 17, 17]
noncomputable def suffix4324 : List Nat := d4324 ++ suffix4332
private noncomputable def low4324 : Nat := 0x440000000000000110000000000000044000000000000011000000000000004400000000000001130fff2ced06821e8000000000000000
noncomputable def p4324 : Nat := low4324 + (2^62)^8 * p4332
theorem ok4324 : unpackL 62 66 p4324 = suffix4324 :=
  PackedSteps.concat (w := 62) (n := 8) (m := 58)
    (lo := low4324) (hi := p4332) (front := d4324) (back := suffix4332)
    (by decide +kernel) (by decide +kernel) ok4332

private noncomputable def d4311 : List Nat := [0, 17, 17, 8372249499798122, 90069280202238362, 8671444857878754, 17, 8046974727203690, 8468543676549946, 17, 8450925117631010, 17, 17]
noncomputable def suffix4311 : List Nat := d4311 ++ suffix4324
private noncomputable def low4311 : Nat := 0x11000000000000004401e061255a8ea22000000000000004401e1618799b0b3a00725ab93886ada8000000000000011007b3a8859c5e38813ffd887ba1299a0076fa10f5a029a80000000000000110000000000000044000000000000000
noncomputable def p4311 : Nat := low4311 + (2^62)^13 * p4324
theorem ok4311 : unpackL 62 79 p4311 = suffix4311 :=
  PackedSteps.concat (w := 62) (n := 13) (m := 66)
    (lo := low4311) (hi := p4324) (front := d4311) (back := suffix4324)
    (by decide +kernel) (by decide +kernel) ok4324

private noncomputable def d4308 : List Nat := [0, 783622529272625874, 693550278834940442]
noncomputable def suffix4308 : List Nat := d4308 ++ suffix4311
private noncomputable def low4308 : Nat := 0x99ffc4dd3d46a1a2b7ff2277d26eb48000000000000000
noncomputable def p4308 : Nat := low4308 + (2^62)^3 * p4311
theorem ok4308 : unpackL 62 82 p4308 = suffix4308 :=
  PackedSteps.concat (w := 62) (n := 3) (m := 79)
    (lo := low4308) (hi := p4311) (front := d4308) (back := suffix4311)
    (by decide +kernel) (by decide +kernel) ok4311

private noncomputable def d4295 : List Nat := [0, 8160877561809866, 8670235760045010, 7857636327337390, 134515974031285838, 8099519667211250, 8793347012570098, 7857867777961086, 8257489511316678, 8195624626891814, 8783988895161494, 8310067847858978, 8907206654864122]
noncomputable def suffix4295 : List Nat := d4295 ++ suffix4308
private noncomputable def low4295 : Nat := 0x1fa50ea89aaafa007617d9c8862c8801f34fdc9ce9c96007477823a64b09801d5624990efcc6006faac1a663b1f801f3d80a5122bf2007319e182762fc81dde590d0c01e4e006fa9ea1842b6b801ecd889298abd20073f91980822f28000000000000000
noncomputable def p4295 : Nat := low4295 + (2^62)^13 * p4308
theorem ok4295 : unpackL 62 95 p4295 = suffix4295 :=
  PackedSteps.concat (w := 62) (n := 13) (m := 82)
    (lo := low4295) (hi := p4308) (front := d4295) (back := suffix4308)
    (by decide +kernel) (by decide +kernel) ok4308

private noncomputable def d4278 : List Nat := [0, 17, 17, 2382021580317705102, 2543913672529560674, 2454369445140660574, 17, 1652816801523926426, 2111840787286009298, 17, 17, 2210770445243237474, 13, 17, 17, 17, 17]
noncomputable def suffix4278 : List Nat := d4278 ++ suffix4295
private noncomputable def low4278 : Nat := 0x110000000000000044000000000000011000000000000004400000000000000d7ab8f006f29f11880000000000000110000000000000045d4ec401cc5d25d25bbff07ef6861668000000000000011883eb006b4ba057a34dcc01c6624462843a9006f89b0e380000000000000110000000000000044000000000000000
noncomputable def p4278 : Nat := low4278 + (2^62)^17 * p4295
theorem ok4278 : unpackL 62 112 p4278 = suffix4278 :=
  PackedSteps.concat (w := 62) (n := 17) (m := 95)
    (lo := low4278) (hi := p4295) (front := d4278) (back := suffix4295)
    (by decide +kernel) (by decide +kernel) ok4295

private noncomputable def d4163 : List Nat := [0, 666529962642544330, 1382601192352105842, 17, 8802690988468634, 17, 17, 1328558970578309990, 0, 107, 107, 17, 17, 55, 55, 55, 55, 55, 719, 2544274783503847430, 2697387902923755638, 55, 55, 55, 55, 719, 719, 17, 17, 719, 719, 17, 17, 719, 719, 719, 17, 55, 719, 17, 17, 1652792107154272670, 2148213291971145974, 0, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 17, 17, 17, 17, 55, 17, 90069802398996434, 55, 414197214286378658, 55, 55, 55, 17, 55, 0, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 17, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 567451637677487514, 1238486772488434802, 17, 17, 17, 1152918048931697810, 1751895864117232558, 17, 162126839202002938, 909723369143412402, 17, 17]
noncomputable def suffix4163 : List Nat := d4163 ++ suffix4278
private noncomputable def low4163 : Nat := 0x110000000000000044c9ffc9595aa26b208fff6014cc4dfe8000000000000011613ff006a0bc0eb8ffffcdb69b5d4920000000000000044000000000000011000000000000004512ffd28653174721f7ff9082bebd66800000000000003700000000000000dc00000000000003700000000000000dc00000000000003700000000000000dc00000000000003700000000000000dc00000000000003700000000000000dc00000000000001100000000000000dc00000000000003700000000000000dc00000000000003700000000000000dc00000000000003700000000000000dc00000000000003700000000000000dc00000000000003700000000000000dc00000000000003700000000000000dc00000000000003700000000000000dc00000000000003700000000000000dc00000000000000000000000000000dc00000000000001100000000000000dc00000000000003700000000000000dc5bf862c007ef6a200000000000000dc13ffe0210fb57d200000000000000440000000000000370000000000000044000000000000011000000000000004400000000000001100000000000000dc00000000000003700000000000000dc00000000000003700000000000000dc00000000000003700000000000000dc00000000000003700000000000000dc00000000000003700000000000000dc00000000000003700000000000000dc00000000000003700000000000000dc0000000000000370000000000000001dcffc9b79b670f65bbf96a889ffc67800000000000001100000000000000440000000000002cf00000000000000dc0000000000000110000000000000b3c0000000000002cf0000000000000b3c00000000000001100000000000000440000000000002cf0000000000000b3c00000000000001100000000000000440000000000002cf0000000000000b3c00000000000003700000000000000dc00000000000003700000000000000de56f0c019f34d0768d3c51bde6ec40180000000000002cf00000000000000dc00000000000003700000000000000dc00000000000003700000000000000dc000000000000011000000000000004400000000000006b00000000000001ac00000000000000049bff56101ea4d98000000000000011000000000000004401f4600356f699a000000000000004532ffc75882dc57224fff5e0ddda5b28000000000000000
noncomputable def p4163 : Nat := low4163 + (2^62)^115 * p4278
theorem ok4163 : unpackL 62 227 p4163 = suffix4163 :=
  PackedSteps.concat (w := 62) (n := 115) (m := 112)
    (lo := low4163) (hi := p4278) (front := d4163) (back := suffix4278)
    (by decide +kernel) (by decide +kernel) ok4278

private noncomputable def d4147 : List Nat := [0, 1958463313408346202, 1931608841126872778, 1152917200182946050, 2390597771545962266, 2597675393424418570, 2363778483644999002, 2561778537616680378, 1769470459369699826, 1679662349085427618, 2192720862901487442, 1823434489072862970, 2174468969662826242, 2183599314052474306, 1598316080874678538, 1553447210083739538]
noncomputable def suffix4147 : List Nat := d4147 ++ suffix4163
private noncomputable def low4147 : Nat := 0x563bd00739739e4962e5c01df54690a7936d00717899709e2d4401cfdcc7026538900701891be9e6e1c01dcd4c7525d3d70076f571e8988e6c01fb4739f28e3510073f7296ea0cdd401cd5f255a903330076b579c2a12d1c01ddd6671a3ffff057315ea409ace7401c45f06ca6cb77007555b2168000000000000000
noncomputable def p4147 : Nat := low4147 + (2^62)^16 * p4163
theorem ok4147 : unpackL 62 243 p4147 = suffix4147 :=
  PackedSteps.concat (w := 62) (n := 16) (m := 227)
    (lo := low4147) (hi := p4163) (front := d4147) (back := suffix4163)
    (by decide +kernel) (by decide +kernel) ok4163

private noncomputable def d4146 : List Nat := [774615123135408210]
noncomputable def suffix4146 : List Nat := d4146 ++ suffix4147
private noncomputable def low4146 : Nat := 0xabffc59b421a852
noncomputable def p4146 : Nat := low4146 + (2^62)^1 * p4147
theorem ok4146 : unpackL 62 244 p4146 = suffix4146 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 243)
    (lo := low4146) (hi := p4147) (front := d4146) (back := suffix4147)
    (by decide +kernel) (by decide +kernel) ok4147

private noncomputable def d4145 : List Nat := [8925055684241818]
noncomputable def suffix4145 : List Nat := d4145 ++ suffix4146
private noncomputable def low4145 : Nat := 0x1fb54a75a8e99a
noncomputable def p4145 : Nat := low4145 + (2^62)^1 * p4146
theorem ok4145 : unpackL 62 245 p4145 = suffix4145 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 244)
    (lo := low4145) (hi := p4146) (front := d4145) (back := suffix4146)
    (by decide +kernel) (by decide +kernel) ok4146

private noncomputable def d4144 : List Nat := [657521284306340402]
noncomputable def suffix4144 : List Nat := d4144 ++ suffix4145
private noncomputable def low4144 : Nat := 0x91ffc1fd7568a32
noncomputable def p4144 : Nat := low4144 + (2^62)^1 * p4145
theorem ok4144 : unpackL 62 246 p4144 = suffix4144 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 245)
    (lo := low4144) (hi := p4145) (front := d4144) (back := suffix4145)
    (by decide +kernel) (by decide +kernel) ok4145

private noncomputable def d4143 : List Nat := [8731387622222642]
noncomputable def suffix4143 : List Nat := d4143 ++ suffix4144
private noncomputable def low4143 : Nat := 0x1f0526999e6b32
noncomputable def p4143 : Nat := low4143 + (2^62)^1 * p4144
theorem ok4143 : unpackL 62 247 p4143 = suffix4143 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 246)
    (lo := low4143) (hi := p4144) (front := d4143) (back := suffix4144)
    (by decide +kernel) (by decide +kernel) ok4144

private noncomputable def d4142 : List Nat := [1715594388516062610]
noncomputable def suffix4142 : List Nat := d4142 ++ suffix4143
private noncomputable def low4142 : Nat := 0x17cf0401ba274592
noncomputable def p4142 : Nat := low4142 + (2^62)^1 * p4143
theorem ok4142 : unpackL 62 248 p4142 = suffix4142 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 247)
    (lo := low4142) (hi := p4143) (front := d4142) (back := suffix4143)
    (by decide +kernel) (by decide +kernel) ok4143

private noncomputable def d4141 : List Nat := [945752131576489530]
noncomputable def suffix4141 : List Nat := d4141 ++ suffix4142
private noncomputable def low4141 : Nat := 0xd1ffc8d882f663a
noncomputable def p4141 : Nat := low4141 + (2^62)^1 * p4142
theorem ok4141 : unpackL 62 249 p4141 = suffix4141 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 248)
    (lo := low4141) (hi := p4142) (front := d4141) (back := suffix4142)
    (by decide +kernel) (by decide +kernel) ok4142

private noncomputable def d4140 : List Nat := [1706376083300919098]
noncomputable def suffix4140 : List Nat := d4140 ++ suffix4141
private noncomputable def low4140 : Nat := 0x17ae4401ca5fa73a
noncomputable def p4140 : Nat := low4140 + (2^62)^1 * p4141
theorem ok4140 : unpackL 62 250 p4140 = suffix4140 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 249)
    (lo := low4140) (hi := p4141) (front := d4140) (back := suffix4141)
    (by decide +kernel) (by decide +kernel) ok4141

private noncomputable def d4139 : List Nat := [747593422132914210]
noncomputable def suffix4139 : List Nat := d4139 ++ suffix4140
private noncomputable def low4139 : Nat := 0xa5ffc41aaa6a822
noncomputable def p4139 : Nat := low4139 + (2^62)^1 * p4140
theorem ok4139 : unpackL 62 251 p4139 = suffix4139 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 250)
    (lo := low4139) (hi := p4140) (front := d4139) (back := suffix4140)
    (by decide +kernel) (by decide +kernel) ok4140

private noncomputable def d4138 : List Nat := [17]
noncomputable def suffix4138 : List Nat := d4138 ++ suffix4139
private noncomputable def low4138 : Nat := 0x11
noncomputable def p4138 : Nat := low4138 + (2^62)^1 * p4139
theorem ok4138 : unpackL 62 252 p4138 = suffix4138 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 251)
    (lo := low4138) (hi := p4139) (front := d4138) (back := suffix4139)
    (by decide +kernel) (by decide +kernel) ok4139

private noncomputable def d4137 : List Nat := [8599874960870042]
noncomputable def suffix4137 : List Nat := d4137 ++ suffix4138
private noncomputable def low4137 : Nat := 0x1e8d8a6c27ca9a
noncomputable def p4137 : Nat := low4137 + (2^62)^1 * p4138
theorem ok4137 : unpackL 62 253 p4137 = suffix4137 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 252)
    (lo := low4137) (hi := p4138) (front := d4137) (back := suffix4138)
    (by decide +kernel) (by decide +kernel) ok4138

private noncomputable def d4136 : List Nat := [8467839511997338]
noncomputable def suffix4136 : List Nat := d4136 ++ suffix4137
private noncomputable def low4136 : Nat := 0x1e15748620ab9a
noncomputable def p4136 : Nat := low4136 + (2^62)^1 * p4137
theorem ok4136 : unpackL 62 254 p4136 = suffix4136 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 253)
    (lo := low4136) (hi := p4137) (front := d4136) (back := suffix4137)
    (by decide +kernel) (by decide +kernel) ok4137


theorem lit4136 : p4136 = 0x941d8006de7eb00a9678801ae1ccc0e65b39005d4b4a8a80000000000000110000000000000014000000000000011000000000000004400000000000000d6335b00696982209ccfbd5a9b8019fa5e361b0a1000652a8a00401e4666dfe00000000000000026261801b5a64b7a0000000000000002f86c001b52089f2000000000000003572d2c0185ab09f236fe700602b426c800000000000001100000000000000457cf96f40066e4eaa133f76a8e005d48000000000000000000000000000004400000000000000000727c452297a468000000000000000057ff8c2aa3264c801d46b2791a89ba0000000000000000000000000000000c6c010177da42d2bc522401e9e566ca983bb789a297801accd9ed20068c1c6af387007214e9608000000000000011863ff077158f07b800000000000000000000000000000444fffe763aeba65a75bff30e70a705d96cffdd84132524e0000000000000000000000000000000000000000000000190ffc9dcd4fd68a8c3b30073570126a52dbc01d153870200000000000000006dffcb9c01f27b20077778a0a9723e801d55bca41e89da673a3007139894a895ffcad962ea5fa68b5f00723809d884fffc2bbea8084200000000000000440000000000000110000000000000044000000000000011000000000000004400000000000001130fff2ced06821e800000000000000000000000000000440000000000000110078184956a3a88800000000000001100785861e66c2ce801c96ae4e21ab6a000000000000004401ecea2167178e204fff621ee84a66801dbe843d680a6a0000000000000044000000000000011000000000000000099ffc4dd3d46a1a2b7ff2277d26eb48000000000000000007e943aa26aabe801d85f672218b22007cd3f7273a725801d1de08e992c2600755892643bf31801beab06998ec7e007cf6029448afc801cc678609d8bf2077796434300793801bea7a8610adae007b36224a62af4801cfe4660208bca00000000000000000000000000000110000000000000044000000000000011000000000000004400000000000000d7ab8f006f29f11880000000000000110000000000000045d4ec401cc5d25d25bbff07ef6861668000000000000011883eb006b4ba057a34dcc01c6624462843a9006f89b0e3800000000000001100000000000000440000000000000000000000000000044000000000000011327ff25656a89ac823ffd80533137fa000000000000004584ffc01a82f03ae3ffff36da6d75248000000000000011000000000000004400000000000001144bff4a194c5d1c87dffe420afaf59a00000000000000dc00000000000003700000000000000dc00000000000003700000000000000dc00000000000003700000000000000dc00000000000003700000000000000dc000000000000037000000000000004400000000000003700000000000000dc00000000000003700000000000000dc00000000000003700000000000000dc00000000000003700000000000000dc00000000000003700000000000000dc00000000000003700000000000000dc00000000000003700000000000000dc00000000000003700000000000000dc0000000000000370000000000000000000000000000037000000000000004400000000000003700000000000000dc00000000000003716fe18b001fbda8800000000000003704fff80843ed5f4800000000000001100000000000000dc0000000000000110000000000000044000000000000011000000000000004400000000000003700000000000000dc00000000000003700000000000000dc00000000000003700000000000000dc00000000000003700000000000000dc00000000000003700000000000000dc00000000000003700000000000000dc00000000000003700000000000000dc00000000000003700000000000000dc000000000000000773ff26de6d9c3d96efe5aa227ff19e00000000000000440000000000000110000000000000b3c00000000000003700000000000000440000000000002cf0000000000000b3c0000000000002cf00000000000000440000000000000110000000000000b3c0000000000002cf00000000000000440000000000000110000000000000b3c0000000000002cf00000000000000dc00000000000003700000000000000dc00000000000003795bc30067cd341da34f146f79bb10060000000000000b3c00000000000003700000000000000dc00000000000003700000000000000dc000000000000037000000000000004400000000000001100000000000001ac00000000000006b000000000000000126ffd58407a93660000000000000044000000000000011007d1800d5bda6680000000000000114cbff1d620b715c893ffd78377696ca000000000000000158ef401ce5ce79258b970077d51a429e4db401c5e265c278b510073f731c0994e2401c06246fa79b8700773531d4974f5c01dbd5c7a26239b007ed1ce7ca38d4401cfdca5ba83375007357c956a40ccc01dad5e70a84b4700777599c68ffffc15cc57a9026b39d007117c1b29b2ddc01d556c85a0000000000000000abffc59b421a852007ed529d6a3a66891ffc1fd7568a32007c149a6679acc97cf0401ba274592347ff23620bd98e97ae4401ca5fa73a297ff106aa9aa088000000000000011007a3629b09f2a6801e15748620ab9a := by
  simp only [p4136, p4137, p4138, p4139, p4140, p4141, p4142, p4143, p4144, p4145, p4146, p4147, p4163, p4278, p4295, p4308, p4311, p4324, p4332, p4333, p4334, p4335, p4336, p4337, p4338, p4339, p4343, p4344, p4354, p4356, p4358, p4379, lit4390] <;> decide +kernel
end NoFourMUBs.KernelAtlas.X.SC175.Replay01_03
