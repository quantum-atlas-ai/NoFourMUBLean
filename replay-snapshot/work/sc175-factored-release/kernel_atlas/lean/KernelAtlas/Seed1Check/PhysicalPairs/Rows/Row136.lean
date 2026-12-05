import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row136

private def oHint (j : Nat) : Nat := (if j < 743 then (if j < 147 then (if j < 144 then (if j < 140 then (if j = 139 then 0x5eae7ce2147c547b18c79b55727961ffe4c else 0) else (if j < 141 then (if j = 140 then 0x5fb03d5e247e534ac8b99997e1fd53ffe5a else 0) else (if j = 141 then 0x626efd5a1b7a941a30ea9418f2354cffe57 else 0))) else (if j < 145 then (if j = 144 then 0x5caefcee048212fb48cea31591f559ffe54 else 0) else (if j < 146 then (if j = 145 then 0x586e2d19e68355ca68eaa6d561e543ffe63 else 0) else (if j = 146 then 0x5eef2d62098152ea68e89c1861bd4affe61 else 0)))) else (if j < 150 then (if j < 148 then (if j = 147 then 0x5c6dad29ee80155a5cf19f57521d41ffe55 else 0) else (if j < 149 then (if j = 148 then 0x5d2e9d56087cd689acf29a57f21d39ffe67 else 0) else (if j = 149 then 0x5aaf6d99f28513ba28e8a398d17133ffe66 else 0))) else (if j < 741 then (if j = 150 then 0x5a6e3d85d783d3aa0518a418819931ffe61 else 0) else (if j < 742 then (if j = 741 then 0x5c55078b3e8d9992da606122a32d7886fff else 0) else (if j = 742 then 0x6153f7ab1d8b99529e9459a3335d84857ff else 0))))) else (if j < 756 then (if j < 753 then (if j < 744 then (if j = 743 then 0x5e5417933e9059d2d6515ee2c3017a8abff else 0) else (if j < 752 then (if j = 744 then 0x5ed3d7ef2b8c99520a965b62c3558685fff else 0) else (if j = 752 then 0x6154570b3a90da83464f5c63c32d7687bff else 0))) else (if j < 754 then (if j = 753 then 0x611456db53931ba3ae0c5d238319718b3ff else 0) else (if j < 755 then (if j = 754 then 0x6453e62b5597dae3e2255ba4e2fd7288bff else 0) else (if j = 755 then 0x671317072394d9632e6e5664c31182887ff else 0)))) else (if j < 759 then (if j < 757 then (if j = 756 then 0x6793067b37975ad33e5a5765b30176883ff else 0) else (if j < 758 then (if j = 757 then 0x60d406e34d95598352415fa422d17489fff else 0) else (if j = 758 then 0x6053f78f2a8f17c2b2965e23b3118184fff else 0))) else (if j < 761 then (if j < 760 then (if j = 759 then 0x6393073b319298d2ca7f5ba4f2e57887fff else 0) else (if j = 760 then 0x6753367747965bf3c61b55a4e325788a7ff else 0)) else (if j < 762 then (if j = 761 then 0x6513565b6599dc53e9e659a4b2e9738cfff else 0) else (if j = 762 then 0x6c1255db5b9a1a944e1251a642fd7f8a3ff else 0))))))

private def uHint (j : Nat) : Nat := (if j < 335 then (if j < 268 then (if j < 246 then (if j < 187 then (if j < 172 then (if j < 166 then (if j = 165 then 0x80001cdcdb5d6207169199d794de4884e91 else 0) else (if j = 166 then 0x80001c89135562e6fa8a95d6f4f65584a99 else 0)) else (if j < 184 then (if j = 172 then 0x803e1ffd485920f34a6d45ea582157b5e10 else 0) else (if j < 186 then (if j = 184 then 0x803ffd216a579fe5928a412e65e158b467a else 0) else (if j = 186 then 0x803ffca95d6bdeb53a8e48ece62d35bf656 else 0)))) else (if j < 242 then (if j < 195 then (if j = 187 then 0x803ffc48ea765f35c6c54daf76213db6638 else 0) else (if j < 202 then (if j = 195 then 0x803ff486aac5d999193b6c1ff1c2018d7b2 else 0) else (if j = 202 then 0x803ff4a688e41289f5186fa0a179ff8c7af else 0))) else (if j < 244 then (if j = 242 then 0x80001e28a16163359ab39818848e5384a91 else 0) else (if j < 245 then (if j = 244 then 0x80001bad166a63e68279961854de538328f else 0) else (if j = 245 then 0x80001eb0e948e1c63a9b981664fe5088a89 else 0))))) else (if j < 255 then (if j < 250 then (if j < 247 then (if j = 246 then 0x80001c096950e306f6679356653a558768f else 0) else (if j = 247 then 0x80001bd9356264e6b2539517451a5985288 else 0)) else (if j < 252 then (if j = 250 then 0x80001c812f506407ba429895755a5187e84 else 0) else (if j < 254 then (if j = 252 then 0x80001d2caf5e259742639b16c4f25384e89 else 0) else (if j = 254 then 0x80001ee04455e5568eb0985724925f83e9c else 0)))) else (if j < 264 then (if j < 259 then (if j = 255 then 0x80001efc8b48a627066d9a1565025b88688 else 0) else (if j < 261 then (if j = 259 then 0x80001de4fc566505428f9917c516677fa76 else 0) else (if j = 261 then 0x80001ee1093ea3b6726c9755053a588ae83 else 0))) else (if j < 266 then (if j = 264 then 0x80001bb1f03e27a5ae449d9625ae7878e62 else 0) else (if j < 267 then (if j = 266 then 0x803ff622d3b05b68ecf065a06215f48a7c9 else 0) else (if j = 267 then 0x803ff5dabfac9aa8f1306361d1b1dc93fc7 else 0)))))) else (if j < 306 then (if j < 285 then (if j < 270 then (if j < 269 then (if j = 268 then 0x803ff556adcc95f9a90167a1f169e192bc4 else 0) else (if j = 269 then 0x803ff6628abb16c9d50e6ba101cde689fc7 else 0)) else (if j < 271 then (if j = 270 then 0x803ff8c68ba99cf92c856be32245c8887a8 else 0) else (if j < 281 then (if j = 271 then 0x803ff4ce75bb5af9e1406b60e17dda94fc1 else 0) else (if j = 281 then 0x800014f119a95e597ab94e5df719ebde9c3 else 0)))) else (if j < 288 then (if j < 286 then (if j = 285 then 0x80001699a39e6a14c269541e86c1d8d41f6 else 0) else (if j < 287 then (if j = 286 then 0x803ff3f69eef940a94c06c613139ec92fbd else 0) else (if j = 287 then 0x803ff4ee4ed8545ab9216ee1b139da92fbc else 0))) else (if j < 289 then (if j = 288 then 0x803ff47a9fd8993a00cb6e9f81b9fa8a7c1 else 0) else (if j < 290 then (if j = 289 then 0x803ff5566ff3d02ad8b571e0a17df2897bc else 0) else (if j = 290 then 0x803ff66672cdd41abccc6b624169cb8f3d2 else 0))))) else (if j < 315 then (if j < 312 then (if j < 310 then (if j = 306 then 0x802d36a1fd7e001e4ed286a154c166a6aab else 0) else (if j < 311 then (if j = 310 then 0x80001589e1996457064d545fa695ccdaddf else 0) else (if j = 311 then 0x80001571f39496dc41dd541f3755ebd9d9a else 0))) else (if j < 313 then (if j = 312 then 0x8000152daca6a5d71248505fc6cdcadc9d9 else 0) else (if j < 314 then (if j = 313 then 0x800c44c2678d623ffc15615f2749fbc09ba else 0) else (if j = 314 then 0x80060516638ba65f10015d604779f9c41a1 else 0)))) else (if j < 324 then (if j < 317 then (if j = 315 then 0x801064aa7d88dfeffc3d669fe75df9b59c2 else 0) else (if j < 318 then (if j = 317 then 0x800014f237956a8dd815575fc7b604cc988 else 0) else (if j = 318 then 0x800884925d8e27ef18015ee027a5fcc1d98 else 0))) else (if j < 329 then (if j = 324 then 0x8000149a3494aa6cf46d59a047da05c8d7c else 0) else (if j < 330 then (if j = 329 then 0x800b050e6d8ae6ded8016160a79df8bb9a5 else 0) else (if j = 330 then 0x800014325594ea1e640f57e107e5fbcc96d else 0))))))) else (if j < 586 then (if j < 480 then (if j < 402 then (if j < 399 then (if j < 398 then (if j = 335 then 0x803277b22062801df6f08d62b3d913afee7 else 0) else (if j = 398 then 0x803625f161a398a61b875ed5859634657ff else 0)) else (if j < 400 then (if j = 399 then 0x803625fd898f5a366f7f5e5485d241633ff else 0) else (if j < 401 then (if j = 400 then 0x8036660969881dd693795f9495ce34657ff else 0) else (if j = 401 then 0x8036061983755d775f7a6053a6063f61fff else 0)))) else (if j < 477 then (if j < 415 then (if j = 402 then 0x8036952d79981a16c38d6214f5b239617ff else 0) else (if j < 440 then (if j = 415 then 0x800015ae6c4a6839c608426883da5dad26a else 0) else (if j = 440 then 0x803ff661abd89ac406ae935e9109a2d6291 else 0))) else (if j < 478 then (if j = 477 then 0x80362681449519d6c37f5e94f5ca33653ff else 0) else (if j < 479 then (if j = 478 then 0x8036d62152959b867b7f5f14e5ca3364bff else 0) else (if j = 479 then 0x8035f5895d9458d7638f6314f5b63461bff else 0))))) else (if j < 485 then (if j < 482 then (if j < 481 then (if j = 480 then 0x8035d605368add3743806254f5b629657ff else 0) else (if j = 481 then 0x803745e939a5d9567388605585a22d64bff else 0)) else (if j < 483 then (if j = 482 then 0x8036f66500949c773b86619525c22565bff else 0) else (if j < 484 then (if j = 483 then 0x8036f5c96e7bdca7ab836213d60a3c5ffff else 0) else (if j = 484 then 0x803686153c869a97db8d629465ee34613ff else 0)))) else (if j < 517 then (if j < 511 then (if j = 485 then 0x803705492f991b875f92645545aa2862bff else 0) else (if j < 516 then (if j = 511 then 0x800017ad7a91d8d5c3577094274e2d63f70 else 0) else (if j = 516 then 0x800017f95984dd84f3837093f7223361783 else 0))) else (if j < 518 then (if j = 517 then 0x80001835458b9dc52b5c7314c73e246236f else 0) else (if j < 584 then (if j = 518 then 0x800017e57e8f62049f06741507922b6234b else 0) else (if j = 584 then 0x8000153d70b285edc2a56ad447223169374 else 0)))))) else (if j < 639 then (if j < 614 then (if j < 592 then (if j < 591 then (if j = 586 then 0x800017295e9796b862f67094d73e2d6336a else 0) else (if j = 591 then 0x800017c1589061963ad074d5979a2c5f747 else 0)) else (if j < 597 then (if j = 592 then 0x800016651ba750482b9e6f1327a2385cb81 else 0) else (if j < 613 then (if j = 597 then 0x8000174527929a74efdd6d12d732375f7a4 else 0) else (if j = 613 then 0x800018ea56a71258798d8bdc288d8d8aa32 else 0)))) else (if j < 636 then (if j < 615 then (if j = 614 then 0x80001996619a12f84d8d8f5cf8358e8ca24 else 0) else (if j < 616 then (if j = 615 then 0x800019da6c8bd8375d92909ec8098b8ae16 else 0) else (if j = 616 then 0x800019a233861d186d60909fa8017e8ea0a else 0))) else (if j < 637 then (if j = 636 then 0x8000186e9472e68685816fe397ad8a9c625 else 0) else (if j < 638 then (if j = 637 then 0x800018e2777ea337016a72236805949860f else 0) else (if j = 638 then 0x800018baaa66aae749136ba237adb59d61f else 0))))) else (if j < 707 then (if j < 642 then (if j < 640 then (if j = 639 then 0x800018329161ac2795386a22179db2a3215 else 0) else (if j < 641 then (if j = 640 then 0x80001926646fe5c8492b6de25801bf9d5f5 else 0) else (if j = 641 then 0x8000183a5475a5f7c5796da2c7e1a4a0e02 else 0))) else (if j < 644 then (if j = 642 then 0x800018d66375a186add373e4a7b5809b212 else 0) else (if j < 645 then (if j = 644 then 0x8000194e50801ce69dee782527e57b96206 else 0) else (if j = 645 then 0x80001946906b6446959073a417bd9198216 else 0)))) else (if j < 726 then (if j < 720 then (if j = 707 then 0x800017fa8e81232619bb7164d7d17498e26 else 0) else (if j < 724 then (if j = 720 then 0x803ff856bb551e99f183b59305dd5591aee else 0) else (if j = 724 then 0x803ff6f29f6f9eca6d6dbcd3f5515094ede else 0))) else (if j < 737 then (if j = 726 then 0x803ff5eee95a1f1b3d80bd94c5a5468a2ef else 0) else (if j < 751 then (if j = 737 then 0x803ff6f32955dd6b5d24c094652d4a926e4 else 0) else (if j = 751 then 0x80322e180176b145622e591bf9133a7298d else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 136 oHint uHint (136+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 136 oHint uHint (136+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 136 oHint uHint (136+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 136 oHint uHint (136+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 136 oHint uHint (136+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 136 oHint uHint (136+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 136 oHint uHint (136+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 136 oHint uHint (136+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 136 oHint uHint (136+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 136 oHint uHint (136+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 136 oHint uHint (136+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 136 oHint uHint (136+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 136 oHint uHint (136+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 136 oHint uHint (136+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 136 oHint uHint (136+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 136 oHint uHint (136+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 136 oHint uHint (136+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 136 oHint uHint (136+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 136 oHint uHint (136+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 136 oHint uHint (136+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 136 oHint uHint (136+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 136 oHint uHint (136+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 136 oHint uHint (136+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 136 oHint uHint (136+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 136 oHint uHint (136+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 136 oHint uHint (136+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 136 oHint uHint (136+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 136 oHint uHint (136+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 136 oHint uHint (136+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 136 oHint uHint (136+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 136 oHint uHint (136+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 136 oHint uHint (136+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 136 oHint uHint (136+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 136 oHint uHint (136+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 136 oHint uHint (136+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 136 oHint uHint (136+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 136 oHint uHint (136+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 136 oHint uHint (136+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 136 oHint uHint (136+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 136 oHint uHint (136+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 136 oHint uHint (136+k)) 640 7 := by
  decide +kernel


theorem checked : Rows 136 137 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 pass256) (append_segment pass272 (append_segment pass288 pass304))))) (append_segment (append_segment (append_segment (append_segment pass320 pass336) (append_segment pass352 (append_segment pass368 pass384))) (append_segment (append_segment pass400 pass416) (append_segment pass432 (append_segment pass448 pass464)))) (append_segment (append_segment (append_segment pass480 pass496) (append_segment pass512 (append_segment pass528 pass544))) (append_segment (append_segment pass560 (append_segment pass576 pass592)) (append_segment pass608 (append_segment pass624 pass640))))))

end Row136

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
