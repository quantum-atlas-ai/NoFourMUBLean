import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row058

private def oHint (j : Nat) : Nat := (if j < 474 then (if j < 467 then (if j < 387 then (if j < 385 then (if j = 384 then 0x9543e827ad005cf2e7b8377cf75447507d7 else 0) else (if j < 386 then (if j = 385 then 0x98c39873c2005b929fb734be873874433d6 else 0) else (if j = 386 then 0x9c44f7dfac005a441fa63e3e573064433c9 else 0))) else (if j < 388 then (if j = 387 then 0x9e84e843990ad82417993bbff708893cbb7 else 0) else (if j < 466 then (if j = 388 then 0x99424753eb0319b3afa633be3780603cbff else 0) else (if j = 466 then 0xa404085baf005c422bdf3abfc6a451453ed else 0)))) else (if j < 470 then (if j < 468 then (if j = 467 then 0xa14497bfd7081c5287aa3a7c7704753f7ff else 0) else (if j < 469 then (if j = 468 then 0xa38327e3c20cda8283c0367f36d0653fbff else 0) else (if j = 469 then 0xa6c45823c80c9922b3b4387ff6b89c32fed else 0))) else (if j < 472 then (if j < 471 then (if j = 470 then 0xa785a7cfc9005a835bb940fed6c07d373e9 else 0) else (if j = 471 then 0xa9c76813860c988427a5467ff68894383b7 else 0)) else (if j < 473 then (if j = 472 then 0xa2432743f60f9763b38f34bf1740a82abff else 0) else (if j = 473 then 0xa343f733c7081ab36fbc3c7e06f04d427ff else 0))))) else (if j < 611 then (if j < 507 then (if j < 475 then (if j = 474 then 0xa9c5d7af9f16d734478a3ffff6b8a3317cf else 0) else (if j < 476 then (if j = 475 then 0xae05d733b40b1913efba43bff68071357f1 else 0) else (if j = 476 then 0xae061773be14da32c7b3403df6748e373ff else 0))) else (if j < 609 then (if j < 608 then (if j = 507 then 0xc94f2a0164ef4633bb1bc79b4e845900725 else 0) else (if j = 608 then 0x69adc640e589fff8316674e2cd22702599e else 0)) else (if j < 610 then (if j = 609 then 0x686d567cc28b3ff8a15a74a3ace26b265a2 else 0) else (if j = 610 then 0x632e16e4f091bff7d12b75e06d9e8229582 else 0)))) else (if j < 614 then (if j < 612 then (if j = 611 then 0x66edf698ee8b7ff84d3b7721ed467326594 else 0) else (if j < 613 then (if j = 612 then 0x68ed96850786bff7d15776625d6a592819c else 0) else (if j = 613 then 0x616dd7350d943ff7491073206e06682bd84 else 0))) else (if j < 616 then (if j < 615 then (if j = 614 then 0x632df7150f93fff7a4ff74e10dc2682918c else 0) else (if j = 615 then 0x5faea728f29cfff7d4e972608dd68a26182 else 0)) else (if j < 617 then (if j = 616 then 0x65ae06b4e791bff8292a70a2fd5e6c251a2 else 0) else (if j = 617 then 0x612df6f8c093fff81d3b72a19d5e862a182 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 318 then (if j < 195 then (if j < 135 then (if j < 98 then (if j < 93 then (if j < 91 then (if j < 90 then (if j = 89 then 0x8000181207935cb656457e6668b1ea63df6 else 0) else (if j = 90 then 0x800018adb88b5d2712587da548bdcf67a15 else 0)) else (if j < 92 then (if j = 91 then 0x80001875e590dde6b22f7ea5d8edde639fd else 0) else (if j = 92 then 0x80001899f58e1e76423381a628ade2661ee else 0))) else (if j < 95 then (if j < 94 then (if j = 93 then 0x8000183de58e1bb6a66d7d65d87ddc67e0e else 0) else (if j = 94 then 0x800018f9e99bdf958a0e83a58906005e1df else 0)) else (if j < 96 then (if j = 95 then 0x800018ca06929e9665fb82e688f1e6605e7 else 0) else (if j < 97 then (if j = 96 then 0x800018edcf8a9c26fe4a8165d899ce6660d else 0) else (if j = 97 then 0x800018ee1b9fde1549f8856698e60d595d5 else 0))))) else (if j < 102 then (if j < 100 then (if j < 99 then (if j = 98 then 0x80001879eb8f9a46f6557e663891d962a18 else 0) else (if j = 99 then 0x800018d5ffa61d14fe2482e5b8e620575e4 else 0)) else (if j < 101 then (if j = 100 then 0x80001905f694db569a1b83a678c1e55d9fe else 0) else (if j = 101 then 0x8000189a109edb557e3b82a668960a5c9ed else 0))) else (if j < 131 then (if j < 103 then (if j = 102 then 0x800018a9e99a9a36025f8065a87dfc5ea0e else 0) else (if j = 103 then 0x80001935f4a0db259a2685e608a608589f6 else 0)) else (if j < 133 then (if j = 131 then 0x80001bb9bf3f9f67ea5e985d55662a696ab else 0) else (if j < 134 then (if j = 133 then 0x80001a40f65168381aa99fd7f43a797ca8a else 0) else (if j = 134 then 0x80001a411a5e27c7be709ed88496617f67c else 0)))))) else (if j < 180 then (if j < 166 then (if j < 137 then (if j < 136 then (if j = 135 then 0x800019f13f5b25283e759bd944c65d7c27e else 0) else (if j = 136 then 0x800019c5284de738a6949cd8c476757a285 else 0)) else (if j < 165 then (if j = 137 then 0x800019c4fd60e9280e779c99246e658067c else 0) else (if j = 165 then 0x803dbffd364fa174e63a4a263a1deb9ad95 else 0))) else (if j < 176 then (if j < 172 then (if j = 166 then 0x803ebffd5743e2d4964550e50a85ee98d78 else 0) else (if j = 172 then 0x80001ba1fa3268f54a6b9f59f6521a69e9e else 0)) else (if j < 177 then (if j = 176 then 0x80001dddc41da087067b9a5db5761267ebb else 0) else (if j < 178 then (if j = 177 then 0x80001c61dc28a3d71a5d9edc45d63261aa0 else 0) else (if j = 178 then 0x80001b8ddb32a3276e639adc15c23c632a6 else 0))))) else (if j < 185 then (if j < 182 then (if j < 181 then (if j = 180 then 0x80001c95bb365fc7925f9c5d55761e696a5 else 0) else (if j = 181 then 0x80001ba9b836a2c80e4c9d9c758e3d65699 else 0)) else (if j < 183 then (if j = 182 then 0x80001c35bf2fa487425698dd059a3e60eb1 else 0) else (if j < 184 then (if j = 183 then 0x80001d51a030a1576e4f9ade354e1d67eaf else 0) else (if j = 184 then 0x80001b75a04d61a80e299a1d5576326b292 else 0)))) else (if j < 191 then (if j < 189 then (if j = 185 then 0x80001b65ce3b65e72a3c9a1bf5ea4961a9c else 0) else (if j = 189 then 0x80001a3d204ee6a8a6839f9884726b7be83 else 0)) else (if j < 192 then (if j = 191 then 0x80001981135ce9d866629c5954766880276 else 0) else (if j < 194 then (if j = 192 then 0x800019b94059e917c2669d9874ba697ea72 else 0) else (if j = 194 then 0x8000198d565ba8a84a3b9c18d4ee5982e64 else 0))))))) else (if j < 259 then (if j < 247 then (if j < 242 then (if j < 203 then (if j < 202 then (if j = 195 then 0x800019929e3ee4b4669d8f6b339e52366f9 else 0) else (if j = 202 then 0x800018fa8f4de244fe968daae3e2473cee4 else 0)) else (if j < 229 then (if j = 203 then 0x80001776a05d21e58e8c896a143e5b3d6d7 else 0) else (if j = 229 then 0x803ff8d7665b62b395e97410e871e7aba68 else 0))) else (if j < 244 then (if j < 243 then (if j = 242 then 0x803a1ffd705321642e204fa609ade19f198 else 0) else (if j = 243 then 0x803fff414b63a4540a0e4764ba321098199 else 0)) else (if j < 245 then (if j = 244 then 0x803fffc98e546383e5fc4be5da0de8a317a else 0) else (if j < 246 then (if j = 245 then 0x803a6ffd235222642e6152642a3a019259a else 0) else (if j = 246 then 0x803fff3578486564064153632ace0c93172 else 0))))) else (if j < 253 then (if j < 250 then (if j < 249 then (if j = 247 then 0x803fff7181562683d1ed4ee42a61ed9f97d else 0) else (if j = 249 then 0x803ffde9966365c3ee0b4f225a762a9398a else 0)) else (if j < 252 then (if j = 250 then 0x803fff152b4fe755021a4d23bad1fd92993 else 0) else (if j = 252 then 0x803dcffd1d54259501f84925ca2dd39fd9f else 0))) else (if j < 255 then (if j < 254 then (if j = 253 then 0x8033cffd444321655e3f57e57995c79a5b3 else 0) else (if j = 254 then 0x8038affd4446e2b546225425b9e9c89d59b else 0)) else (if j < 256 then (if j = 255 then 0x803a7ffcf4506625122350a46a4ddd975a7 else 0) else (if j < 258 then (if j = 256 then 0x80359ffd254da174b65f56a489d1e5959ae else 0) else (if j = 258 then 0x80355ffd194663455e405b6439f5d1969a6 else 0)))))) else (if j < 271 then (if j < 266 then (if j < 262 then (if j < 261 then (if j = 259 then 0x8039cffd834ee333b22153a3ca19d9a617c else 0) else (if j = 261 then 0x803c6ffd11512593f65252234a9e0c8e197 else 0)) else (if j < 263 then (if j = 262 then 0x803ffef1814a692439f851618b15e4a3d6a else 0) else (if j = 263 then 0x8033effcf34da3e4c6645be329fde790db5 else 0))) else (if j < 268 then (if j < 267 then (if j = 266 then 0x80001b128e2da6c43a7c942c73763e34ef7 else 0) else (if j = 267 then 0x80001bb2692f2723da85946b23563839b07 else 0)) else (if j < 269 then (if j = 268 then 0x80001aba703fa5d4327b91eb638a413beee else 0) else (if j < 270 then (if j = 269 then 0x80001b526a2c25a4f27b91eb43b2223cb00 else 0) else (if j = 270 then 0x80001bd23340a594e24690282429f95dac4 else 0))))) else (if j < 290 then (if j < 287 then (if j < 286 then (if j = 271 then 0x80001ad25b366674b2858faa23a63d3bf06 else 0) else (if j = 286 then 0x800018c6835863a4f6748deb03ee563e2cd else 0)) else (if j < 288 then (if j = 287 then 0x80001a3a5343e475227f8de9e3e63342af1 else 0) else (if j < 289 then (if j = 288 then 0x8000190a9348648526788deb73f24c3a6db else 0) else (if j = 289 then 0x80001902775321a5be728d2ad43e3342ecf else 0)))) else (if j < 314 then (if j < 313 then (if j = 290 then 0x80001b924236e6551e52912af3d61c436ec else 0) else (if j = 313 then 0x8007d66b0990d35fa00181aa589d31562a0 else 0)) else (if j < 316 then (if j = 314 then 0x800187a70990151df00188abc8b91c46ab4 else 0) else (if j < 317 then (if j = 316 then 0x80001906ab945a5958c391e9b8cd3345698 else 0) else (if j = 317 then 0x8000188eb296595a60a18f69f8dd3f4169f else 0)))))))) else (if j < 440 then (if j < 418 then (if j < 327 then (if j < 322 then (if j < 320 then (if j < 319 then (if j = 318 then 0x800146d6fa93963e7401876b18c139432b3 else 0) else (if j = 319 then 0x800017670f8c541dcc3289ac28a92f3e6bc else 0)) else (if j < 321 then (if j = 320 then 0x800018b2a68e99d8e91890e998bd4943695 else 0) else (if j = 321 then 0x800019b26e949b56ad6f972778f55245a7f else 0))) else (if j < 324 then (if j < 323 then (if j = 322 then 0x8000195e7196da074d6594e7d9055b41e84 else 0) else (if j = 323 then 0x800019729499584898fb95e8f8f1443f692 else 0)) else (if j < 325 then (if j = 324 then 0x8000184e9c9458e9bcff8f6958d9593f698 else 0) else (if j < 326 then (if j = 325 then 0x8000196e8d9516f77d7196a8d8e1573e68a else 0) else (if j = 326 then 0x80001a365a9a587535d69be659416141671 else 0))))) else (if j < 331 then (if j < 329 then (if j < 328 then (if j = 327 then 0x8000199a589b1786b9ac97a6e9396a3ea7b else 0) else (if j = 328 then 0x8000197a879c5588393f96a8a9115a3a28d else 0)) else (if j < 330 then (if j = 329 then 0x8005b6af0792928f6c0184ea389d5347ea9 else 0) else (if j = 330 then 0x800017b6c396953bc4ae8c6a48d5553caa5 else 0))) else (if j < 414 then (if j < 408 then (if j = 331 then 0x80001a1e5e9d162621b79d26e9395f3ca79 else 0) else (if j = 408 then 0x800015bd38a3a3b88e7a575a5956277ba88 else 0)) else (if j < 416 then (if j = 414 then 0x800015f528a1e2495e6454d9d9763580e70 else 0) else (if j < 417 then (if j = 416 then 0x800019b25e96d725e1ee98a6491d7242275 else 0) else (if j = 417 then 0x8000195e799954f70db69668090d6e3be82 else 0)))))) else (if j < 430 then (if j < 425 then (if j < 423 then (if j < 419 then (if j = 418 then 0x800018ae949254f8c1759128a8e55346287 else 0) else (if j = 419 then 0x8000191269991647fd8894e769116b40282 else 0)) else (if j < 424 then (if j = 423 then 0x803ff919828e6ad94cfd5826d6ab471becb else 0) else (if j = 424 then 0x803ff8d17694aa98d5245fa8d6e737126b6 else 0))) else (if j < 427 then (if j < 426 then (if j = 425 then 0x803ff9fd6e8a2b6994d25a2866e72d18ebf else 0) else (if j = 426 then 0x803ff8f532a366597d3f5ca7e72f3116eb5 else 0)) else (if j < 428 then (if j = 427 then 0x803ff950f0a9e7a9254d592736ff441c6b3 else 0) else (if j < 429 then (if j = 428 then 0x803ff88d15ace64889885b6746fb4d19ab0 else 0) else (if j = 429 then 0x803ff9593e9ca7e9751f60a9d7571d0e6ad else 0))))) else (if j < 435 then (if j < 432 then (if j < 431 then (if j = 430 then 0x803ff9bcf9a2a8e9412d5d68c72f2d166a7 else 0) else (if j = 431 then 0x803ff89cd5b9e6089d906128b75b3313e99 else 0)) else (if j < 433 then (if j = 432 then 0x803ff9a0e1ae6449d1445d28b79b18162a5 else 0) else (if j < 434 then (if j = 433 then 0x803ff92ceeae63a9158b6029c7a71d11296 else 0) else (if j = 434 then 0x803ff9d8a6b2a48925855aa8a787261a699 else 0)))) else (if j < 437 then (if j < 436 then (if j = 435 then 0x803ff9bc8dbb2449458060ea27e30e11a8c else 0) else (if j = 436 then 0x803ff86caccae23841d05c67b7633e1a29c else 0)) else (if j < 438 then (if j = 437 then 0x803ff864c6c6205941ac5ea7f7a7271729e else 0) else (if j < 439 then (if j = 438 then 0x803ff9085ad520d89dd35ca847df1d1c689 else 0) else (if j = 439 then 0x803ff89890ce214865dc60a927eb1e16280 else 0))))))) else (if j < 675 then (if j < 586 then (if j < 562 then (if j < 514 then (if j < 513 then (if j = 440 then 0x803ff7a8f8b863496dab5fe6288af72b258 else 0) else (if j = 513 then 0x800017627a5b10f9d2bc8825c4ff293e22f else 0)) else (if j < 516 then (if j = 514 then 0x8000175a7b5d91d99eb187e5b4ff2041a2e else 0) else (if j = 516 then 0x800017fe7f4f58d80ab38da6751b2136a2c else 0))) else (if j < 573 then (if j < 567 then (if j = 562 then 0x8036affdc1721416659ce49e76923e4099b else 0) else (if j = 567 then 0x80365ffdc47cd3363188e09df6924e401a5 else 0)) else (if j < 584 then (if j = 573 then 0x80379ffdc88295a5f955e89db66e354399e else 0) else (if j < 585 then (if j = 584 then 0x800015825c79047eae667c24f537124b244 else 0) else (if j = 585 then 0x800015a6617046dd72a57ee4c4fb2e46643 else 0))))) else (if j < 665 then (if j < 594 then (if j < 589 then (if j = 586 then 0x8000173e6462d0da26a885e585331c3ee39 else 0) else (if j = 589 then 0x80001616517209dcb2937f24b50f1f4a23e else 0)) else (if j < 598 then (if j = 594 then 0x800016ca6260516a3ac385a4e50b2c40e38 else 0) else (if j < 662 then (if j = 598 then 0x8000173a785794097aba89a525032a3ea31 else 0) else (if j = 662 then 0x80001969ad9a61f5b20494630976434d5a8 else 0)))) else (if j < 672 then (if j < 669 then (if j = 665 then 0x80001961e99ca2d581be8d63a982465259f else 0) else (if j = 669 then 0x800018e5b19da3650a289463099e494e995 else 0)) else (if j < 673 then (if j = 672 then 0x803b404fff3659399b177bee76a16427388 else 0) else (if j < 674 then (if j = 673 then 0x8039b157ff2fdbf90aec79ed369d5b2fb8b else 0) else (if j = 674 then 0x803aa007c14fda097efd7cad2691602df85 else 0)))))) else (if j < 684 then (if j < 679 then (if j < 677 then (if j < 676 then (if j = 675 then 0x8039b007c65219e92b067c2dc6795f2cf85 else 0) else (if j = 676 then 0x803950079e5cd849aafb7c2c268d7f2fb70 else 0)) else (if j < 678 then (if j = 677 then 0x803c4007d5495919ab07792c966569293b0 else 0) else (if j = 678 then 0x803a8173ff2f9bc8def676ac96615f2dbb2 else 0))) else (if j < 681 then (if j < 680 then (if j = 679 then 0x803ab007e24a59395709792d16596b297a7 else 0) else (if j = 680 then 0x803f601fa25397e9373d736c65f965227ff else 0)) else (if j < 682 then (if j = 681 then 0x803a3007756b1989030578ab76396a31ba4 else 0) else (if j < 683 then (if j = 682 then 0x80380007517599392ef67bab666d7935b6f else 0) else (if j = 683 then 0x8039e0073e7a1859430179aa96617835389 else 0))))) else (if j < 713 then (if j < 686 then (if j < 685 then (if j = 684 then 0x803d91e75e4a9a186f4670ebf5f56326bff else 0) else (if j = 685 then 0x8039f007437858192b0d77ead6398130b9e else 0)) else (if j < 687 then (if j = 686 then 0x80394006d096d8f8971f77ea36156f3939b else 0) else (if j < 710 then (if j = 687 then 0x80393006e991d878f709796a26457e38f80 else 0) else (if j = 710 then 0x803ffbd1bf705c052a85d0dfa71d5560a21 else 0)))) else (if j < 716 then (if j < 715 then (if j = 713 then 0x803db162b3871807cf676faa05c169307ff else 0) else (if j = 715 then 0x803f403e9e9e95b857697029d5c56f2dfff else 0)) else (if j < 718 then (if j = 716 then 0x803e100af989d598d35071eba5c171257ff else 0) else (if j < 762 then (if j = 718 then 0x803d32adeda517875f8a6c2845c97336fff else 0) else (if j = 762 then 0x803fe45a3995e5e5ee7f762726839a0067d else 0)))))))))

private theorem pass000 :
    segment (fun k => checkPair 58 oHint uHint (58+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 58 oHint uHint (58+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 58 oHint uHint (58+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 58 oHint uHint (58+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 58 oHint uHint (58+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 58 oHint uHint (58+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 58 oHint uHint (58+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 58 oHint uHint (58+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 58 oHint uHint (58+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 58 oHint uHint (58+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 58 oHint uHint (58+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 58 oHint uHint (58+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 58 oHint uHint (58+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 58 oHint uHint (58+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 58 oHint uHint (58+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 58 oHint uHint (58+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 58 oHint uHint (58+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 58 oHint uHint (58+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 58 oHint uHint (58+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 58 oHint uHint (58+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 58 oHint uHint (58+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 58 oHint uHint (58+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 58 oHint uHint (58+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 58 oHint uHint (58+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 58 oHint uHint (58+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 58 oHint uHint (58+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 58 oHint uHint (58+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 58 oHint uHint (58+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 58 oHint uHint (58+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 58 oHint uHint (58+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 58 oHint uHint (58+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 58 oHint uHint (58+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 58 oHint uHint (58+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 58 oHint uHint (58+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 58 oHint uHint (58+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 58 oHint uHint (58+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 58 oHint uHint (58+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 58 oHint uHint (58+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 58 oHint uHint (58+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 58 oHint uHint (58+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 58 oHint uHint (58+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 58 oHint uHint (58+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 58 oHint uHint (58+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 58 oHint uHint (58+k)) 688 16 := by
  decide +kernel


private theorem pass704 :
    segment (fun k => checkPair 58 oHint uHint (58+k)) 704 16 := by
  decide +kernel


private theorem pass720 :
    segment (fun k => checkPair 58 oHint uHint (58+k)) 720 5 := by
  decide +kernel


theorem checked : Rows 58 59 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 (append_segment pass192 pass208)) (append_segment pass224 (append_segment pass240 pass256))) (append_segment (append_segment pass272 (append_segment pass288 pass304)) (append_segment pass320 (append_segment pass336 pass352))))) (append_segment (append_segment (append_segment (append_segment pass368 pass384) (append_segment pass400 (append_segment pass416 pass432))) (append_segment (append_segment pass448 (append_segment pass464 pass480)) (append_segment pass496 (append_segment pass512 pass528)))) (append_segment (append_segment (append_segment pass544 (append_segment pass560 pass576)) (append_segment pass592 (append_segment pass608 pass624))) (append_segment (append_segment pass640 (append_segment pass656 pass672)) (append_segment pass688 (append_segment pass704 pass720))))))

end Row058

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
