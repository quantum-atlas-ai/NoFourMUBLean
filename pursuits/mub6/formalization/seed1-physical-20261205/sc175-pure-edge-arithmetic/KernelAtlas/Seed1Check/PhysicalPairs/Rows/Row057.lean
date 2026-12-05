import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row057

private def oHint (j : Nat) : Nat := (if j < 474 then (if j < 467 then (if j < 387 then (if j < 385 then (if j = 384 then 0x99c40807cb005ef23fab36392878514cbd5 else 0) else (if j < 386 then (if j = 385 then 0x9e44c85fc9005e82479c34f9f86c6f463cc else 0) else (if j = 386 then 0xa0c527cfc1005c8383973c3a683070413cc else 0))) else (if j < 388 then (if j = 387 then 0xa643b833c4005a934fa733bd88346a3abd8 else 0) else (if j < 466 then (if j = 388 then 0x9c834723ff08dc13078b33b988788238ffa else 0) else (if j = 466 then 0xa9053857b4005f01dfc43a7b57fc48477df else 0)))) else (if j < 470 then (if j < 468 then (if j = 467 then 0xa68557afea075f0207943978b8286b3fbff else 0) else (if j < 469 then (if j = 468 then 0xa903d7c7d90add31fbb1343b18185a407ff else 0) else (if j = 469 then 0xae449817df05dc6227ab333cb8047335fff else 0))) else (if j < 472 then (if j < 471 then (if j = 470 then 0xacc6d7dbc9005d73079c407a87d8753a7e4 else 0) else (if j = 471 then 0xb306381fac005ae373b53cbe77d05d363de else 0)) else (if j < 473 then (if j = 472 then 0xa6448723ff121a83377333ba583cb02cfff else 0) else (if j = 473 then 0xa704671bdf0b1cb2cba73b3a07f0653dfff else 0))))) else (if j < 610 then (if j < 507 then (if j < 475 then (if j = 474 then 0xb2c46797d20b5973739d353e47f0752e7ff else 0) else (if j < 476 then (if j = 475 then 0xb385f737ca08db6357af3efca7a86533fff else 0) else (if j = 476 then 0xb3072773c8135d02679c3e7a279c7c39fff else 0))) else (if j < 608 then (if j = 507 then 0xd10fb9e135fe07739f08bd990f4c0116f39 else 0) else (if j < 609 then (if j = 608 then 0x642d6654d28f3ff8615373623d8e62245a1 else 0) else (if j = 609 then 0x60ecb6c0aa903ff8d54174226d4e662619f else 0)))) else (if j < 613 then (if j < 611 then (if j = 610 then 0x5ced970cdb97bff8090f731fbdf2792798d else 0) else (if j < 612 then (if j = 611 then 0x602d76c4d8913ff881217520fda26d2519b else 0) else (if j = 612 then 0x646d368cf98b7ff7f14874620dba4927da3 else 0))) else (if j < 616 then (if j < 615 then (if j = 613 then 0x5c6d674cfe99bff774f8701fbe2a612cd93 else 0) else (if j = 615 then 0x57ae1764dba43ff810c46e1eee1a8f27190 else 0)) else (if j < 617 then (if j = 616 then 0x5ead86e0d2977ff85d106e61bdb66a259a6 else 0) else (if j = 617 then 0x58ed2744a7993ff8512071a07db68428587 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 423 then (if j < 253 then (if j < 171 then (if j < 99 then (if j < 92 then (if j < 89 then (if j = 61 then 0x803ff6d9cdb9d61a5da264a7ae3d6a1fa6c else 0) else (if j < 90 then (if j = 89 then 0x80001849f2931d867e3576e62969d761e03 else 0) else (if j = 90 then 0x800018a5ce895e46fa3d7724f975bb65e1f else 0))) else (if j < 97 then (if j < 93 then (if j = 92 then 0x80001889e0929e66962479a61971cb641fc else 0) else (if j = 93 then 0x80001859e18cdd36e2457625793dc766e19 else 0)) else (if j < 98 then (if j = 97 then 0x800018b5fc9ddf25b5ff7da6f9a5f255de4 else 0) else (if j = 98 then 0x8000186de88bdcf6de437765a951c462622 else 0)))) else (if j < 159 then (if j < 102 then (if j < 101 then (if j = 99 then 0x800018b9fb9c9f359a0a7b6639ae00539f2 else 0) else (if j = 101 then 0x80001875f9999de6161e7ae65959ee5b9f9 else 0)) else (if j < 103 then (if j = 102 then 0x8000187dec91dda67a3279256949de5ea18 else 0) else (if j = 103 then 0x800018bdec98de861a127da60971e757e02 else 0))) else (if j < 169 then (if j < 164 then (if j = 159 then 0x803ff6e74752dee7add95bf55931a96899c else 0) else (if j = 164 then 0x803ff87b0e70e1f449e050b14919a98459c else 0)) else (if j < 170 then (if j = 169 then 0x80087f81d7006525f6737ce129f4d791e5d else 0) else (if j = 170 then 0x800eaffd9f03a6c5867f75a08a98d19ba39 else 0))))) else (if j < 223 then (if j < 195 then (if j < 174 then (if j = 171 then 0x80001f61780e65b612917ede99e0dc93a77 else 0) else (if j < 175 then (if j = 174 then 0x80001ebdfe0be5b5b6558060f9bceb84a82 else 0) else (if j = 175 then 0x80001ee5e309a346866484a1b90cda8d67f else 0))) else (if j < 217 then (if j < 202 then (if j = 195 then 0x80001a027f4163c5127982ea1551ec462f3 else 0) else (if j = 202 then 0x8000197e7747e3755e7b8269d579ea4aedf else 0)) else (if j < 222 then (if j = 217 then 0x803d15996e347ff9e1e94ce2c6afc42a292 else 0) else (if j = 222 then 0x803c8575d52f7ff985b54da066abd43028b else 0)))) else (if j < 232 then (if j < 229 then (if j < 228 then (if j = 223 then 0x803b9639a227bff97dd94ca176ebba32e7f else 0) else (if j = 228 then 0x803e15d1c52c3ff919d549207677ee32288 else 0)) else (if j < 231 then (if j = 229 then 0x803ff8bb435a25f399e175d0d8e1ecaa247 else 0) else (if j = 231 then 0x803ff7534e5aa7e409f575511916099e649 else 0))) else (if j < 245 then (if j < 242 then (if j = 232 then 0x803ff7af4a6aa72311eb7550e925e5a9a3d else 0) else (if j = 242 then 0x803a9ffda23ee3645e1544e57b5971b1982 else 0)) else (if j < 246 then (if j = 245 then 0x803acffd1a4c2494425e44a46be57ca399e else 0) else (if j = 246 then 0x803fff85384ee6643e3a4a244c459799d7c else 0)))))) else (if j < 287 then (if j < 261 then (if j < 256 then (if j < 254 then (if j = 253 then 0x8035fffd9b2da325462b4964db5555b2d93 else 0) else (if j < 255 then (if j = 254 then 0x8038effd7a38a3b546184aa4cb6963af989 else 0) else (if j = 255 then 0x803b2ffd0347e724f62f46641bd56aa819d else 0))) else (if j < 258 then (if j < 257 then (if j = 256 then 0x8036affd444023a4ae5648242b7968abda2 else 0) else (if j = 257 then 0x8030effd4e342475125650233b3d4aaedb2 else 0)) else (if j < 260 then (if j = 258 then 0x80364ffd323fa4155a394fe3eb6565a819d else 0) else (if j = 260 then 0x80315ffd513f22d4ea4a54e38b0d5ea81ae else 0)))) else (if j < 268 then (if j < 266 then (if j < 263 then (if j = 261 then 0x803d9ffce853a7040a5a43e46c5d819a59f else 0) else (if j = 263 then 0x80357ffcf748e534ba654ca39ba164a31b4 else 0)) else (if j < 267 then (if j = 266 then 0x80001ad26836e5151672862b452ddc446f3 else 0) else (if j = 267 then 0x80001b4a5837e504ee6c86aa5519d746f02 else 0))) else (if j < 271 then (if j < 269 then (if j = 268 then 0x80001a9a5d3ee535026e856aa529e6476ec else 0) else (if j = 269 then 0x80001b165932a5556a6885ea753dd2472fd else 0)) else (if j < 285 then (if j = 271 then 0x80001ae6583ba4a54e6282e97555e048300 else 0) else (if j = 285 then 0x803ff77158956c0d18756c242b357e831b6 else 0))))) else (if j < 321 then (if j < 314 then (if j < 290 then (if j < 288 then (if j = 287 then 0x80001a6e5640a4c5726483695559e44baed else 0) else (if j = 288 then 0x8000199a7245a4157e70822a3579f149ed8 else 0)) else (if j < 311 then (if j = 290 then 0x80001b363f3666857e53862a8539d8496ee else 0) else (if j = 311 then 0x8032169df984d05ffd4a6e9b0a01adb9d82 else 0))) else (if j < 317 then (if j < 316 then (if j = 314 then 0x80001796fb9512cdac2e6b687b186f702c8 else 0) else (if j = 316 then 0x800018c6aa9897d970e37fe65a58d96129c else 0)) else (if j < 320 then (if j = 317 then 0x80001896b29697aa3cbd7b665a88db5faa4 else 0) else (if j = 320 then 0x800018a69d93590931097e264a40f45da9c else 0)))) else (if j < 325 then (if j < 323 then (if j < 322 then (if j = 321 then 0x8000196e7698d98729628b24fa191b56281 else 0) else (if j = 322 then 0x800019627b971927955387e52a391f54287 else 0)) else (if j < 324 then (if j = 323 then 0x8000192e979b5838a4fd8525ba5cf958295 else 0) else (if j = 324 then 0x8000189aa09399197cf57ca5fa650259e9f else 0))) else (if j < 331 then (if j < 328 then (if j = 325 then 0x8000193e839898b7d1468665fa2d1453290 else 0) else (if j = 328 then 0x8000196e869ad828052986e5aa61174f691 else 0)) else (if j < 417 then (if j = 331 then 0x800019da679e17c6559492a4ca3d2f49a7a else 0) else (if j = 417 then 0x8000198271989827118088e5aa35334c686 else 0))))))) else (if j < 651 then (if j < 438 then (if j < 430 then (if j < 426 then (if j < 424 then (if j = 423 then 0x803ff9693093e879f1284225f90abf31ec3 else 0) else (if j < 425 then (if j = 424 then 0x803ff98d2f9ee6f941374667a972992faab else 0) else (if j = 425 then 0x803ffa293c932879c0fd4266492eb034ab7 else 0))) else (if j < 428 then (if j < 427 then (if j = 426 then 0x803ff968ffa6a489bd5847e7a9a6932e2a6 else 0) else (if j = 427 then 0x803ff974c9a7e5f9c56d45a7b97ea52eea3 else 0)) else (if j < 429 then (if j = 428 then 0x803ff8f4d4ada45981954768b9ae972b29e else 0) else (if j = 429 then 0x803ff9f91aa764b9513247a879e67b2e69f else 0)))) else (if j < 434 then (if j < 432 then (if j < 431 then (if j = 430 then 0x803ff9f8e8a62639754646e7d99e9731297 else 0) else (if j = 431 then 0x803ff940beb923990d934ba97a0e792c284 else 0)) else (if j < 433 then (if j = 432 then 0x803ff9e0dbaf6309a95b49285a027c2f692 else 0) else (if j = 433 then 0x803ff9a4d9b621c925834a69ba466c2ce80 else 0))) else (if j < 436 then (if j < 435 then (if j = 434 then 0x803ff9d0a6b32359718b47e90a02842fe82 else 0) else (if j = 435 then 0x803ffa00afbc2259117b4ae9da72612f274 else 0)) else (if j < 437 then (if j = 436 then 0x803ff8cc8fc3e15921d14a6a8a3e7028e85 else 0) else (if j = 437 then 0x803ff8ecb5c0202975b14ca9ba4e6829e87 else 0))))) else (if j < 581 then (if j < 577 then (if j < 575 then (if j < 439 then (if j = 438 then 0x803ff93871ca60a901ce4bea5a7a5f2e66e else 0) else (if j = 439 then 0x803ff91495caa038c1c74daaba965a2ca64 else 0)) else (if j < 576 then (if j = 575 then 0x80001536495fb418619549e7474ac84b69b else 0) else (if j = 576 then 0x80001452615e7499c55a41e8174ac64caaa else 0))) else (if j < 579 then (if j < 578 then (if j = 577 then 0x800015325e55f488d9834ae70752d047aa1 else 0) else (if j = 578 then 0x800015d64f5d7367b1a752e6f712c549696 else 0)) else (if j < 580 then (if j = 579 then 0x8000149e6e57f4b90d8047e8171ac848aad else 0) else (if j = 580 then 0x80001596694f74c7fdac51a7471ad2422a3 else 0)))) else (if j < 647 then (if j < 583 then (if j < 582 then (if j = 581 then 0x8000152a615fb3698d404a272736c04d6a0 else 0) else (if j = 582 then 0x8000166e4d5c72c799965a262716c447e8b else 0)) else (if j < 646 then (if j = 583 then 0x8000157e6b59b358ad725027b71abe466a5 else 0) else (if j = 646 then 0x800015464463b67881584a265726d94aaa4 else 0))) else (if j < 649 then (if j < 648 then (if j = 647 then 0x800013d27756f62a753e3fa7773ed74aab8 else 0) else (if j = 648 then 0x80001426864f76d9956244e7c716d844ac0 else 0)) else (if j < 650 then (if j = 649 then 0x800013f68859741b1d114367a716c34cabd else 0) else (if j = 650 then 0x8000155a5d5c3678a94e4c26b722d744eaf else 0)))))) else (if j < 687 then (if j < 674 then (if j < 654 then (if j < 652 then (if j = 651 then 0x8000160e4f617547518555a666d6d347a9d else 0) else (if j < 653 then (if j = 652 then 0x800015d25a573606f9b954a6f6d6dd40ea8 else 0) else (if j = 653 then 0x8000161a67547437a5995727870ec93daa7 else 0))) else (if j < 656 then (if j < 655 then (if j = 654 then 0x800015126762b51925344b6756f6c449ab3 else 0) else (if j = 655 then 0x8000148a8a59f14ac52b4828a752a345ec3 else 0)) else (if j < 672 then (if j = 656 then 0x8000154e795872587d914fe9673aad3a6c3 else 0) else (if j = 672 then 0x803ce02bff3a98f95b2474b2f7f4f41d798 else 0)))) else (if j < 680 then (if j < 676 then (if j < 675 then (if j = 674 then 0x803b4007b45299f97b0276b037d50a27783 else 0) else (if j = 675 then 0x803a5007c5545948ff1376b097ad1026785 else 0)) else (if j < 677 then (if j = 676 then 0x803ac007a45dd8796efe75ef87b13124f7d else 0) else (if j = 677 then 0x803b3007c74f9999b2f273ef77f11624393 else 0))) else (if j < 683 then (if j < 682 then (if j = 680 then 0x803c0007a05d18a967076dae17d92321fc1 else 0) else (if j = 682 then 0x8038f0075e7498f90afb766d3769492d774 else 0)) else (if j < 685 then (if j = 683 then 0x803a2007427998b94af773ec277d4a2eb84 else 0) else (if j = 685 then 0x803950075579584916f972ac3771592a38e else 0))))) else (if j < 754 then (if j < 743 then (if j < 741 then (if j < 715 then (if j = 687 then 0x803a5006fe8f1878cf08726ab7296332b89 else 0) else (if j = 715 then 0x803e0006bf9e9668774267292701642d7eb else 0)) else (if j < 742 then (if j = 741 then 0x803ff775598e6651e7b437abba45fe386f0 else 0) else (if j = 742 then 0x803e17dd257ca432c3ff352b0aa5e03f6f1 else 0))) else (if j < 752 then (if j < 744 then (if j = 743 then 0x803ff7e16191646177c030ac1a8e00376f6 else 0) else (if j = 744 then 0x803ff82559812371c3f331ea8a79e6432fa else 0)) else (if j < 753 then (if j = 752 then 0x803ff6f1538e26f247ba39abfa92062eeee else 0) else (if j = 753 then 0x803ff68d789b27b2137b3cac1a622a26ae9 else 0)))) else (if j < 758 then (if j < 756 then (if j < 755 then (if j = 754 then 0x803ff619ac96e852775244eafa3a3f28ac7 else 0) else (if j = 755 then 0x803ff7ad3284e4927fe8302d0b31f22f2ee else 0)) else (if j < 757 then (if j = 756 then 0x803ff6e18e86e6524fa83c6afada0e2dadc else 0) else (if j = 757 then 0x803ff7399e94a671b76f3aeb9a4a26326d3 else 0))) else (if j < 760 then (if j < 759 then (if j = 758 then 0x803ff8315481a451fbd731ebca9dea406e4 else 0) else (if j = 759 then 0x803ff7c1918523e1f3b238e99a6a193fecc else 0)) else (if j < 761 then (if j = 760 then 0x803ff6596e9267029b9e3c2c4aea1e20aea else 0) else (if j = 761 then 0x803ff649ca9ee7b1e33742aaba3254252cc else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 57 oHint uHint (57+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 57 oHint uHint (57+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 57 oHint uHint (57+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 57 oHint uHint (57+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 57 oHint uHint (57+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 57 oHint uHint (57+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 57 oHint uHint (57+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 57 oHint uHint (57+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 57 oHint uHint (57+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 57 oHint uHint (57+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 57 oHint uHint (57+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 57 oHint uHint (57+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 57 oHint uHint (57+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 57 oHint uHint (57+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 57 oHint uHint (57+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 57 oHint uHint (57+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 57 oHint uHint (57+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 57 oHint uHint (57+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 57 oHint uHint (57+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 57 oHint uHint (57+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 57 oHint uHint (57+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 57 oHint uHint (57+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 57 oHint uHint (57+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 57 oHint uHint (57+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 57 oHint uHint (57+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 57 oHint uHint (57+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 57 oHint uHint (57+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 57 oHint uHint (57+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 57 oHint uHint (57+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 57 oHint uHint (57+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 57 oHint uHint (57+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 57 oHint uHint (57+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 57 oHint uHint (57+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 57 oHint uHint (57+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 57 oHint uHint (57+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 57 oHint uHint (57+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 57 oHint uHint (57+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 57 oHint uHint (57+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 57 oHint uHint (57+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 57 oHint uHint (57+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 57 oHint uHint (57+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 57 oHint uHint (57+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 57 oHint uHint (57+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 57 oHint uHint (57+k)) 688 16 := by
  decide +kernel


private theorem pass704 :
    segment (fun k => checkPair 57 oHint uHint (57+k)) 704 16 := by
  decide +kernel


private theorem pass720 :
    segment (fun k => checkPair 57 oHint uHint (57+k)) 720 6 := by
  decide +kernel


theorem checked : Rows 57 58 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 (append_segment pass192 pass208)) (append_segment pass224 (append_segment pass240 pass256))) (append_segment (append_segment pass272 (append_segment pass288 pass304)) (append_segment pass320 (append_segment pass336 pass352))))) (append_segment (append_segment (append_segment (append_segment pass368 pass384) (append_segment pass400 (append_segment pass416 pass432))) (append_segment (append_segment pass448 (append_segment pass464 pass480)) (append_segment pass496 (append_segment pass512 pass528)))) (append_segment (append_segment (append_segment pass544 (append_segment pass560 pass576)) (append_segment pass592 (append_segment pass608 pass624))) (append_segment (append_segment pass640 (append_segment pass656 pass672)) (append_segment pass688 (append_segment pass704 pass720))))))

end Row057

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
