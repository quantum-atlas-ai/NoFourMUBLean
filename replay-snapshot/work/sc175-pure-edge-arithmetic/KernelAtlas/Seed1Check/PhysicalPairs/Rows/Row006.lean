import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row006

private def oHint (j : Nat) : Nat := (if j < 288 then (if j < 203 then (if j < 118 then (if j < 116 then (if j = 115 then 0xcb1f4b2594ef00138f01af5ce03ae64bf67 else 0) else (if j < 117 then (if j = 116 then 0xc8e06b599deac2d33ee3ab5cc006e654f62 else 0) else (if j = 117 then 0xc2615a999add0014bb1ab01a90c2ea55b3c else 0))) else (if j < 195 then (if j < 123 then (if j = 118 then 0xc5e23ad59ce440443b06b01ac006f156b5e else 0) else (if j = 123 then 0xc9e02a69a6ee4013cb11b29ca02ad949f7a else 0)) else (if j < 202 then (if j = 195 then 0xbdd1d006f775e4150fa57eadf9ee860edfb else 0) else (if j = 202 then 0xac919006a78b24e5e35e8aa7fb0a961a1a5 else 0)))) else (if j < 269 then (if j < 267 then (if j < 266 then (if j = 203 then 0xa6152006a193e356eb1a8be6aa62722a5bd else 0) else (if j = 266 then 0xcc0ff0af0e6325b37bf9737349d69e005fe else 0)) else (if j < 268 then (if j = 267 then 0xd2d071db055fe45303f96bf38936ac00634 else 0) else (if j = 268 then 0xc84f905eeb776543abdb80af2a22c5005d2 else 0))) else (if j < 286 then (if j < 271 then (if j = 269 then 0xc20f109ed66866a45fd77aed5af6c2005d4 else 0) else (if j = 271 then 0xcd51d0870069a3b467dd76701996ae00625 else 0)) else (if j < 287 then (if j = 286 then 0xb1935006b3926395af598de92a3e9e1cda3 else 0) else (if j = 287 then 0xbcd09006b780e4e51fa785aa0ae6c8075be else 0))))) else (if j < 448 then (if j < 444 then (if j < 290 then (if j < 289 then (if j = 288 then 0xb3d3f006c98623a5cb6c872b1a12881b5c7 else 0) else (if j = 289 then 0xa6d200067e96a4864f458f25ab7aa51ed79 else 0)) else (if j < 443 then (if j = 290 then 0xc38f90c2b376a63427cf822bdaf2ea005a9 else 0) else (if j = 443 then 0xa371b760d7e2a0ac50bc94930763ff70cf0 else 0))) else (if j < 446 then (if j < 445 then (if j = 444 then 0x9f7377e8cbeb1d3d407fa91086e3ff768d0 else 0) else (if j = 445 then 0xa3722814c4e6dc8c6ccc9ad2f6ebff754e6 else 0)) else (if j < 447 then (if j = 446 then 0xa2f1c84883e75ddcc8d098d3770fff738e4 else 0) else (if j = 447 then 0x9eb2a744eaed5eec4ca296113747ff764f9 else 0)))) else (if j < 504 then (if j < 457 then (if j < 456 then (if j = 448 then 0x9c33c7e8a9f11c8d4892a250875bff76ccc else 0) else (if j = 456 then 0x9e72e82cb8f11a8c74c59891b6fbff798ed else 0)) else (if j < 503 then (if j = 457 then 0x9e73c7b4d5e95c8ce4ac9f91379bff74cc4 else 0) else (if j = 503 then 0xa72fd7a894e1217be50284d59777ff6e90b else 0))) else (if j < 506 then (if j < 505 then (if j = 504 then 0xa270f79ca8eadf8be0ea8713f75bff7350e else 0) else (if j = 505 then 0xa1f1f768b0e5208c78d08e9367f7ff6f4e4 else 0)) else (if j < 507 then (if j = 506 then 0xa2f20738dce2204c00de8b13a807ff6f8e7 else 0) else (if j = 507 then 0xa3b164c990cf2399ad697a93683bff6e921 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 433 then (if j < 248 then (if j < 83 then (if j < 16 then (if j < 13 then (if j < 11 then (if j = 10 then 0x800016de556b6148760f9b1f358a517be04 else 0) else (if j < 12 then (if j = 11 then 0x800017223869220965de979fe576557e5fe else 0) else (if j = 12 then 0x8000171ddd7920197215965e255e6480e0d else 0))) else (if j < 14 then (if j = 13 then 0x80001609dc8ae0d8c235975c05ce7080204 else 0) else (if j < 15 then (if j = 14 then 0x8000179a8e6a9fb85dcba1e0d54a4a789f3 else 0) else (if j = 15 then 0x800016de2384dfb8a5e99e1db592697c9f3 else 0)))) else (if j < 20 then (if j < 18 then (if j = 16 then 0x8000180626759c98a20b9fdfa4fa567b60b else 0) else (if j < 19 then (if j = 18 then 0x800014816c76ec2a12567cd6d776a484a0f else 0) else (if j = 19 then 0x80001421dd7dec2a15de7217379aa58f202 else 0))) else (if j < 23 then (if j = 20 then 0x80001445ec72ec5966197716f762aa8a60f else 0) else (if j < 25 then (if j = 23 then 0x80001446148ea918c5dc6f56d7d2a38e609 else 0) else (if j = 25 then 0x800015661c7de73951cb6f18078e978fe0e else 0))))) else (if j < 104 then (if j < 86 then (if j < 84 then (if j = 83 then 0x80001696795de4e895f0966075da4c7a9fb else 0) else (if j < 85 then (if j = 84 then 0x800016961163e68955f88d1f7602607da06 else 0) else (if j = 85 then 0x8000176a4965e4b935a794a115ba597a5f3 else 0))) else (if j < 87 then (if j = 86 then 0x8000184a41629f88d5ef9c2144fe4f7a60b else 0) else (if j < 88 then (if j = 87 then 0x800019262e779cc95587946175c64876e09 else 0) else (if j = 88 then 0x800016822085237825e88e1e36b25877a05 else 0)))) else (if j < 110 then (if j < 106 then (if j = 104 then 0x8036f805e4f3569455df5f20cffd2871587 else 0) else (if j < 108 then (if j = 106 then 0x8000156d9c802c88e6086f5747eeab84a1a else 0) else (if j = 108 then 0x800014921e80abb941b06d57c79aaf8ea05 else 0))) else (if j < 172 then (if j < 111 then (if j = 110 then 0x80001609b97fa7b8de12731847be988461b else 0) else (if j = 111 then 0x800015b23286270839c76d5867aa9d8c611 else 0)) else (if j < 206 then (if j = 172 then 0x8007fc2e6b006bb52e7a62a7f40a598168b else 0) else (if j = 206 then 0x803905f15162204ffdae5bd7c669d8e8204 else 0)))))) else (if j < 374 then (if j < 305 then (if j < 299 then (if j < 262 then (if j = 248 then 0x803ffd8c6bbee75758f4e30738fa82a2cc5 else 0) else (if j < 264 then (if j = 262 then 0x803fff00a093e9466926dc8769f2669fcc1 else 0) else (if j = 264 then 0x80392ffd565fa5136dfecc8e39c64991ceb else 0))) else (if j < 300 then (if j = 299 then 0x800017da2985487cb21e8ea597e1679bd98 else 0) else (if j < 302 then (if j = 300 then 0x800036ce0693801ed24c90a5278d729f190 else 0) else (if j = 302 then 0x800017ce2980499cb6228fe517b96d9e995 else 0)))) else (if j < 336 then (if j < 333 then (if j = 305 then 0x8000169e128a09fd1a3f8f2597b1789a995 else 0) else (if j < 335 then (if j = 333 then 0x80001749f28a068e2e2791e5678d5d9dda4 else 0) else (if j = 335 then 0x8002f7b62b82c01eca3192252765639eda6 else 0))) else (if j < 372 then (if j = 336 then 0x800816be0590c01ea2678e6487618c979b4 else 0) else (if j < 373 then (if j = 372 then 0x803ce4b6299e5c5ffc69add8768ef1565e1 else 0) else (if j = 373 then 0x803ff49208af995fb093af17067b26575be else 0))))) else (if j < 426 then (if j < 420 then (if j < 375 then (if j = 374 then 0x803853f65e911b1ffcaca4d866fed25f9e2 else 0) else (if j < 415 then (if j = 375 then 0x803ff552599d972f688ca996b67b25585d7 else 0) else (if j = 415 then 0x803ff459a4a21ca93aafdf9c46ca2593ca1 else 0))) else (if j < 421 then (if j = 420 then 0x80001ab22794dc8459f0a56785aece6f904 else 0) else (if j < 424 then (if j = 421 then 0x8000196e6b8b0fa851f8a52775c2c16c516 else 0) else (if j = 424 then 0x80001872d2826c64d116a7a86756a450928 else 0)))) else (if j < 429 then (if j < 427 then (if j = 426 then 0x800018c69c90e855511ca468974a975093f else 0) else (if j < 428 then (if j = 427 then 0x80001972969ea9342cfca768d732ae4bd32 else 0) else (if j = 428 then 0x800018c2a69ea7f3b148a56916fea351536 else 0))) else (if j < 431 then (if j < 430 then (if j = 429 then 0x800018a28480aa762528a2e7c77e9352d43 else 0) else (if j = 430 then 0x80001966748deb053505a5e7f76aab4e133 else 0)) else (if j < 432 then (if j = 431 then 0x8000184e589f28a4d15fa028971a9e53548 else 0) else (if j = 432 then 0x8000192a4a9227164128a0a7d7768e51d54 else 0))))))) else (if j < 559 then (if j < 453 then (if j < 439 then (if j < 436 then (if j < 434 then (if j = 433 then 0x800018b64e8966e5dd7f9ee7874e8a58154 else 0) else (if j < 435 then (if j = 434 then 0x800019b63894e6f52d53a2e7874e9e52546 else 0) else (if j = 435 then 0x80001919fd92a786496e9d67276a8f55d5c else 0))) else (if j < 437 then (if j = 436 then 0x8000189e52b16503e17a9fe926da9d5354f else 0) else (if j < 438 then (if j = 437 then 0x8000184643a923d5756f9c69070e8854962 else 0) else (if j = 438 then 0x800018f9feb0e414f9849c28470e9554163 else 0)))) else (if j < 450 then (if j < 442 then (if j = 439 then 0x8000186617a324e535aa9ae807128b59163 else 0) else (if j < 449 then (if j = 442 then 0x803ce43244abd4affcb8a696c6ab215f5bc else 0) else (if j = 449 then 0x803ff62a00b1169b6172a55766d7335d19f else 0))) else (if j < 451 then (if j = 450 then 0x803ff4d65da7d58f689ba31726e34057db7 else 0) else (if j < 452 then (if j = 451 then 0x803ff4c5feb3d74d912ca896c6ef355ad9f else 0) else (if j = 452 then 0x803ff59e15a79b6e08aca698a6d72053dc4 else 0))))) else (if j < 538 then (if j < 512 then (if j < 454 then (if j = 453 then 0x803ff4da02a45b5d0d3dad16b6ef0e599bc else 0) else (if j < 455 then (if j = 454 then 0x803ff59656a5126cb15ea315a6e3395f5b4 else 0) else (if j = 455 then 0x803ff59a34b391ab859f9e56a74b4d5f188 else 0))) else (if j < 536 then (if j = 512 then 0x803984d7cf6bddbba48967fff55d865b21c else 0) else (if j < 537 then (if j = 536 then 0x803ff0be6fb41bc8ee98cc5306c20f63a58 else 0) else (if j = 537 then 0x80001ada698dce3a01489267d8b134a4d44 else 0)))) else (if j < 541 then (if j < 539 then (if j = 538 then 0x80001992298916299d879526785d55a1152 else 0) else (if j < 540 then (if j = 539 then 0x8000195e03a25699615b9965989d47a2d48 else 0) else (if j = 540 then 0x800019526f9f9339353d96a688e13ca293f else 0))) else (if j < 556 then (if j < 542 then (if j = 541 then 0x800018c9dc98d8b9d58f996518595ca294b else 0) else (if j = 542 then 0x800018122aa01ab939589b25288154a094b else 0)) else (if j < 557 then (if j = 556 then 0x8000186e2e8a9a6a395999e5e84154a194d else 0) else (if j = 557 then 0x8000184a7d95536a0565966648c14da3d35 else 0)))))) else (if j < 673 then (if j < 640 then (if j < 637 then (if j < 618 then (if j = 559 then 0x800016e2599d997a31549ba5388d56a3536 else 0) else (if j < 636 then (if j = 618 then 0x8000192e186759e7927da12b2391fb5fe6c else 0) else (if j = 636 then 0x8035561a214e7ff779479017d33f88811e2 else 0))) else (if j < 638 then (if j = 637 then 0x80367671f858fff7f91290d752d7af80ddc else 0) else (if j < 639 then (if j = 638 then 0x80341646234c7ff7a1368b17e3ef747e1e9 else 0) else (if j = 639 then 0x803445ee2046bff7f94f8d5853eb667e9e6 else 0)))) else (if j < 643 then (if j < 641 then (if j = 640 then 0x8036069de74e3ff899198b97737ba37e1df else 0) else (if j < 642 then (if j = 641 then 0x8036b5edf0517ff881369257c3079a7fddb else 0) else (if j = 642 then 0x803776a9ea46bff7e5608ed7c2afb6829da else 0))) else (if j < 645 then (if j = 643 then 0x80386695b5567ff8d5219217627fcf809d0 else 0) else (if j < 671 then (if j = 645 then 0x8035d6e20b437ff77d568997d3639a805e5 else 0) else (if j = 671 then 0x803ff8e1839533c6c50149eada66034be5a else 0))))) else (if j < 684 then (if j < 679 then (if j < 674 then (if j = 673 then 0x80001cc6a626a284de30cea1e38a2a62212 else 0) else (if j < 677 then (if j = 674 then 0x80001aaab53fdfe57643c4e2a3be2064e21 else 0) else (if j = 677 then 0x80001c2eaa2bdfd51659cda243822260e21 else 0))) else (if j < 680 then (if j = 679 then 0x80001bc2842ea1b5ce43c561a3da2f63220 else 0) else (if j < 683 then (if j = 680 then 0x80001e127b17e1d48a64d1e1c34a305e621 else 0) else (if j = 683 then 0x80001a6294495f657659c1a283ae2664e2f else 0)))) else (if j < 713 then (if j < 707 then (if j = 684 then 0x80013ffe3b0465645651d120f36e405f215 else 0) else (if j < 709 then (if j = 707 then 0x8035d5a21e58fff77141949762cb98831de else 0) else (if j = 709 then 0x8037d5a9e456fff83d4f9617525fb8831d4 else 0))) else (if j < 715 then (if j < 714 then (if j = 713 then 0x80001f42491a24e35e60d1a182fa465f222 else 0) else (if j = 714 then 0x80093ffe0e0c66c4923bc120a46e3965606 else 0)) else (if j < 718 then (if j = 715 then 0x80001bb24642a0553274c321e3923462a35 else 0) else (if j = 718 then 0x80001e55f72963a47a7ac8e153564760a2d else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 6 oHint uHint (6+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 6 oHint uHint (6+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 6 oHint uHint (6+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 6 oHint uHint (6+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 6 oHint uHint (6+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 6 oHint uHint (6+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 6 oHint uHint (6+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 6 oHint uHint (6+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 6 oHint uHint (6+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 6 oHint uHint (6+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 6 oHint uHint (6+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 6 oHint uHint (6+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 6 oHint uHint (6+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 6 oHint uHint (6+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 6 oHint uHint (6+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 6 oHint uHint (6+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 6 oHint uHint (6+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 6 oHint uHint (6+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 6 oHint uHint (6+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 6 oHint uHint (6+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 6 oHint uHint (6+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 6 oHint uHint (6+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 6 oHint uHint (6+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 6 oHint uHint (6+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 6 oHint uHint (6+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 6 oHint uHint (6+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 6 oHint uHint (6+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 6 oHint uHint (6+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 6 oHint uHint (6+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 6 oHint uHint (6+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 6 oHint uHint (6+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 6 oHint uHint (6+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 6 oHint uHint (6+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 6 oHint uHint (6+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 6 oHint uHint (6+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 6 oHint uHint (6+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 6 oHint uHint (6+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 6 oHint uHint (6+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 6 oHint uHint (6+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 6 oHint uHint (6+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 6 oHint uHint (6+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 6 oHint uHint (6+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 6 oHint uHint (6+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 6 oHint uHint (6+k)) 688 16 := by
  decide +kernel


private theorem pass704 :
    segment (fun k => checkPair 6 oHint uHint (6+k)) 704 16 := by
  decide +kernel


private theorem pass720 :
    segment (fun k => checkPair 6 oHint uHint (6+k)) 720 16 := by
  decide +kernel


private theorem pass736 :
    segment (fun k => checkPair 6 oHint uHint (6+k)) 736 16 := by
  decide +kernel


private theorem pass752 :
    segment (fun k => checkPair 6 oHint uHint (6+k)) 752 16 := by
  decide +kernel


private theorem pass768 :
    segment (fun k => checkPair 6 oHint uHint (6+k)) 768 9 := by
  decide +kernel


theorem checked : Rows 6 7 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment pass144 (append_segment pass160 pass176)))) (append_segment (append_segment (append_segment pass192 (append_segment pass208 pass224)) (append_segment pass240 (append_segment pass256 pass272))) (append_segment (append_segment pass288 (append_segment pass304 pass320)) (append_segment pass336 (append_segment pass352 pass368))))) (append_segment (append_segment (append_segment (append_segment pass384 (append_segment pass400 pass416)) (append_segment pass432 (append_segment pass448 pass464))) (append_segment (append_segment pass480 (append_segment pass496 pass512)) (append_segment pass528 (append_segment pass544 pass560)))) (append_segment (append_segment (append_segment pass576 (append_segment pass592 pass608)) (append_segment pass624 (append_segment pass640 pass656))) (append_segment (append_segment pass672 (append_segment pass688 pass704)) (append_segment (append_segment pass720 pass736) (append_segment pass752 pass768))))))

end Row006

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
