import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row060

private def oHint (j : Nat) : Nat := (if j < 160 then (if j < 152 then (if j < 142 then (if j < 129 then (if j = 128 then 0x5d77732a52ffef12e53f02ade8b2ff6ee38 else 0) else (if j < 130 then (if j = 129 then 0x60b7e38e42fff1825d31042b19830e69234 else 0) else (if j = 130 then 0x52b633125efe2f51699d006e97b2de80a52 else 0))) else (if j < 143 then (if j = 142 then 0x7f48edda012bcb268fae7b7ff2bcbda3a22 else 0) else (if j < 151 then (if j = 143 then 0x79080e95e21ecb76efbb7e3ff290a2b85eb else 0) else (if j = 151 then 0x83c89df9d02b88d74bcf813ff2e4b3a99f3 else 0)))) else (if j < 155 then (if j < 153 then (if j = 152 then 0x52b414a25afa2e408996006e578ab28028f else 0) else (if j < 154 then (if j = 153 then 0x58f5f47a40fa7140818c006c38d2d27b652 else 0) else (if j = 154 then 0x55f025d62fe76cd005f80fac978a8b88a71 else 0))) else (if j < 157 then (if j < 156 then (if j = 155 then 0x542e76324cde6ba005fb16ab2712698a2a6 else 0) else (if j = 156 then 0x5568a76a21c326e006902b6ab64a2d9529c else 0)) else (if j < 158 then (if j = 157 then 0x53eb368629d2a950065e222bc67a5793282 else 0) else (if j = 158 then 0x4eefc55a59e4eb80060c106d0692748e6a7 else 0))))) else (if j < 198 then (if j < 163 then (if j < 161 then (if j = 160 then 0x5836440629feb1e0a19c006c78cf007c21d else 0) else (if j < 162 then (if j = 161 then 0x546c366240d8aaf0061d1e2aa6de6e8c690 else 0) else (if j = 162 then 0x552d761637d7ac00062d1caad72a738f26f else 0))) else (if j < 196 then (if j < 164 then (if j = 163 then 0x5269e6e243c6a8100670272a662a37952b0 else 0) else (if j = 164 then 0x56a9676234c5e840065f28a986aa3f90aa0 else 0)) else (if j < 197 then (if j = 196 then 0x830a1d520d3848b72f8e78bff324f198a0a else 0) else (if j = 197 then 0x80c8cd4e01308e16579a7bfff2e0c49da28 else 0)))) else (if j < 201 then (if j < 199 then (if j = 198 then 0x874a3ce22b33cd56538978bff374e195a12 else 0) else (if j < 200 then (if j = 199 then 0x7fc8cd99fa2b4d26e7927c7ff31cc5ab1e0 else 0) else (if j = 200 then 0x82c7edb5da254e9677c8823ff2fc98ac1fb else 0))) else (if j < 205 then (if j < 204 then (if j = 201 then 0x7fc95e121622cac6e7a17afff324c3ae5d9 else 0) else (if j = 204 then 0x7cc80ea9bf1e8957dbc281fff2e4a8bfda3 else 0)) else (if j < 206 then (if j = 205 then 0x860a0d9a092fc8072faf7b7ff350daa09ed else 0) else (if j = 206 then 0x8cca1c89f43ccc46eb9b7e3ff3bcde96de7 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 410 then (if j < 380 then (if j < 298 then (if j < 241 then (if j < 222 then (if j < 219 then (if j = 78 then 0x803ff5f60fc4a119dcdc866301d1c487f60 else 0) else (if j = 219 then 0x8000194ecd7c21c5417e939ab4f62f63712 else 0)) else (if j < 226 then (if j = 222 then 0x8000182ada65a836117a905b05063062f17 else 0) else (if j < 228 then (if j = 226 then 0x80001953076a2325f945945ba4aa2263b1f else 0) else (if j = 228 then 0x800018c2e06a2675059990da45163c6071a else 0)))) else (if j < 293 then (if j < 251 then (if j = 241 then 0x8037655d398bdc8753a26fd63551f963fff else 0) else (if j = 251 then 0x803ff02b2884b8f659917095fae3e24cd0f else 0)) else (if j < 295 then (if j = 293 then 0x800017d120a6a518b1d593979875d149f22 else 0) else (if j < 297 then (if j = 295 then 0x800017a13ca4a868cd8d9057c849d650319 else 0) else (if j = 297 then 0x800017416fa72838e5668dd7585dd754f13 else 0))))) else (if j < 333 then (if j < 305 then (if j < 300 then (if j = 298 then 0x800016f539aba649859590969871d24ef2b else 0) else (if j = 300 then 0x800016f93ca85e1a4df291170861db4bf29 else 0)) else (if j < 306 then (if j = 305 then 0x800016196da021ca85cf8d96d82de651b26 else 0) else (if j < 332 then (if j = 306 then 0x8000166551aa94bc2e198e573829e54eb2c else 0) else (if j = 332 then 0x800017657a9aa3b9fd878c97e81ddf54f17 else 0)))) else (if j < 336 then (if j < 334 then (if j = 333 then 0x800016953fa6e10b3da08e56a825da5033b else 0) else (if j = 334 then 0x8000163d7999642ae9948b5727ede954f2b else 0)) else (if j < 349 then (if j = 336 then 0x800015cd67a6d7fd05ca8b16580de45433a else 0) else (if j < 379 then (if j = 349 then 0x800de5322b9858cffc99801cb78df571e98 else 0) else (if j = 379 then 0x800019c27084d9c5222994a7b7f96861a46 else 0)))))) else (if j < 395 then (if j < 390 then (if j < 382 then (if j < 381 then (if j = 380 then 0x800019da9a6eddf53a0a98e887cd705b243 else 0) else (if j = 381 then 0x80001a1abc81dbf3fdf997a8a7d95e6163c else 0)) else (if j < 383 then (if j = 382 then 0x800019dea485da2569d29168980d7063a2e else 0) else (if j < 389 then (if j = 383 then 0x800019d6d7721fa495ce97e9a7cd6d5ce33 else 0) else (if j = 389 then 0x80001906537f1b15b6539327a7fd6d5f650 else 0)))) else (if j < 392 then (if j < 391 then (if j = 390 then 0x8000192a5a63e0f65e2a98e7e7e17e56e4d else 0) else (if j = 391 then 0x8000191ea783dca43e2a936927ed5961e44 else 0)) else (if j < 393 then (if j = 392 then 0x8000180a65801e95525c9268380d646024c else 0) else (if j < 394 then (if j = 393 then 0x800018e27a6ae2852a359a6847dd6858e4f else 0) else (if j = 394 then 0x8000197e47735e16461d9667380d7a5ce42 else 0))))) else (if j < 405 then (if j < 397 then (if j < 396 then (if j = 395 then 0x800018fa5e919a14de468f6798415f6763e else 0) else (if j = 396 then 0x8000190680805b95e60d902888157461639 else 0)) else (if j < 403 then (if j = 397 then 0x800019228a6322c56e1d972888157b5aa30 else 0) else (if j < 404 then (if j = 403 then 0x8000183a4f6f2776b5bc7ea637e9b7861d9 else 0) else (if j = 404 then 0x800018da777126365d8b80a637f9bb7ede6 else 0)))) else (if j < 407 then (if j < 406 then (if j = 405 then 0x8000188e727c60e609e48227d80d987cded else 0) else (if j = 406 then 0x800019529680e0a531b585a778219276dfd else 0)) else (if j < 408 then (if j = 407 then 0x800018765b7fa575e9b282660821a2815e7 else 0) else (if j < 409 then (if j = 408 then 0x800018564c822155b214836768098881deb else 0) else (if j = 409 then 0x8000194a3e6ba3870dc082a65805ba831c9 else 0))))))) else (if j < 437 then (if j < 426 then (if j < 415 then (if j < 412 then (if j < 411 then (if j = 410 then 0x800019ca6a6da246bd9183e64821bf7c5d3 else 0) else (if j = 411 then 0x800019925c7d9dd5e1f087a78829917b5e1 else 0)) else (if j < 413 then (if j = 412 then 0x800018f63d799df6a2178427d81598809d3 else 0) else (if j < 414 then (if j = 413 then 0x800018e65e8f9bb52a268768284d747a5f1 else 0) else (if j = 414 then 0x80001886207b63f73dbe7fe5a851bc861bf else 0)))) else (if j < 423 then (if j < 421 then (if j = 415 then 0x80001926387e6466e5817ea4d899c783dbb else 0) else (if j = 421 then 0x8000153d889d826ba3a5565e279620d516a else 0)) else (if j < 424 then (if j = 423 then 0x803477a3ff5ee0f56536833457d17d78d5a else 0) else (if j < 425 then (if j = 424 then 0x803416dbff5822a575648434f7e1767954d else 0) else (if j = 425 then 0x803537b7ff5aa036012782f627d57073d5f else 0))))) else (if j < 431 then (if j < 428 then (if j < 427 then (if j = 426 then 0x8036077fff5c1fc6053585b6b7c9777653d else 0) else (if j = 427 then 0x8035d7e3ff63dfd56923863677c17276d44 else 0)) else (if j < 429 then (if j = 428 then 0x8035478fff5e6124c16485b597c5777c537 else 0) else (if j < 430 then (if j = 429 then 0x80359717ff5460b66947853737d97174141 else 0) else (if j = 430 then 0x8035b78fff5c6075d53185f757cd6874547 else 0)))) else (if j < 433 then (if j < 432 then (if j = 431 then 0x8035e6fbff5ee165695788b767c96b78928 else 0) else (if j = 432 then 0x8037a7efff5c1d36d110877967b56f70130 else 0)) else (if j < 434 then (if j = 433 then 0x8036779fff4c9f460d71867867c16d78124 else 0) else (if j < 436 then (if j = 434 then 0x8037585fff555da5d14886b927a96575d2e else 0) else (if j = 436 then 0x803797abff64dee4e15d88f847b16d7a915 else 0)))))) else (if j < 697 then (if j < 658 then (if j < 631 then (if j < 630 then (if j = 437 then 0x8038c787ff645cd641338a39d7ad7174d0c else 0) else (if j = 630 then 0x800019ed2754250816c0a35314b65c8ee7d else 0)) else (if j < 634 then (if j = 631 then 0x80001b010f3928d99661a611a4a66f8da81 else 0) else (if j < 635 then (if j = 634 then 0x80001a4d9b676237c6209a97f5be5b7a666 else 0) else (if j = 635 then 0x80001b091a69e517ca399e9785666a75a77 else 0)))) else (if j < 690 then (if j < 689 then (if j = 658 then 0x8039953dd86610cffe318c65c364dac7ea4 else 0) else (if j = 689 then 0x80001b713d6f625835f8a096f5b65a7aa5f else 0)) else (if j < 691 then (if j = 690 then 0x80001a31277a23082a2ba058555e5576a75 else 0) else (if j < 692 then (if j = 691 then 0x800019ed847161177e4b9bd8e57a5477e73 else 0) else (if j = 692 then 0x80001ba505749fb84a33a597856e4c77a6e else 0))))) else (if j < 769 then (if j < 763 then (if j < 711 then (if j = 697 then 0x80001ba9255fa1585647a016a59e5f78e6f else 0) else (if j = 711 then 0x803ffd4d3d5ca3a4ca946d7196751f9c209 else 0)) else (if j < 764 then (if j = 763 then 0x803eeffdc021a4f4425c65afe709369aa0e else 0) else (if j < 765 then (if j = 764 then 0x80372ffe11086324ca6c682c075179969ff else 0) else (if j = 765 then 0x8033fffe190a24c4e23b69a997a589961fb else 0)))) else (if j < 772 then (if j < 770 then (if j = 769 then 0x803fff558731a0847ebb67f1c699339e5f9 else 0) else (if j = 770 then 0x803ffce16f549ec566c567b1e645449c602 else 0)) else (if j < 775 then (if j = 772 then 0x803ffef9a52e20b55e8465efa73d35a3de1 else 0) else (if j < 776 then (if j = 775 then 0x803ffe4d9552a273da726a6fb6c11aa3a07 else 0) else (if j = 776 then 0x803ffea1c935de34aaae607076bd4aa0a01 else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 60 oHint uHint (60+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 60 oHint uHint (60+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 60 oHint uHint (60+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 60 oHint uHint (60+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 60 oHint uHint (60+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 60 oHint uHint (60+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 60 oHint uHint (60+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 60 oHint uHint (60+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 60 oHint uHint (60+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 60 oHint uHint (60+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 60 oHint uHint (60+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 60 oHint uHint (60+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 60 oHint uHint (60+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 60 oHint uHint (60+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 60 oHint uHint (60+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 60 oHint uHint (60+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 60 oHint uHint (60+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 60 oHint uHint (60+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 60 oHint uHint (60+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 60 oHint uHint (60+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 60 oHint uHint (60+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 60 oHint uHint (60+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 60 oHint uHint (60+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 60 oHint uHint (60+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 60 oHint uHint (60+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 60 oHint uHint (60+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 60 oHint uHint (60+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 60 oHint uHint (60+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 60 oHint uHint (60+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 60 oHint uHint (60+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 60 oHint uHint (60+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 60 oHint uHint (60+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 60 oHint uHint (60+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 60 oHint uHint (60+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 60 oHint uHint (60+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 60 oHint uHint (60+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 60 oHint uHint (60+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 60 oHint uHint (60+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 60 oHint uHint (60+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 60 oHint uHint (60+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 60 oHint uHint (60+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 60 oHint uHint (60+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 60 oHint uHint (60+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 60 oHint uHint (60+k)) 688 16 := by
  decide +kernel


private theorem pass704 :
    segment (fun k => checkPair 60 oHint uHint (60+k)) 704 16 := by
  decide +kernel


private theorem pass720 :
    segment (fun k => checkPair 60 oHint uHint (60+k)) 720 3 := by
  decide +kernel


theorem checked : Rows 60 61 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 (append_segment pass192 pass208)) (append_segment pass224 (append_segment pass240 pass256))) (append_segment (append_segment pass272 (append_segment pass288 pass304)) (append_segment pass320 (append_segment pass336 pass352))))) (append_segment (append_segment (append_segment (append_segment pass368 pass384) (append_segment pass400 (append_segment pass416 pass432))) (append_segment (append_segment pass448 (append_segment pass464 pass480)) (append_segment pass496 (append_segment pass512 pass528)))) (append_segment (append_segment (append_segment pass544 (append_segment pass560 pass576)) (append_segment pass592 (append_segment pass608 pass624))) (append_segment (append_segment pass640 (append_segment pass656 pass672)) (append_segment pass688 (append_segment pass704 pass720))))))

end Row060

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
