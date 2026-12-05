import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row078

private def oHint (j : Nat) : Nat := (if j < 491 then (if j < 213 then (if j < 210 then (if j < 208 then (if j = 207 then 0x7e80a26ff86a4017cbde33bd91a5ba54bdc else 0) else (if j < 209 then (if j = 208 then 0x810042bbeb6602b727e9287ff1d1a8567e5 else 0) else (if j = 209 then 0x81428283da730017c3d440fc0189cf58ba2 else 0))) else (if j < 211 then (if j = 210 then 0x8540827fe46b8246f3fb323ff19db655bbe else 0) else (if j < 212 then (if j = 211 then 0x87c012bfda6482d753f2323da215d24dfc8 else 0) else (if j = 212 then 0x8d4172c7b5680616abfc2abff269bc537ac else 0)))) else (if j < 488 then (if j < 214 then (if j = 213 then 0x8d4212d7ba6dc336c7ff393e01e5de5538a else 0) else (if j < 487 then (if j = 214 then 0x9502e3a39664c506b3ff29bd6305db52399 else 0) else (if j = 487 then 0xba9a38b14dffe396bcb0255739eb458b607 else 0))) else (if j < 489 then (if j = 488 then 0xb75a085557ffe2d700b82bd619bf448f5f9 else 0) else (if j < 490 then (if j = 489 then 0xb9db786142ffe2a6e4d32858096b468a210 else 0) else (if j = 490 then 0xbc1ac88924ffe5e7409c28d66a1b4a8a1f9 else 0))))) else (if j < 497 then (if j < 494 then (if j < 492 then (if j = 491 then 0xb95bd7b952ffe3d728ca2cd7094b5b8820a else 0) else (if j < 493 then (if j = 492 then 0xb9dbf80547ffe176d4fe2a97a947528d1ff else 0) else (if j = 493 then 0xbc5c086123ffe426fcd527d719e34b8c9f5 else 0))) else (if j < 495 then (if j = 494 then 0xbedc78252affe3c6dcec2598099b5f87e00 else 0) else (if j < 496 then (if j = 495 then 0xbddb681d32ffe5671cbd28165a0b5d891f1 else 0) else (if j = 496 then 0xc0da98cd18ffe4b6dcc522568a7b528d5e3 else 0)))) else (if j < 500 then (if j < 498 then (if j = 497 then 0xbb5b57dd33ffe4074cd52d55d9cf5b8d5e6 else 0) else (if j < 499 then (if j = 498 then 0xbd9d67ed0dffe5873cdf2ad819835a84205 else 0) else (if j = 499 then 0xc21c6890f2ffe62714d523d7ea1f5886df3 else 0))) else (if j < 501 then (if j = 500 then 0xbf5d67851fffe5c748e32ad7199b72839f8 else 0) else (if j < 510 then (if j = 501 then 0xbfdca7fd02ffe71768c52a965a2361869e9 else 0) else (if j = 510 then 0xcff5744ab31bbffb2d050ff0800bfbcd986 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 507 then (if j < 272 then (if j < 246 then (if j < 168 then (if j < 165 then (if j < 107 then (if j = 105 then 0x80001581f67c26f93df94e5d47aa6794254 else 0) else (if j < 108 then (if j = 107 then 0x800016662276e43905e4599fc7224f90e47 else 0) else (if j = 108 then 0x800015da187a6588f9f156de77a2588fa43 else 0))) else (if j < 166 then (if j = 165 then 0x800018f50f5fe598f69f58e883a27a99650 else 0) else (if j < 167 then (if j = 166 then 0x800017b1536065f98a804d27b4567b9d64d else 0) else (if j = 167 then 0x8000166d8e6226d9ea694b66b4a279a323c else 0)))) else (if j < 238 then (if j < 172 then (if j = 168 then 0x80001581d15a677a4a5e436604ee84a5a40 else 0) else (if j < 191 then (if j = 172 then 0x80325ffdc33fa5f40dd9b89535c28b865b3 else 0) else (if j = 191 then 0x8038f5ed5d59e09ffdba4e58f889b8e85bf else 0))) else (if j < 244 then (if j < 242 then (if j = 238 then 0x801387821ef30ad1b3211128f006f3ccb02 else 0) else (if j = 242 then 0x80001a90dd5ca4583aba60293316829325a else 0)) else (if j < 245 then (if j = 244 then 0x800017fd4763a539628252e7944a7b9a648 else 0) else (if j = 245 then 0x8000190d1762a4c8ca9f54a8b3fa7898a4d else 0))))) else (if j < 256 then (if j < 252 then (if j < 247 then (if j = 246 then 0x8000169da55ca669d6684726c4ea7c9fa45 else 0) else (if j < 250 then (if j = 247 then 0x800017157b6165c9c66f4b66f4be809da40 else 0) else (if j = 250 then 0x800016c9885e26e9d26d4866f4be7da1e3e else 0))) else (if j < 254 then (if j < 253 then (if j = 252 then 0x80001891125fe6494a9655a803ea809b245 else 0) else (if j = 253 then 0x80001dac4a4365579efe6aaae14aa78ee72 else 0)) else (if j < 255 then (if j = 254 then 0x80001a00c85b25d902ad5868f34a8b97e55 else 0) else (if j = 255 then 0x800018a5095f6669529750e8340a849c244 else 0)))) else (if j < 260 then (if j < 257 then (if j = 256 then 0x80001b80a1582477f2db60aa12a28d9325c else 0) else (if j < 258 then (if j = 257 then 0x80024fa8013825e6af2671aac0b6c18ce69 else 0) else (if j = 258 then 0x80001a0cbe5ba5f90eaf52e9237a8f99653 else 0))) else (if j < 263 then (if j < 261 then (if j = 260 then 0x80001e083d4c641742fc5e2b11c2b192e6a else 0) else (if j = 261 then 0x800017f15261a59946824c67d49e789be45 else 0)) else (if j < 270 then (if j = 263 then 0x80001a7cc65a25487ac0562973728996253 else 0) else (if j = 270 then 0x80001c651989ac94e1a3319c889ab7726d3 else 0)))))) else (if j < 329 then (if j < 308 then (if j < 277 then (if j < 275 then (if j = 272 then 0x800015c26f9d819fa9aa89a592ee5ba61ce else 0) else (if j < 276 then (if j = 275 then 0x800016326492c47eadd287e683622da41de else 0) else (if j = 276 then 0x800505ea5599801f85e888e492de51a41f6 else 0))) else (if j < 280 then (if j = 277 then 0x80001742728b840e65b78be683b609a49dc else 0) else (if j < 289 then (if j = 280 then 0x800016ba4790451de9fd802673d216a5df3 else 0) else (if j = 289 then 0x8000172d9785a8b65e612cdd770ec68d2be else 0)))) else (if j < 315 then (if j < 309 then (if j = 308 then 0x800805765397801f820f89e482be54a0607 else 0) else (if j < 313 then (if j = 309 then 0x800016ca5689c50e1df88567339a06a49f4 else 0) else (if j = 313 then 0x8035a4c226924a3ffdbeaf17c4ead25f63d else 0))) else (if j < 319 then (if j < 318 then (if j = 315 then 0x802fd4b250920a6ffd96ac1974d2c466624 else 0) else (if j = 318 then 0x8034447633924fcffd69a9d85542c266a25 else 0)) else (if j < 324 then (if j = 319 then 0x8034e4e25a8bce1ffd5ca5d85552ce66228 else 0) else (if j = 324 then 0x803b23d2269752bffd5ca65655a6d965227 else 0))))) else (if j < 395 then (if j < 390 then (if j < 330 then (if j = 329 then 0x8030b4d26792904ffd16a19a54fec46ca1b else 0) else (if j < 389 then (if j = 330 then 0x8036543e4995130ffd20a1982582cd6a61c else 0) else (if j = 389 then 0x803ff371e997d877cb61a224174638928e4 else 0))) else (if j < 392 then (if j < 391 then (if j = 390 then 0x803ff3b5e08e17f92332ab23f6d226910f6 else 0) else (if j = 391 then 0x803ff3b9f4a7d5a7b7359e2277ce1c964f8 else 0)) else (if j < 393 then (if j = 392 then 0x803ff299d7a318a82f62a7e2e7622096cdf else 0) else (if j = 393 then 0x803ff3b5be9f1798b332a662974a17998ef else 0)))) else (if j < 449 then (if j < 396 then (if j = 395 then 0x803ff369f4a11a96b755a162c79238928e9 else 0) else (if j < 440 then (if j = 396 then 0x803ff3561796d7a8472ca7a3971e2e8d101 else 0) else (if j = 440 then 0x803ff445fba516ab9a0f5ce2a54241c79b6 else 0))) else (if j < 455 then (if j < 451 then (if j = 449 then 0x80001a366172edc660d04beb06c6709f583 else 0) else (if j = 451 then 0x800019966374ee3738b2492b56ae729d196 else 0)) else (if j < 506 then (if j = 455 then 0x800019fe526faa9689265529f6f66098d8d else 0) else (if j = 506 then 0x800016a1cd5a5adafac0551e54b9e9c2ead else 0))))))) else (if j < 607 then (if j < 540 then (if j < 531 then (if j < 519 then (if j < 514 then (if j = 507 then 0x800017566b6813b9da766fda6605b6b768d else 0) else (if j < 515 then (if j = 514 then 0x803a5972ff698fe007fc21b7041dd68b301 else 0) else (if j = 515 then 0x8038c95eed60db80077d26b62551be8aaca else 0))) else (if j < 520 then (if j = 519 then 0x803b19671360d4a007c31f771471c98a306 else 0) else (if j < 521 then (if j = 520 then 0x803ff4623e85d8b81b01759716123482af9 else 0) else (if j = 521 then 0x803ff439f3859cc80718731825aa308370c else 0)))) else (if j < 536 then (if j < 532 then (if j = 531 then 0x803ff23bf0921fd7e543352b6766706928a else 0) else (if j < 533 then (if j = 532 then 0x803ff2238c9ce406f17d2a29e81a5a7368b else 0) else (if j = 533 then 0x803ff147d78ee1b7fd81342b4792726a67c else 0))) else (if j < 538 then (if j < 537 then (if j = 536 then 0x803ff43b31a2a115b1b939a8fa321c67a45 else 0) else (if j = 537 then 0x803f2d41b157e554f60b0064879ae9abe3b else 0)) else (if j < 539 then (if j = 538 then 0x803ffc69d447286572110ee4069715a9e26 else 0) else (if j = 539 then 0x803ffc95e556e75565ca0ea5c6130aac62e else 0))))) else (if j < 557 then (if j < 544 then (if j < 541 then (if j = 540 then 0x803ffc99f25d27a479d909a496eeffabe29 else 0) else (if j < 542 then (if j = 541 then 0x803ffbf5c54769065df81724e5932ca8e25 else 0) else (if j = 542 then 0x803ffb8df752eac559d61a23d5d32ba821e else 0))) else (if j < 551 then (if j < 546 then (if j = 544 then 0x803ff20f7799a5c739743169e89a486a683 else 0) else (if j = 546 then 0x803ff2cbd39862a72d2424eb07ca756ea9b else 0)) else (if j < 556 then (if j = 551 then 0x803ff353d9955ef6d15b1b2a78028f7528b else 0) else (if j = 556 then 0x803ffb55c547ebf619ff1ce2a6033ba1e24 else 0)))) else (if j < 560 then (if j < 558 then (if j = 557 then 0x803ffbd1db50e9353e080ca346c323a8e26 else 0) else (if j < 559 then (if j = 558 then 0x803ffb69ef5f6b44f1c61563465726a6626 else 0) else (if j = 559 then 0x803ffaa9db50ec75f9ef1f2275d348a221d else 0))) else (if j < 598 then (if j < 561 then (if j = 560 then 0x803ffaf9b6572d45b1ec12a1b6b33f9ee39 else 0) else (if j = 561 then 0x803ffbf59c5669f5fdec0ea3d68324a3e3a else 0)) else (if j < 604 then (if j = 598 then 0x803c09c3036052b007dd1d786421cd8a708 else 0) else (if j = 604 then 0x803ff959807cd6d4fb88421905462f98788 else 0)))))) else (if j < 640 then (if j < 625 then (if j < 621 then (if j < 619 then (if j = 607 then 0x803ff8d9507d5bd50f80559776020393b62 else 0) else (if j < 620 then (if j = 619 then 0x800017ba6341a4e5beef7e6b136e5567a89 else 0) else (if j = 620 then 0x8000177a4e4ea29646e27a6a63b2446f286 else 0))) else (if j < 623 then (if j < 622 then (if j = 621 then 0x800017e6484f2455e2c67d6a13de4a6ae7d else 0) else (if j = 622 then 0x800017c2604ea2262acc7e6953f24e69a84 else 0)) else (if j < 624 then (if j = 623 then 0x800017da7c42e4555ee9822a536a5e62e91 else 0) else (if j = 624 then 0x80001786564b9f86eee97e6973c63f6e689 else 0)))) else (if j < 636 then (if j < 628 then (if j = 625 then 0x8000179a724f5f866adb7f28e3c64a6aa92 else 0) else (if j < 629 then (if j = 628 then 0x8000182671492275bace8728d3b6546268e else 0) else (if j = 629 then 0x8000178251569d4762cb7d27f43e3771285 else 0))) else (if j < 638 then (if j < 637 then (if j = 636 then 0x803ff93db08aafe8acad2764ba1a5b71e6c else 0) else (if j = 637 then 0x803ff9356c946ce970ca29e54a56526e664 else 0)) else (if j < 639 then (if j = 638 then 0x803ff8edd17f33f8e08229a2c9868671280 else 0) else (if j = 639 then 0x803ff945dd823288a87828a429e26671676 else 0))))) else (if j < 708 then (if j < 643 then (if j < 641 then (if j = 640 then 0x803ff985818e2d09c0a62c24ca52596c664 else 0) else (if j < 642 then (if j = 641 then 0x803ff9bd7d99aae91cb72ae67af62e6ca4e else 0) else (if j = 642 then 0x803ff9b968942a8904f129e6eaae3a6da4f else 0))) else (if j < 645 then (if j < 644 then (if j = 643 then 0x803ff9bd31a0a769acfd2e275b2a2469241 else 0) else (if j = 644 then 0x803ff9911e9aa7d9a52d2ba7daaa366a64b else 0)) else (if j < 707 then (if j = 645 then 0x803ff9559b82efe8f8ca2ba469fa6a6e268 else 0) else (if j = 707 then 0x803ff91992962d18c4cd29256a924170260 else 0)))) else (if j < 740 then (if j < 709 then (if j = 708 then 0x803ff93922a26609dd2f31e73b1a2266246 else 0) else (if j < 738 then (if j = 709 then 0x803ff9a153a4274901002ce7bb6e136a23b else 0) else (if j = 738 then 0x800016f9c8c21786d2424624dac99984243 else 0))) else (if j < 777 then (if j < 767 then (if j = 740 then 0x80001639d3cfd6e6924b3be65b418584e49 else 0) else (if j = 767 then 0x803ff7c1f922612897595ae23c8615964e5 else 0)) else (if j < 781 then (if j = 777 then 0x80001a0defaed605b6058466e46df38266d else 0) else (if j = 781 then 0x803ff825f0259d68f75d5ae0fc4e259c8de else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 78 oHint uHint (78+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 78 oHint uHint (78+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 78 oHint uHint (78+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 78 oHint uHint (78+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 78 oHint uHint (78+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 78 oHint uHint (78+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 78 oHint uHint (78+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 78 oHint uHint (78+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 78 oHint uHint (78+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 78 oHint uHint (78+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 78 oHint uHint (78+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 78 oHint uHint (78+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 78 oHint uHint (78+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 78 oHint uHint (78+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 78 oHint uHint (78+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 78 oHint uHint (78+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 78 oHint uHint (78+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 78 oHint uHint (78+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 78 oHint uHint (78+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 78 oHint uHint (78+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 78 oHint uHint (78+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 78 oHint uHint (78+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 78 oHint uHint (78+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 78 oHint uHint (78+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 78 oHint uHint (78+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 78 oHint uHint (78+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 78 oHint uHint (78+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 78 oHint uHint (78+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 78 oHint uHint (78+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 78 oHint uHint (78+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 78 oHint uHint (78+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 78 oHint uHint (78+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 78 oHint uHint (78+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 78 oHint uHint (78+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 78 oHint uHint (78+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 78 oHint uHint (78+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 78 oHint uHint (78+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 78 oHint uHint (78+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 78 oHint uHint (78+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 78 oHint uHint (78+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 78 oHint uHint (78+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 78 oHint uHint (78+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 78 oHint uHint (78+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 78 oHint uHint (78+k)) 688 16 := by
  decide +kernel


private theorem pass704 :
    segment (fun k => checkPair 78 oHint uHint (78+k)) 704 1 := by
  decide +kernel


theorem checked : Rows 78 79 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 pass192) (append_segment pass208 (append_segment pass224 pass240))) (append_segment (append_segment pass256 (append_segment pass272 pass288)) (append_segment pass304 (append_segment pass320 pass336))))) (append_segment (append_segment (append_segment (append_segment pass352 pass368) (append_segment pass384 (append_segment pass400 pass416))) (append_segment (append_segment pass432 (append_segment pass448 pass464)) (append_segment pass480 (append_segment pass496 pass512)))) (append_segment (append_segment (append_segment pass528 (append_segment pass544 pass560)) (append_segment pass576 (append_segment pass592 pass608))) (append_segment (append_segment pass624 (append_segment pass640 pass656)) (append_segment pass672 (append_segment pass688 pass704))))))

end Row078

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
