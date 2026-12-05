import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row166

private def oHint (j : Nat) : Nat := (if j < 691 then (if j < 603 then (if j < 530 then (if j < 527 then (if j < 526 then (if j = 525 then 0x43312ffd1994c454034b6321f830c87a7a0 else 0) else (if j = 526 then 0x452f4ffd09948b8307256ae18830c58236c else 0)) else (if j < 528 then (if j = 527 then 0x43ef8ffca7950ae45b3a6ca2e83cb378785 else 0) else (if j < 529 then (if j = 528 then 0x45b00ffcfb910a739f2e775eb864b878b8b else 0) else (if j = 529 then 0x412ddffcad93d01353276a2457d4a583b73 else 0)))) else (if j < 600 then (if j < 599 then (if j = 530 then 0x3f6ccffcbe910e03cf2668a2a824af7fb85 else 0) else (if j = 599 then 0x46f0cffd0e9746540b28721e491cca75f74 else 0)) else (if j < 601 then (if j = 600 then 0x41ad4ffce2974a63b7275c23d860cf84365 else 0) else (if j < 602 then (if j = 601 then 0x43aecffcea958c838312771ea8e8af7bb6a else 0) else (if j = 602 then 0x442edffd30948703ab216d5d590cd67bf77 else 0))))) else (if j < 633 then (if j < 605 then (if j < 604 then (if j = 603 then 0x406dbffcf7928a740713721e0914b579381 else 0) else (if j = 604 then 0x446efffd379886d3ab0c709c79a0d67c353 else 0)) else (if j < 606 then (if j = 605 then 0x3febeffce793cfb303086ba0e898b184f63 else 0) else (if j < 607 then (if j = 606 then 0x416c4ffce9984cd37f036660d920c48374a else 0) else (if j = 607 then 0x3c2ddffd15984c3312fe735c09b0a27f372 else 0)))) else (if j < 688 then (if j < 634 then (if j = 633 then 0x7b882ffcb05f5b1c411adf4fe4a9add6557 else 0) else (if j < 635 then (if j = 634 then 0x80c50ffcc55b986d2508fcc8b4c9aad6150 else 0) else (if j = 635 then 0x87474ffc895a9b7cd928f84df45dadcc94a else 0))) else (if j < 689 then (if j = 688 then 0x8b897f10c4639b1c851dffcd2409b4c0178 else 0) else (if j < 690 then (if j = 689 then 0x8407dffcbf5e5afc7505f44d7401b6d155e else 0) else (if j = 690 then 0x8709bffcc45b9c8bb51fe19313b1cbce558 else 0)))))) else (if j < 702 then (if j < 696 then (if j < 693 then (if j < 692 then (if j = 691 then 0x8c07dffcd3589acc3919f00ed415dacd940 else 0) else (if j = 692 then 0x90ca4ffcd6525d2bc525ed51f34ddfcbd47 else 0)) else (if j < 694 then (if j = 693 then 0x8f4a2ffc9958dd6c2d28f810639dc5c5557 else 0) else (if j < 695 then (if j = 694 then 0x938abf8ca05f5cfc2d29ffd08359c3bb96f else 0) else (if j = 695 then 0x95ca8fd8be579dbc0117ffd17299ccc256a else 0)))) else (if j < 699 then (if j < 697 then (if j = 696 then 0x93c90ffcb9571c1c3522fa10736dd7c4d4a else 0) else (if j < 698 then (if j = 697 then 0x93492ffcc6491d1c7d2cf8cf53f1ddc9927 else 0) else (if j = 698 then 0x974b3fe48d539dbc5143ffcfb3f1d3bb547 else 0))) else (if j < 700 then (if j = 699 then 0x988cbffc9a501eabbd51ef1433b5e3bad43 else 0) else (if j < 701 then (if j = 700 then 0x9a8cefd499555efbd13dffd1a32dd6b7963 else 0) else (if j = 701 then 0x9b8d5ffc6e599efbd14cfbd37369d6b0d63 else 0))))) else (if j < 730 then (if j < 704 then (if j < 703 then (if j = 702 then 0x9e4bcfbccf4fdd5bed35ffd1e2f5e7ba951 else 0) else (if j = 703 then 0x9b4ceffcba4a1f2bad45f414d2cddfbdd54 else 0)) else (if j < 705 then (if j = 704 then 0x9d0e2f18d6561edba139ffd282e5d9b157c else 0) else (if j < 706 then (if j = 705 then 0xa14e8ffcb6449f9b955cf8d3b341efb5149 else 0) else (if j = 706 then 0xa2d02ffc9b4d608b415afc540335e9a996a else 0)))) else (if j < 747 then (if j < 745 then (if j = 730 then 0xc3997e526503343006c4b6d5e5aea71b334 else 0) else (if j < 746 then (if j = 745 then 0xa44ebffcc93fa02bb14eff9422b1e5b315b else 0) else (if j = 746 then 0xa4d00ef90d40209bc53effd4e281dead177 else 0))) else (if j < 748 then (if j = 747 then 0xa5924ffce331e1db1d73f195a3a5f4a755e else 0) else (if j < 749 then (if j = 748 then 0xa511cee9253aa1db6543ffd35321e1a5d83 else 0) else (if j = 749 then 0xa7d24e5d5f2da1cbd146ffd44319dca457f else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 379 then (if j < 279 then (if j < 268 then (if j < 195 then (if j < 191 then (if j = 189 then 0x80001a41565664686a62d2cf356e2270e81 else 0) else (if j < 192 then (if j = 191 then 0x800019853366e7186247d290a5162970a7a else 0) else (if j = 192 then 0x800019dd835f66f6f25ccf4f059e256ee89 else 0))) else (if j < 266 then (if j < 202 then (if j = 195 then 0x80001cb2294be0b4f634c4670345d352291 else 0) else (if j = 202 then 0x80001cda3354de65021fc767d301c952a90 else 0)) else (if j < 267 then (if j = 266 then 0x80001eae34465fd4a9e3d7260309ba4be96 else 0) else (if j = 267 then 0x80001ec6044721743a0cd8a552e1c24b69f else 0)))) else (if j < 271 then (if j < 269 then (if j = 268 then 0x80001eba1a51a02429e8d82672a9bc4da9a else 0) else (if j < 270 then (if j = 269 then 0x80001ea61b3e20351dfcd526b2d9c14b29b else 0) else (if j = 270 then 0x8000effde447620459cbe5a4a2f9bd4967d else 0))) else (if j < 277 then (if j < 274 then (if j = 271 then 0x80001d49eb4563352e30c825d341dc4fe97 else 0) else (if j = 274 then 0x80001989a078e8d282e74568b912446823f else 0)) else (if j < 278 then (if j = 277 then 0x80001989b175e6a46a8d4aa829123c6a631 else 0) else (if j = 278 then 0x800019558c6faed2aec6436958fe5165241 else 0))))) else (if j < 288 then (if j < 284 then (if j < 282 then (if j = 279 then 0x80001971988233e246363f2829664b69e3e else 0) else (if j < 283 then (if j = 282 then 0x800019c98178f2711eb93fa8e91a5965249 else 0) else (if j = 283 then 0x800019b1bf70f032966842aa28b65768a34 else 0))) else (if j < 286 then (if j < 285 then (if j = 284 then 0x800019698b87bad251c13aa7f98e5969e3c else 0) else (if j = 285 then 0x800019dd818bbb911de13ae7b96a6a68a3d else 0)) else (if j < 287 then (if j = 286 then 0x80001d4e275f9fb4bddfcb6712fdc553e8c else 0) else (if j = 287 then 0x80001d65f84ea1552a18cae6d2f9d150e94 else 0)))) else (if j < 310 then (if j < 290 then (if j < 289 then (if j = 288 then 0x80001cd63152204575f3c5a7035dce53685 else 0) else (if j = 289 then 0x80001d6237575db571decc67d2edc051e8d else 0)) else (if j < 291 then (if j = 290 then 0x80001f820647e114ddb6dd66628dba4ae9b else 0) else (if j = 291 then 0x80001a0d737b74c2da1c45a6d95e5366e3e else 0))) else (if j < 347 then (if j < 312 then (if j = 310 then 0x800018f5e277f4f455a23daa28f6536e225 else 0) else (if j = 312 then 0x80001931b185b66461743f2759b6476de2b else 0)) else (if j < 357 then (if j = 347 then 0x8000183979825e6a89e28e1813ce7690699 else 0) else (if j = 357 then 0x800015aa4996e068a1c41d76b839c39e5d9 else 0)))))) else (if j < 448 then (if j < 392 then (if j < 382 then (if j < 380 then (if j = 379 then 0x803a28f5215e5b0ffd7b3bb6d2b5b4e05bf else 0) else (if j < 381 then (if j = 380 then 0x803b08dd6648df1ffd533d35f2edade01c1 else 0) else (if j = 381 then 0x803d39055454603ffd1a30bac1f5a8e99c3 else 0))) else (if j < 389 then (if j < 383 then (if j = 382 then 0x803b188d615edebffd183af692c1aedf9cc else 0) else (if j = 383 then 0x803dc85d9f47e3effcf036b7c2899ee71c8 else 0)) else (if j < 390 then (if j = 389 then 0x803a0885305dd90ffdaa41340331b0e25b5 else 0) else (if j = 390 then 0x803a888d5b479feffd69437203cda4dedbc else 0)))) else (if j < 396 then (if j < 393 then (if j = 392 then 0x803bf7554d5e5dbffd8c3974d3359ded9ab else 0) else (if j < 394 then (if j = 393 then 0x803cc811584723effd4d35f6233597ebdb0 else 0) else (if j = 394 then 0x8039a8e91a57deeffd633fb41389acdc1bf else 0))) else (if j < 444 then (if j < 397 then (if j = 396 then 0x803a78056d5d1ccffd5441338351ace01c2 else 0) else (if j = 397 then 0x803c37e56e3fa4dffd523bb58375a0e39aa else 0)) else (if j < 446 then (if j = 444 then 0x8000152658bf95f7aa1e681bbc716472e59 else 0) else (if j = 446 then 0x8000152a21b416b86249651d6bad6878a62 else 0))))) else (if j < 464 then (if j < 457 then (if j < 452 then (if j = 448 then 0x8000144a3acc1358923465dbfc795c7465d else 0) else (if j < 456 then (if j = 452 then 0x80001751ea85e3d526a52db1a84dc9981f7 else 0) else (if j = 456 then 0x8000157247ba1318323e65dd0be16e7565f else 0))) else (if j < 462 then (if j < 460 then (if j = 457 then 0x8000148664c1d5575a4f691c0c555d71665 else 0) else (if j = 460 then 0x803793de1468d8f717ff7b9527e97273b87 else 0)) else (if j < 463 then (if j = 462 then 0x8036d526255a1ab603ff781488497a7437c else 0) else (if j = 463 then 0x8036e4da0f6558b66fff7a93f8198175b7a else 0)))) else (if j < 499 then (if j < 486 then (if j < 465 then (if j = 464 then 0x8037e47a13609a969fff7655e8056972b95 else 0) else (if j = 465 then 0x803884c60f64d8d68bff735697f1727378f else 0)) else (if j < 496 then (if j = 486 then 0x800017c106bcd369a278b44f18e94a9625f else 0) else (if j = 496 then 0x8000142e09b496d8ca7c7f280665567aaa5 else 0))) else (if j < 508 then (if j < 505 then (if j = 499 then 0x8000148dcaaa18199a8676e84699587fa9f else 0) else (if j = 505 then 0x8000144635af99980e6567de3b595e78668 else 0)) else (if j < 509 then (if j = 508 then 0x8037c529fe5fd72727ff7855a7b57d72393 else 0) else (if j = 509 then 0x8039a50df35d97e763ff709867916b6ffab else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 166 oHint uHint (166+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 166 oHint uHint (166+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 166 oHint uHint (166+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 166 oHint uHint (166+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 166 oHint uHint (166+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 166 oHint uHint (166+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 166 oHint uHint (166+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 166 oHint uHint (166+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 166 oHint uHint (166+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 166 oHint uHint (166+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 166 oHint uHint (166+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 166 oHint uHint (166+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 166 oHint uHint (166+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 166 oHint uHint (166+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 166 oHint uHint (166+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 166 oHint uHint (166+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 166 oHint uHint (166+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 166 oHint uHint (166+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 166 oHint uHint (166+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 166 oHint uHint (166+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 166 oHint uHint (166+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 166 oHint uHint (166+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 166 oHint uHint (166+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 166 oHint uHint (166+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 166 oHint uHint (166+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 166 oHint uHint (166+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 166 oHint uHint (166+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 166 oHint uHint (166+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 166 oHint uHint (166+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 166 oHint uHint (166+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 166 oHint uHint (166+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 166 oHint uHint (166+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 166 oHint uHint (166+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 166 oHint uHint (166+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 166 oHint uHint (166+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 166 oHint uHint (166+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 166 oHint uHint (166+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 166 oHint uHint (166+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 166 oHint uHint (166+k)) 608 9 := by
  decide +kernel


theorem checked : Rows 166 167 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 (append_segment pass192 pass208))) (append_segment (append_segment pass224 pass240) (append_segment pass256 (append_segment pass272 pass288))))) (append_segment (append_segment (append_segment (append_segment pass304 pass320) (append_segment pass336 (append_segment pass352 pass368))) (append_segment (append_segment pass384 pass400) (append_segment pass416 (append_segment pass432 pass448)))) (append_segment (append_segment (append_segment pass464 pass480) (append_segment pass496 (append_segment pass512 pass528))) (append_segment (append_segment pass544 pass560) (append_segment pass576 (append_segment pass592 pass608))))))

end Row166

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
