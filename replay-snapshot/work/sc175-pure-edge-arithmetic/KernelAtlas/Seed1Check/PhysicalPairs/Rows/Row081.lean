import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row081

private def oHint (j : Nat) : Nat := (if j < 443 then (if j < 268 then (if j < 203 then (if j < 195 then (if j = 115 then 0xc8e3bc256ae4c013d309941cb036d666779 else 0) else (if j < 202 then (if j = 195 then 0xc552f0071366a424c3d675aef9ae7508e4c else 0) else (if j = 202 then 0xaed23006af832565c77585a75ae691175e0 else 0))) else (if j < 266 then (if j = 203 then 0xa755e006a78e2386df2a88a63a366c291eb else 0) else (if j < 267 then (if j = 266 then 0xcd92918f1351e5d37bff6a32b9827f04e52 else 0) else (if j = 267 then 0xd49372bf0a4f24230bff61f328d68905e88 else 0)))) else (if j < 286 then (if j < 269 then (if j = 268 then 0xcb1160e6f268260377f076eec9e2b000626 else 0) else (if j < 271 then (if j = 269 then 0xc590b11ee15827243fec722cfaa6b000626 else 0) else (if j = 271 then 0xd29411071158e3943ffa6b70a93a930067d else 0))) else (if j < 287 then (if j = 286 then 0xb393f006b88ae475877088689a3298199db else 0) else (if j < 288 then (if j = 287 then 0xc1916006c275a594e7cc7e29dabac302a06 else 0) else (if j = 288 then 0xb714b006d67ba4559f88812ae9fe7e17a01 else 0))))) else (if j < 456 then (if j < 446 then (if j < 444 then (if j = 443 then 0x9db3c740eee01fbcd0a987d127dbff74915 else 0) else (if j < 445 then (if j = 444 then 0x99f587b4dee9dc6dd0699a0e974fff7a901 else 0) else (if j = 445 then 0x9e7427e8dae61b6ce0bb8a914767ff79913 else 0))) else (if j < 447 then (if j = 446 then 0x9e73581c9de7dcbd18bf8711d78bff77d15 else 0) else (if j < 448 then (if j = 447 then 0x9934370d03ec5e0ca494864f57c7ff7a525 else 0) else (if j = 448 then 0x97b507a8c7f25b8d84838eced7d7ff7a907 else 0)))) else (if j < 504 then (if j < 457 then (if j = 456 then 0x9a7427f0d6f2d97c9cb983904787ff7e124 else 0) else (if j < 503 then (if j = 457 then 0x98f5a77cf0e91b4d589a8f8f3817ff790f4 else 0) else (if j = 503 then 0xa231a790acdfe02c44f37753e7f7ff7312a else 0))) else (if j < 505 then (if j = 504 then 0x9df25774c5eb9e4c18dd75d247ebff78537 else 0) else (if j < 506 then (if j = 505 then 0x9c33a73ccde41f2ce0c080d16873ff73d0a else 0) else (if j = 506 then 0x9cb40710f9e01eec74ce7ed1a88bff73d09 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 587 then (if j < 334 then (if j < 172 then (if j < 86 then (if j < 84 then (if j = 83 then 0x8000167273582568c6057e61f6cdfb7da47 else 0) else (if j < 85 then (if j = 84 then 0x8000166e115da6e97e0d77a0b6de188064b else 0) else (if j = 85 then 0x8000173a465fa53959c17e2276a20d7d23b else 0))) else (if j < 106 then (if j < 104 then (if j = 86 then 0x8000181e3c5ca049060382a2f609f97e257 else 0) else (if j = 104 then 0x80387805ccf597f4a9c267601ffd156dd92 else 0)) else (if j < 110 then (if j = 106 then 0x8000153dbc816ad8f6056198c806968ca27 else 0) else (if j = 110 then 0x80001615cf81a648f6035bd9d83e648f642 else 0)))) else (if j < 299 then (if j < 293 then (if j < 206 then (if j = 172 then 0x8008bbae97006bb4e67e4f29b50608882b1 else 0) else (if j = 206 then 0x8039462155601fbffda94998274da6ed22b else 0)) else (if j < 298 then (if j = 293 then 0x80001835f682ce1c71fa822638590ba51d8 else 0) else (if j = 298 then 0x800017a9fa8c0e6c22037f26e88d10a0dd7 else 0))) else (if j < 332 then (if j < 305 then (if j = 299 then 0x8000180a258446fd22177fe7486d03a51d3 else 0) else (if j = 305 then 0x800016d20e88485d96397f27583d11a49d4 else 0)) else (if j < 333 then (if j = 332 then 0x800018ba1b754cfcbde884e72848f3a39e1 else 0) else (if j = 333 then 0x8000177ded8904ceaa2281a74828f1a7de2 else 0))))) else (if j < 375 then (if j < 368 then (if j < 363 then (if j < 337 then (if j = 334 then 0x800017c608780ded0e0b83a7481cfea39e4 else 0) else (if j = 337 then 0x80001836307f4beca1e58427d86d039f5d2 else 0)) else (if j < 366 then (if j = 363 then 0x800015124474e4ba25d06cda68f1b499653 else 0) else (if j = 366 then 0x8000171a0d62622a79e47197788dc7a3a4c else 0))) else (if j < 373 then (if j < 372 then (if j = 368 then 0x800016160d6a634a3e046e58b891c29e65b else 0) else (if j = 372 then 0x803d94be3c981dfffc538cd96782a45da44 else 0)) else (if j < 374 then (if j = 373 then 0x803ff49e1ca99b4f9c7a8b97e776d95fa28 else 0) else (if j = 374 then 0x803913ea6f8bdc5ffca0891907d29565a35 else 0)))) else (if j < 451 then (if j < 442 then (if j < 428 then (if j = 375 then 0x803ff5726c96190f2c828457b78ad062242 else 0) else (if j = 428 then 0x8000186a7ea265e46567886a977e3e5f999 else 0)) else (if j < 450 then (if j = 442 then 0x803cf42a56a7164ffca084d767a2dc67a1e else 0) else (if j = 450 then 0x803ff4ee70a0578f3c8a7d57e7f2f061a23 else 0))) else (if j < 512 then (if j < 511 then (if j = 451 then 0x803ff4ce12ad991d8515865757daf262e06 else 0) else (if j = 511 then 0x803815bfa36e1fd980db59fff67d3464236 else 0)) else (if j < 536 then (if j = 512 then 0x803904ebba6c5f2bac7d57fff6c12f61e3c else 0) else (if j = 536 then 0x803ff19255ab9ba86ac4b815969de864eaa else 0)))))) else (if j < 694 then (if j < 678 then (if j < 634 then (if j < 618 then (if j < 588 then (if j = 587 then 0x8036942f838d080ffcba60fc86054b6524d else 0) else (if j = 588 then 0x8038f437d873d81df04e583ff6992e60a4a else 0)) else (if j < 633 then (if j = 618 then 0x800018da0b6e1927da7e93ad7491b961676 else 0) else (if j = 633 then 0x8000172a9665d6d7fe944c5d8b654b97e6a else 0))) else (if j < 671 then (if j < 635 then (if j = 634 then 0x80001886c0551657029b4dddcbcd3895a61 else 0) else (if j = 635 then 0x800018928a599897368e4fde0b953c94a64 else 0)) else (if j < 677 then (if j = 671 then 0x803ff92181a1f0c6750544eb0bbdac51e53 else 0) else (if j = 677 then 0x80001af6b234dfe5825dade3e445ed6a660 else 0)))) else (if j < 690 then (if j < 688 then (if j < 680 then (if j = 678 then 0x80001d1e901e23d4e63eb2e2f42e0069a50 else 0) else (if j = 680 then 0x80001c92892521850e66b1a3741df868a60 else 0)) else (if j < 689 then (if j = 688 then 0x800019da775d19066e6f505ebbd13b92653 else 0) else (if j = 689 then 0x800018528e6416079e804b9ddba9489725e else 0))) else (if j < 692 then (if j < 691 then (if j = 690 then 0x800016b27d7755083e97471d7b654d9b273 else 0) else (if j = 691 then 0x80001746c86413678ab6469d4bd1379a275 else 0)) else (if j < 693 then (if j = 692 then 0x8000171e8a75910876a6419d0bb54c9d674 else 0) else (if j = 693 then 0x8000190a5664170786824c1e0ba9489665e else 0))))) else (if j < 703 then (if j < 699 then (if j < 697 then (if j < 696 then (if j = 694 then 0x800019c64067d9169a764f1eeba94093259 else 0) else (if j = 696 then 0x800017ee8c6b1567429f485dfbb93898271 else 0)) else (if j < 698 then (if j = 697 then 0x8000182e9b5c5387eeae49dccbe94996e66 else 0) else (if j = 698 then 0x80001aba4e4ed7b6ca964f5e0bf53992e58 else 0))) else (if j < 701 then (if j < 700 then (if j = 699 then 0x800018e63569164786a549de0b9d3d97a71 else 0) else (if j = 700 then 0x80001aae0863d7a6d68a4d1ebbc54593e55 else 0)) else (if j < 702 then (if j = 701 then 0x80001bcdc4651a56028c52df5ba13b90256 else 0) else (if j = 702 then 0x8000189e5573d40722aa455e5bcd3898273 else 0)))) else (if j < 713 then (if j < 705 then (if j < 704 then (if j = 703 then 0x80001821fc8254b812a2455e5b554f9a675 else 0) else (if j = 704 then 0x80001a45f77417569a8b4b9f5ba54793e59 else 0)) else (if j < 706 then (if j = 705 then 0x80001a59e96b94673abb47de6bc54196a6a else 0) else (if j = 706 then 0x80001e114c6299953abb521fdbc13c8ee4f else 0))) else (if j < 747 then (if j < 745 then (if j = 713 then 0x80001d7a542b63f40a63afe323ee096a260 else 0) else (if j = 745 then 0x80001a918f7c55c70abb491f5b694995e6b else 0)) else (if j < 748 then (if j = 747 then 0x80001ee8da6457e5bee8509fdb75419065f else 0) else (if j = 748 then 0x80001e29076899d572d051a06b514f8f250 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 81 oHint uHint (81+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 81 oHint uHint (81+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 81 oHint uHint (81+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 81 oHint uHint (81+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 81 oHint uHint (81+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 81 oHint uHint (81+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 81 oHint uHint (81+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 81 oHint uHint (81+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 81 oHint uHint (81+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 81 oHint uHint (81+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 81 oHint uHint (81+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 81 oHint uHint (81+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 81 oHint uHint (81+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 81 oHint uHint (81+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 81 oHint uHint (81+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 81 oHint uHint (81+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 81 oHint uHint (81+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 81 oHint uHint (81+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 81 oHint uHint (81+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 81 oHint uHint (81+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 81 oHint uHint (81+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 81 oHint uHint (81+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 81 oHint uHint (81+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 81 oHint uHint (81+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 81 oHint uHint (81+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 81 oHint uHint (81+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 81 oHint uHint (81+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 81 oHint uHint (81+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 81 oHint uHint (81+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 81 oHint uHint (81+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 81 oHint uHint (81+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 81 oHint uHint (81+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 81 oHint uHint (81+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 81 oHint uHint (81+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 81 oHint uHint (81+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 81 oHint uHint (81+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 81 oHint uHint (81+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 81 oHint uHint (81+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 81 oHint uHint (81+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 81 oHint uHint (81+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 81 oHint uHint (81+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 81 oHint uHint (81+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 81 oHint uHint (81+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 81 oHint uHint (81+k)) 688 14 := by
  decide +kernel


theorem checked : Rows 81 82 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 pass192) (append_segment pass208 (append_segment pass224 pass240))) (append_segment (append_segment pass256 (append_segment pass272 pass288)) (append_segment pass304 (append_segment pass320 pass336))))) (append_segment (append_segment (append_segment (append_segment pass352 pass368) (append_segment pass384 (append_segment pass400 pass416))) (append_segment (append_segment pass432 (append_segment pass448 pass464)) (append_segment pass480 (append_segment pass496 pass512)))) (append_segment (append_segment (append_segment pass528 pass544) (append_segment pass560 (append_segment pass576 pass592))) (append_segment (append_segment pass608 (append_segment pass624 pass640)) (append_segment pass656 (append_segment pass672 pass688))))))

end Row081

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
