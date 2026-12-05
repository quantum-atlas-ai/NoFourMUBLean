import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row077

private def oHint (j : Nat) : Nat := (if j < 491 then (if j < 213 then (if j < 210 then (if j < 208 then (if j = 207 then 0x7049c423728302f8d3206df78005ed5179a else 0) else (if j < 209 then (if j = 208 then 0x7049747b717d05284f2364391005d5567ac else 0) else (if j = 209 then 0x748a93fb6c8cc1d8bf1d7976c006064f767 else 0))) else (if j < 211 then (if j = 210 then 0x7549b4377384c4681b2a6eb8d005ef5237d else 0) else (if j < 212 then (if j = 211 then 0x7788142b5f7fc438c72e6cf8a005fe4939d else 0) else (if j = 212 then 0x7b8723eb767dc5b7f74c5f3c1005e14d7a9 else 0)))) else (if j < 487 then (if j < 214 then (if j = 213 then 0x7d09843b6289c308273676f88006134b358 else 0) else (if j < 292 then (if j = 214 then 0x840684836c7c0177ff785efb90060c44ba8 else 0) else (if j = 292 then 0x8b436357827e452887466abd50062c29fa7 else 0))) else (if j < 489 then (if j < 488 then (if j = 487 then 0xb91d787967ffe3c5d8dc329c28cf476a64c else 0) else (if j = 488 then 0xb79d484974ffe345fcda355b08df4c6f637 else 0)) else (if j < 490 then (if j = 489 then 0xb99eb8555bffe3060cee311c88834e6ae57 else 0) else (if j = 490 then 0xbb1e785140ffe66650c2325b98e75368e4c else 0))))) else (if j < 497 then (if j < 494 then (if j < 492 then (if j = 491 then 0xb8de97a163ffe4a658e6365b2893616aa40 else 0) else (if j < 493 then (if j = 492 then 0xb9dea7fd5cffe215f519335b7887616fe36 else 0) else (if j = 493 then 0xbc5f48493cffe4c618f12f1b78cf5d6d245 else 0))) else (if j < 495 then (if j = 494 then 0xbcdf27f139ffe466191331dbd89b6b69e40 else 0) else (if j < 496 then (if j = 495 then 0xbbde47d144ffe6263cea34dac8fb666a231 else 0) else (if j = 496 then 0xbe5e087933ffe515dcfa2f9b591f5d6be35 else 0)))) else (if j < 500 then (if j < 498 then (if j = 497 then 0xbb1e47bd48ffe50650f73619f8ef6c6f620 else 0) else (if j < 499 then (if j = 498 then 0xbca087c51dffe67680fb321bf8776a66e54 else 0) else (if j = 499 then 0xbf9fe83d07ffe6b641022e5c38b76867250 else 0))) else (if j < 502 then (if j < 501 then (if j = 500 then 0xbd5fd74526ffe6e6910835da98ab8267e31 else 0) else (if j = 501 then 0xbe5fd7b514ffe82690ea329a88ef7568a39 else 0)) else (if j < 510 then (if j = 502 then 0xbf9fe7f109ffe596452430db08c37b6ce2b else 0) else (if j = 510 then 0xd0a9e346b222bf1c1cfd1aefa007e3cd183 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 511 then (if j < 262 then (if j < 245 then (if j < 168 then (if j < 165 then (if j < 149 then (if j = 136 then 0x8035e5818350e01ffddd57daa82daede5c8 else 0) else (if j = 149 then 0x8036edca0085d6d4eddaffe2c3e1fc56585 else 0)) else (if j < 166 then (if j = 165 then 0x80001970b875228902b266e833de5a8ce60 else 0) else (if j < 167 then (if j = 166 then 0x8000177d6061a4b96a975ee794665e8fe56 else 0) else (if j = 167 then 0x8000159d9572a51a66546126c4866695636 else 0)))) else (if j < 242 then (if j < 189 then (if j = 168 then 0x8000144a2557271a825f5b6634e26f97a2c else 0) else (if j < 191 then (if j = 189 then 0x8035e68d844f9f9ffda4549a7879a4e01c8 else 0) else (if j = 191 then 0x803735bd415ce25ffdba59da7801a2e41c1 else 0))) else (if j < 243 then (if j = 242 then 0x80001ba45278a21792dd6a68c39e5a86a70 else 0) else (if j < 244 then (if j = 243 then 0x800017c95e75a2d92a656427748a568ee47 else 0) else (if j = 244 then 0x800017852d7864990e8763a78456618d250 else 0))))) else (if j < 252 then (if j < 248 then (if j < 246 then (if j = 245 then 0x80001a09026422385eb262a84442548ba60 else 0) else (if j < 247 then (if j = 246 then 0x8000165e024de6197a725ba6e4ee619223f else 0) else (if j = 247 then 0x800016a59c6866595e5f5ee714b2688fe41 else 0))) else (if j < 249 then (if j = 248 then 0x8000148e036c663a4e37602634f26f95220 else 0) else (if j < 250 then (if j = 249 then 0x800015ee0c63a44996436066851e5d92a29 else 0) else (if j = 250 then 0x800016c5b15aa619f2585c6714ae6494a3f else 0)))) else (if j < 258 then (if j < 254 then (if j = 252 then 0x80001910a97625c9668763a7f402648e657 else 0) else (if j < 255 then (if j = 254 then 0x80001b082a6f6548cad06528939e678a66c else 0) else (if j = 255 then 0x800019b4c5642649368d5fe81426648ea59 else 0))) else (if j < 259 then (if j = 258 then 0x80001bd0425be5c8a2d66128b3ce668aa6d else 0) else (if j < 261 then (if j = 259 then 0x80001a3cf667e457a6ae61a784465f88a6f else 0) else (if j = 261 then 0x800019017f50e508be7f5de7b4ae588e652 else 0)))))) else (if j < 320 then (if j < 283 then (if j < 279 then (if j < 263 then (if j = 262 then 0x8000166e004be8398e4f58e5c51a7493a3a else 0) else (if j < 278 then (if j = 263 then 0x80001d68684924d796e462a8e3e65e87a71 else 0) else (if j = 278 then 0x800016d64c8590dbe1e784e8d7d1799858d else 0))) else (if j < 281 then (if j = 279 then 0x8000173e4491130af1bf81e918417394d8d else 0) else (if j < 282 then (if j = 281 then 0x800018fdcd939a393dbb79e6a8dd6c9d595 else 0) else (if j = 282 then 0x800017de3b8995d9b5e08168386d779618b else 0)))) else (if j < 310 then (if j < 284 then (if j = 283 then 0x8000184a747b4fbb65bc842978095b98596 else 0) else (if j < 291 then (if j = 284 then 0x80001792308c99aa2999842898497391999 else 0) else (if j = 291 then 0x800018aa3e80548b0d918528982556981a0 else 0))) else (if j < 311 then (if j = 310 then 0x800017a27d7bd01c898b866a57b559951a1 else 0) else (if j < 312 then (if j = 311 then 0x80001992887ac60e912a81a887dd599f99f else 0) else (if j = 312 then 0x8000176e4c8d537c116c84696805639459f else 0))))) else (if j < 327 then (if j < 323 then (if j < 321 then (if j = 320 then 0x803e23ea4487d61ffd3cbd1996d2a4481f6 else 0) else (if j < 322 then (if j = 321 then 0x803ff53dd892db9d6171be9af6e69a451ec else 0) else (if j = 322 then 0x803ff401d59f588ea172c25a26b6ac469dd else 0))) else (if j < 325 then (if j = 323 then 0x803d45661d9a941ffcd6ba9b165aba471f2 else 0) else (if j < 326 then (if j = 325 then 0x803ff49a5391110f714fb99936dacb485e0 else 0) else (if j = 326 then 0x803ff581d39fd7ebf1c8bc1a76f2b34b1c9 else 0)))) else (if j < 416 then (if j < 331 then (if j = 327 then 0x803ff3f1b5ad566e3599bf1a56cec1491c0 else 0) else (if j < 397 then (if j = 331 then 0x803ff5c1e6a8135d8566b7db06c2d5481c7 else 0) else (if j = 397 then 0x803ff3c2147d5a2a0ee0da22573a18768b2 else 0))) else (if j < 417 then (if j = 416 then 0x803ff3e2029dd68ccdebb819878eba4c5b5 else 0) else (if j < 419 then (if j = 417 then 0x803ff3723aa08f2f3d9dba58a6fad44c9c3 else 0) else (if j = 419 then 0x803f233dfbab532ffd4cb7da270ed0489c2 else 0))))))) else (if j < 598 then (if j < 584 then (if j < 517 then (if j < 514 then (if j < 512 then (if j = 511 then 0x803ff7bf8f6023610a8c5aff933da968e86 else 0) else (if j < 513 then (if j = 512 then 0x803ff5bfd45e6ed46d3d6affe321ad63a5b else 0) else (if j = 513 then 0x803ff92b4d5c52400fcf4f7e8335b26beaf else 0))) else (if j < 515 then (if j = 514 then 0x803af9471b6b0d5047ff52f863cdc572aad else 0) else (if j < 516 then (if j = 515 then 0x8039e953105d1cc0075b57b7b42dbe72a97 else 0) else (if j = 516 then 0x803ff83b714a2820c6a85b3eb34dac68e8d else 0)))) else (if j < 536 then (if j < 518 then (if j = 517 then 0x803d18e33b56e61006d257fc3381ae6d6a0 else 0) else (if j < 519 then (if j = 518 then 0x803fc7b792622d8006225fbea319a76ae87 else 0) else (if j = 519 then 0x803929a70a60d4a007bf52f5c431c775aaf else 0))) else (if j < 576 then (if j = 536 then 0x803ff25352c79fc57da125ea2c799d64e75 else 0) else (if j < 579 then (if j = 576 then 0x803c95fff360a8470cc849fff6e97466214 else 0) else (if j = 579 then 0x803c45efe35ca586893850bff6957d65a09 else 0))))) else (if j < 590 then (if j < 587 then (if j < 585 then (if j = 584 then 0x803e2557b07852f899c3677ff2f9b961e67 else 0) else (if j < 586 then (if j = 585 then 0x803f8723626e0b14a3415b3ff2f9b56568d else 0) else (if j = 586 then 0x803e86d3a25ba284d1e260fff349ad63276 else 0))) else (if j < 588 then (if j = 587 then 0x803cd3e7ff761cdc185d743f9301c15ca46 else 0) else (if j < 589 then (if j = 588 then 0x803e54eff45a6b97b4c2707ff325b45e250 else 0) else (if j = 589 then 0x803c28231b788442cfff57bba345c16caa1 else 0)))) else (if j < 595 then (if j < 591 then (if j = 590 then 0x803f48674c5f5931134753bff2d5aa68eb3 else 0) else (if j < 594 then (if j = 591 then 0x803f3723a758edb2e59d62bff305a965280 else 0) else (if j = 594 then 0x803ff823515859c16b4f567f3311af68ea1 else 0))) else (if j < 596 then (if j = 595 then 0x803ce8e30b648e211bff50fc5329b96d2c0 else 0) else (if j < 597 then (if j = 596 then 0x803a78ab236adb300753593963c1b97169b else 0) else (if j = 597 then 0x803d18433d5fa280070c5bbb9359b46e699 else 0)))))) else (if j < 696 then (if j < 677 then (if j < 632 then (if j < 630 then (if j = 598 then 0x803d29870f5b11b023ff4f3a0371c3716bf else 0) else (if j < 631 then (if j = 630 then 0x800018ea6e46a1646b11966a237a3a54a9b else 0) else (if j = 631 then 0x800019de742e65256eb29aea039a414fa90 else 0))) else (if j < 634 then (if j = 632 then 0x800017125a5ad9a77afc93a8f3c2265d699 else 0) else (if j < 635 then (if j = 634 then 0x80001b7693441d35824fcba563ee095721b else 0) else (if j = 635 then 0x80001b5e6b44df659a51c76493fa1858622 else 0)))) else (if j < 691 then (if j < 680 then (if j = 677 then 0x800019fed140181702715263ebe93284a3b else 0) else (if j < 688 then (if j = 680 then 0x80001b8e9b3359e6a27454e41bd13782238 else 0) else (if j = 688 then 0x80001d0655459ee4ae40d364f38e1b55211 else 0))) else (if j < 693 then (if j = 691 then 0x80001ac28f4d9c25aa5fc7a543f60b58a24 else 0) else (if j < 694 then (if j = 693 then 0x80001c8e3d449de5aa49cf24b3d21b55614 else 0) else (if j = 694 then 0x80001d4a2149df94924dd16493822655a15 else 0))))) else (if j < 704 then (if j < 700 then (if j < 698 then (if j = 696 then 0x80001b925c501da52e5ec9e4e3c21858223 else 0) else (if j < 699 then (if j = 698 then 0x80001e9e12355db4da66dbe4937e195020f else 0) else (if j = 699 then 0x80001cf202491e15566dcd6453c61f55620 else 0))) else (if j < 701 then (if j = 700 then 0x80001f01df3adec4926adc24b34a2850209 else 0) else (if j < 702 then (if j = 701 then 0x80001fe19044e073be73d863f3463252a11 else 0) else (if j = 702 then 0x80001d0e194fdcc49a75d124d37a1f54a1f else 0)))) else (if j < 710 then (if j < 705 then (if j = 704 then 0x80001ed1cb47df53fa73d864b332315220d else 0) else (if j < 706 then (if j = 705 then 0x80001f799e3fdce49e94da64835e274f612 else 0) else (if j = 706 then 0x8009affd4a4b60741e7fc8e3044e2d5b200 else 0))) else (if j < 747 then (if j = 710 then 0x803ff88128a463a7f9e92fa90b25eb5c291 else 0) else (if j < 748 then (if j = 747 then 0x800cfffd0d4f6004ca87bce254da2c5fa05 else 0) else (if j = 748 then 0x800caffd0f4d61c44690bf2294a2355f5ff else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 77 oHint uHint (77+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 77 oHint uHint (77+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 77 oHint uHint (77+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 77 oHint uHint (77+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 77 oHint uHint (77+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 77 oHint uHint (77+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 77 oHint uHint (77+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 77 oHint uHint (77+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 77 oHint uHint (77+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 77 oHint uHint (77+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 77 oHint uHint (77+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 77 oHint uHint (77+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 77 oHint uHint (77+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 77 oHint uHint (77+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 77 oHint uHint (77+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 77 oHint uHint (77+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 77 oHint uHint (77+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 77 oHint uHint (77+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 77 oHint uHint (77+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 77 oHint uHint (77+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 77 oHint uHint (77+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 77 oHint uHint (77+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 77 oHint uHint (77+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 77 oHint uHint (77+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 77 oHint uHint (77+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 77 oHint uHint (77+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 77 oHint uHint (77+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 77 oHint uHint (77+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 77 oHint uHint (77+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 77 oHint uHint (77+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 77 oHint uHint (77+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 77 oHint uHint (77+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 77 oHint uHint (77+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 77 oHint uHint (77+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 77 oHint uHint (77+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 77 oHint uHint (77+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 77 oHint uHint (77+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 77 oHint uHint (77+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 77 oHint uHint (77+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 77 oHint uHint (77+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 77 oHint uHint (77+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 77 oHint uHint (77+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 77 oHint uHint (77+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 77 oHint uHint (77+k)) 688 16 := by
  decide +kernel


private theorem pass704 :
    segment (fun k => checkPair 77 oHint uHint (77+k)) 704 2 := by
  decide +kernel


theorem checked : Rows 77 78 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 pass192) (append_segment pass208 (append_segment pass224 pass240))) (append_segment (append_segment pass256 (append_segment pass272 pass288)) (append_segment pass304 (append_segment pass320 pass336))))) (append_segment (append_segment (append_segment (append_segment pass352 pass368) (append_segment pass384 (append_segment pass400 pass416))) (append_segment (append_segment pass432 (append_segment pass448 pass464)) (append_segment pass480 (append_segment pass496 pass512)))) (append_segment (append_segment (append_segment pass528 (append_segment pass544 pass560)) (append_segment pass576 (append_segment pass592 pass608))) (append_segment (append_segment pass624 (append_segment pass640 pass656)) (append_segment pass672 (append_segment pass688 pass704))))))

end Row077

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
