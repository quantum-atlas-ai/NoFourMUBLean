import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row264

private def oHint (j : Nat) : Nat := (if j = 604 then 0x52eb9ffcf6820ad4f31ae74f46494b4cb60 else 0)

private def uHint (j : Nat) : Nat := (if j < 608 then (if j < 475 then (if j < 289 then (if j < 270 then (if j < 268 then (if j < 267 then (if j = 266 then 0x80014efe0d4f1e64f5d5ffe03395c427eaf else 0) else (if j = 267 then 0x8000dee9fe4e5f64c1e9ffe0a345ce272b6 else 0)) else (if j < 269 then (if j = 268 then 0x80037ede104ce0c481d9ffe0f2e5d22cab0 else 0) else (if j = 269 then 0x8002cebe1443a104f9e1ffe132f9d628ab3 else 0))) else (if j < 285 then (if j < 271 then (if j = 270 then 0x8000afedfe4460747dd0ffe04355b634e9c else 0) else (if j = 271 then 0x80001e75fa436204ee01f7e292b5ee28ab6 else 0)) else (if j < 286 then (if j = 285 then 0x80001965767e32d33645975ef6da8a3a68a else 0) else (if j < 287 then (if j = 286 then 0x80035eca1547226455e1ffe25245e32d6af else 0) else (if j = 287 then 0x8001ee86114063648df3ffe2a225ec296b8 else 0))))) else (if j < 467 then (if j < 292 then (if j < 290 then (if j = 289 then 0x8004de66293fe324b9dfffe25249e32d6ae else 0) else (if j = 290 then 0x80065e9615482284e5c5ffe012f5da2f2a8 else 0)) else (if j < 440 then (if j = 292 then 0x80001d45c0741a36c1cd936259f1ae33696 else 0) else (if j < 466 then (if j = 440 then 0x800015c533cf923a9a4ebe1d5979595de01 else 0) else (if j = 466 then 0x803ff58e7f788d764fd170f04259f444b9b else 0)))) else (if j < 470 then (if j < 469 then (if j = 467 then 0x803ff5ba5479cb57bfb3772de2b9f63e7a6 else 0) else (if j = 469 then 0x803ff5c66978c96773d2756f0286053ef97 else 0)) else (if j < 471 then (if j = 470 then 0x803ff5aa72798ac76fb7762e82960341b8f else 0) else (if j < 473 then (if j = 471 then 0x803ff5027d7bcb7743ce7a2f2246054038d else 0) else (if j = 473 then 0x803ff496537e4de81bac7e6d32a5e93dbaa else 0)))))) else (if j < 548 then (if j < 538 then (if j < 536 then (if j < 476 then (if j = 475 then 0x803ff46e67800ce80fad80eda26df93e394 else 0) else (if j = 476 then 0x803ff546607e0bc7bfaf78ee22a1f84338e else 0)) else (if j < 537 then (if j = 536 then 0x8000162fc3a69cd53d008b3b2536803c55d else 0) else (if j = 537 then 0x80056e8d34831c04d629ffdd752a6618616 else 0))) else (if j < 541 then (if j < 539 then (if j = 538 then 0x80009ecd1a769ef4be3bffdb35e2790f21e else 0) else (if j = 539 then 0x8000bee5327f9d94e605ffdd85ae7711600 else 0)) else (if j < 542 then (if j = 541 then 0x80001e3d0e769ff5862af39b168e7213a19 else 0) else (if j < 544 then (if j = 542 then 0x80001ded337da0b50e10ee1d361a8019606 else 0) else (if j = 544 then 0x8000158fa68be0c738f394f585a2903258a else 0))))) else (if j < 556 then (if j < 553 then (if j < 552 then (if j = 548 then 0x8000154b549ba1b6713aa93564c6a11fdaa else 0) else (if j = 552 then 0x8000163f5e8e5f87251ebd34a3fab10e5cc else 0)) else (if j < 554 then (if j = 553 then 0x800016634c981da6a13fb8f4f41aa4159c2 else 0) else (if j < 555 then (if j = 554 then 0x8001be2119859ef4d228ffddc5067612a20 else 0) else (if j = 555 then 0x80001e312c8f5ed4a9f5fe20b49e7b14606 else 0)))) else (if j < 559 then (if j < 558 then (if j = 556 then 0x80001d910e7aa1e55e30eb5bd64e7e18e1e else 0) else (if j = 558 then 0x80001d914288605519efea1fd5a2791edfc else 0)) else (if j < 560 then (if j = 559 then 0x80001cd52f8021f5ba10dc9db67a7423611 else 0) else (if j < 561 then (if j = 560 then 0x80001ce9248921a57609e69f359e771fa14 else 0) else (if j = 561 then 0x80001de90a859fb56a12f65dc5a27115a17 else 0))))))) else (if j < 628 then (if j < 617 then (if j < 612 then (if j < 610 then (if j < 609 then (if j = 608 then 0x803ffbca185024384965bfdda6adda46e7f else 0) else (if j = 609 then 0x803ffbda0c48a7b87549b2df2761e247265 else 0)) else (if j < 611 then (if j = 610 then 0x803ffc126a5ade06f98ac35ca651fc4028f else 0) else (if j = 611 then 0x803ffbf65c4f2167d962bc1e66c5f93fe78 else 0))) else (if j < 614 then (if j < 613 then (if j = 612 then 0x803ffbbe425e9f58d52fc1a02635f23c680 else 0) else (if j = 613 then 0x803ffc5a877357b79d35c2e0a55e1438e93 else 0)) else (if j < 615 then (if j = 614 then 0x803ffc82a46818b77535bb6135e21e37682 else 0) else (if j < 616 then (if j = 615 then 0x803ffcea965d1c765562b69f86261040a88 else 0) else (if j = 616 then 0x803ffc7a335922286115b7a1162dec44a80 else 0))))) else (if j < 623 then (if j < 620 then (if j < 619 then (if j = 617 then 0x803ffc261b4a6727157c995de82dcd6564a else 0) else (if j = 619 then 0x800015cd7eab5a990670d64f860e37466db else 0)) else (if j < 621 then (if j = 620 then 0x8000153570b758297a7de78e056a4d392f6 else 0) else (if j < 622 then (if j = 621 then 0x800015f95ab1da495e5de08f05ba463e2e1 else 0) else (if j = 622 then 0x8000155143b55a99ea66e7cda5564f3b6f6 else 0)))) else (if j < 625 then (if j < 624 then (if j = 623 then 0x8000159959ae1ad9567cdb0ea5d23842af2 else 0) else (if j = 624 then 0x8000154d59b5571a0e82eb0cf5324d3aeff else 0)) else (if j < 626 then (if j = 625 then 0x800014f11dba582a8a8def8be4fe4f3731a else 0) else (if j < 627 then (if j = 626 then 0x800015951bbbd74a4a7df18c951e5333b08 else 0) else (if j = 627 then 0x8000157528be960ab268facc449e622f709 else 0)))))) else (if j < 643 then (if j < 638 then (if j < 632 then (if j < 629 then (if j = 628 then 0x8000161904b0da6a1a7bdf8d25ca3444ef8 else 0) else (if j = 629 then 0x800015090ebe56bb0a7cfb0b348a5f31f19 else 0)) else (if j < 636 then (if j = 632 then 0x800013d53acc4bbb86f2e58bc512404c6fc else 0) else (if j < 637 then (if j = 636 then 0x803ff9e2bf3b6fd52996db057d459e37e6c else 0) else (if j = 637 then 0x803ffa4ab5482c753985e106ec75ab34e70 else 0)))) else (if j < 640 then (if j < 639 then (if j = 638 then 0x803ff9f2d233b185b162d482fdd5ae38278 else 0) else (if j = 639 then 0x803ff986be2b7375fd7ecc84be519c3a267 else 0)) else (if j < 641 then (if j = 640 then 0x803ffa6ea838aee62565d845fd4db73226b else 0) else (if j < 642 then (if j = 641 then 0x803ff9ce9539b085e98ed7082d5d9b32e60 else 0) else (if j = 642 then 0x803ffa76943aad6535c2df489cada634254 else 0))))) else (if j < 707 then (if j < 645 then (if j < 644 then (if j = 643 then 0x803ffa7a8044ac75b59cdfc9fc59ad3065a else 0) else (if j = 644 then 0x803ffaf685466994f5cfe74a3bc1b63224e else 0)) else (if j < 670 then (if j = 645 then 0x803ffa7abe362de545a3d6858d45aa3ca5d else 0) else (if j < 671 then (if j = 670 then 0x80001995adc3dce505cff04b06b6a02fa80 else 0) else (if j = 671 then 0x80001789bc972a47d16fad8f78c66758a56 else 0)))) else (if j < 767 then (if j < 709 then (if j = 707 then 0x803ff9feaf46af94b192e5c61cb19f34667 else 0) else (if j = 709 then 0x803ffa2e7b436f3535aae6096c7da12e654 else 0)) else (if j < 780 then (if j = 767 then 0x803ff6198db13f35d8bf6395f9cb8f4a5e6 else 0) else (if j < 782 then (if j = 780 then 0x803f86655fb23ff45d2854d8c9d78b52dd3 else 0) else (if j = 782 then 0x803ee6c547b1fff580e2599939a7794d9ec else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 264 oHint uHint (264+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 264 oHint uHint (264+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 264 oHint uHint (264+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 264 oHint uHint (264+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 264 oHint uHint (264+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 264 oHint uHint (264+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 264 oHint uHint (264+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 264 oHint uHint (264+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 264 oHint uHint (264+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 264 oHint uHint (264+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 264 oHint uHint (264+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 264 oHint uHint (264+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 264 oHint uHint (264+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 264 oHint uHint (264+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 264 oHint uHint (264+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 264 oHint uHint (264+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 264 oHint uHint (264+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 264 oHint uHint (264+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 264 oHint uHint (264+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 264 oHint uHint (264+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 264 oHint uHint (264+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 264 oHint uHint (264+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 264 oHint uHint (264+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 264 oHint uHint (264+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 264 oHint uHint (264+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 264 oHint uHint (264+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 264 oHint uHint (264+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 264 oHint uHint (264+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 264 oHint uHint (264+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 264 oHint uHint (264+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 264 oHint uHint (264+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 264 oHint uHint (264+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 264 oHint uHint (264+k)) 512 7 := by
  decide +kernel


theorem checked : Rows 264 265 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112))) (append_segment (append_segment (append_segment pass128 pass144) (append_segment pass160 pass176)) (append_segment (append_segment pass192 pass208) (append_segment pass224 pass240)))) (append_segment (append_segment (append_segment (append_segment pass256 pass272) (append_segment pass288 pass304)) (append_segment (append_segment pass320 pass336) (append_segment pass352 pass368))) (append_segment (append_segment (append_segment pass384 pass400) (append_segment pass416 pass432)) (append_segment (append_segment pass448 pass464) (append_segment pass480 (append_segment pass496 pass512))))))

end Row264

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
