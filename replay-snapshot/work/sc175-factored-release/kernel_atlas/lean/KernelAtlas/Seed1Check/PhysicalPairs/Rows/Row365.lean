import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row365

private def oHint (j : Nat) : Nat := (if j < 571 then (if j < 550 then (if j < 543 then (if j < 534 then (if j < 532 then (if j = 531 then 0x743d249894f07ff475602d199f0b937dc50 else 0) else (if j < 533 then (if j = 532 then 0x727db5682bf9fff35db2231caf03ad7ec26 else 0) else (if j = 533 then 0x6ffdd4f026f7fff445a22f9a1f3ba47703b else 0))) else (if j < 535 then (if j = 534 then 0x6bfd857826f3bff44990265e3f03828640f else 0) else (if j < 536 then (if j = 535 then 0x65bb968006edfff4219425605f13498b80e else 0) else (if j = 536 then 0x74be6424d9ff3ac465541c997fffb571c67 else 0)))) else (if j < 546 then (if j < 544 then (if j = 543 then 0x6fbb365c01f4ba73c9ef26a00e23987d436 else 0) else (if j < 545 then (if j = 544 then 0x737d955c25fffcf3b1bd209bdf13d36f056 else 0) else (if j = 545 then 0x70f7b73001e9b8039a1931604d6f667dc66 else 0))) else (if j < 547 then (if j = 546 then 0x6abe25f807fffee3b996159f9f73ac7c41e else 0) else (if j < 549 then (if j = 547 then 0x6938776401e4fad3dde32ce22de73b8b02f else 0) else (if j = 549 then 0x6c77275001e439e3f9f4349f9de7387f86c else 0))))) else (if j < 565 then (if j < 562 then (if j < 551 then (if j = 550 then 0x6976f73001dfb924bde83a201dc3278305e else 0) else (if j < 552 then (if j = 551 then 0x6375b80001da7764f1db33a3bd8efd8cc4d else 0) else (if j = 552 then 0x6834385001d7b3f4aa1839244cb30c8a45f else 0))) else (if j < 563 then (if j = 562 then 0xb8d48ffe4c47084aa966b04c64e9e9d39f2 else 0) else (if j < 564 then (if j = 563 then 0xb6d46ffe04434aeac98cb24d34a1cada5f5 else 0) else (if j = 564 then 0xb9d4effe243b0cfa9977ac0b8525e5d95f2 else 0)))) else (if j < 568 then (if j < 566 then (if j = 565 then 0xb5148ffe254a0c79f96aabcd34f1d2d6a02 else 0) else (if j < 567 then (if j = 566 then 0xb595cffdf9454cca1d9ba44e34f5d4db5fb else 0) else (if j = 567 then 0xb3557ffe5354c769e564a50ea51df2cf1f9 else 0))) else (if j < 569 then (if j = 568 then 0xb315cffe1b534c196d77a20ef501d8d4e09 else 0) else (if j < 570 then (if j = 569 then 0xb455fffe2150886a2589a78ee4d9dfd41fb else 0) else (if j = 570 then 0xbbd47ffe29428dca5959b78a54b9cdd7e10 else 0)))))) else (if j < 693 then (if j < 635 then (if j < 574 then (if j < 572 then (if j = 571 then 0xb5951ffe0c504aea0581af0e5481c2d6e0e else 0) else (if j < 573 then (if j = 572 then 0xbe15fffe3847c92ac562b60a94b1e7d5a02 else 0) else (if j = 573 then 0xb6d4bffe4b5609e9c949b24d04a5d5d0a12 else 0))) else (if j < 633 then (if j = 574 then 0xba558ffe4a4d8bd9b152aa0b950debd5208 else 0) else (if j < 634 then (if j = 633 then 0x29d26681aa9648871ffffe9b0b783831289 else 0) else (if j = 634 then 0x2b512715e58488d6a7fffadb3b403b3ae7b else 0)))) else (if j < 690 then (if j < 688 then (if j = 635 then 0x36cfc6b9f57e0be6cfe6ffda7a7c393baa3 else 0) else (if j < 689 then (if j = 688 then 0x474fd7aa1171cc671fa5ffd869a87646290 else 0) else (if j = 689 then 0x39117769d18b87f773beffd96a8c713a27b else 0))) else (if j < 691 then (if j = 690 then 0x3d90a659b39b4817d7c6ffd7faa86e3629d else 0) else (if j < 692 then (if j = 691 then 0x300f2671cb9806571bfffd591b784333a99 else 0) else (if j = 692 then 0x430fe73da4a50478179fffd73a749a33295 else 0))))) else (if j < 699 then (if j < 696 then (if j < 694 then (if j = 693 then 0x48102799d786ca67a390ffd859b48e3de95 else 0) else (if j < 695 then (if j = 694 then 0x520f17a1e27c4d37678dffd6f94c8d452aa else 0) else (if j = 695 then 0x584fa771b09389f83372ffd5593cb941ea8 else 0))) else (if j < 697 then (if j = 696 then 0x428e1699ca92895753ceffd77a6c6239eb3 else 0) else (if j < 698 then (if j = 697 then 0x388ef77db896073737c4ffd97aa0673269e else 0) else (if j = 698 then 0x4a0e88020872cc273b91ffd8e9648140ea4 else 0)))) else (if j < 702 then (if j < 700 then (if j = 699 then 0x4b0dd76983988b475facffd789cc79386c7 else 0) else (if j < 701 then (if j = 700 then 0x590f28dd93868bb7a76fffd638f8bb426a6 else 0) else (if j = 701 then 0x5b0e49316c7dcff6f38effd618d094466ca else 0))) else (if j < 703 then (if j = 702 then 0x534d379977a108c77fa9ffd529c0963aec8 else 0) else (if j < 705 then (if j = 703 then 0x5bceb7f124aa0a481785ffd4693cbb3becc else 0) else (if j = 705 then 0x5acdd9a0f1a649e75b92ffd4f924bc3a6cd else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 464 then (if j < 459 then (if j < 440 then (if j < 421 then (if j = 420 then 0x803ff8ad3980f240535e466d65d33d92114 else 0) else (if j = 421 then 0x803ff7b184745fd40bc34c6ea5eb1f92103 else 0)) else (if j < 458 then (if j = 440 then 0x803ff54ca69d6da8ba8e546c5733047f913 else 0) else (if j = 458 then 0x803ff8c8e977f7368df545f2da9d17941a2 else 0))) else (if j < 461 then (if j < 460 then (if j = 459 then 0x803ff7155b8d70e60e1e4d315ae1288f594 else 0) else (if j = 460 then 0x803ff5dd3a876fb6a6914df22af52f8759b else 0)) else (if j < 462 then (if j = 461 then 0x803ff7ccfd8e31561a424df35a8d228c197 else 0) else (if j < 463 then (if j = 462 then 0x803ff6e1297f74767e4240b18b552e93d8d else 0) else (if j = 463 then 0x803ff6b132986dd642594431fb45438f97a else 0))))) else (if j < 640 then (if j < 508 then (if j < 465 then (if j = 464 then 0x803ff6e5197535469a644b322ad51a8c9a8 else 0) else (if j = 465 then 0x803ff68ce88272d6de8c42f2bb31358cd90 else 0)) else (if j < 509 then (if j = 508 then 0x803ff7890783afc74a4142b2eaed398e194 else 0) else (if j = 509 then 0x803ff768bc6db4a7d67941f36add2d8b9a7 else 0))) else (if j < 710 then (if j < 685 then (if j = 640 then 0x800016b996915969ba76416cca1dd891987 else 0) else (if j = 685 then 0x80001d14719f2724fe21c759083dfc51205 else 0)) else (if j < 719 then (if j = 710 then 0x800014e9ca9f1ad6932d31eeaa9df195563 else 0) else (if j < 750 then (if j = 719 then 0x8006bffc72872623b22cce1a2829e156de3 else 0) else (if j = 750 then 0x800ecffcf74be6653a2661a7a9222676dba else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 365 oHint uHint (365+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 365 oHint uHint (365+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 365 oHint uHint (365+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 365 oHint uHint (365+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 365 oHint uHint (365+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 365 oHint uHint (365+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 365 oHint uHint (365+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 365 oHint uHint (365+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 365 oHint uHint (365+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 365 oHint uHint (365+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 365 oHint uHint (365+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 365 oHint uHint (365+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 365 oHint uHint (365+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 365 oHint uHint (365+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 365 oHint uHint (365+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 365 oHint uHint (365+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 365 oHint uHint (365+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 365 oHint uHint (365+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 365 oHint uHint (365+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 365 oHint uHint (365+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 365 oHint uHint (365+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 365 oHint uHint (365+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 365 oHint uHint (365+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 365 oHint uHint (365+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 365 oHint uHint (365+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 365 oHint uHint (365+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 365 oHint uHint (365+k)) 416 2 := by
  decide +kernel


theorem checked : Rows 365 366 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192)))) (append_segment (append_segment (append_segment pass208 (append_segment pass224 pass240)) (append_segment (append_segment pass256 pass272) (append_segment pass288 pass304))) (append_segment (append_segment pass320 (append_segment pass336 pass352)) (append_segment (append_segment pass368 pass384) (append_segment pass400 pass416)))))

end Row365

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
