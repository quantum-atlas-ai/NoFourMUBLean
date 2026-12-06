import KernelAtlas.Seed1Check.PhysicalPairs.CachedBridge

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row319

private def oHint (j : Nat) : Nat := (if j < 449 then (if j < 358 then (if j < 354 then (if j < 352 then (if j = 351 then 0xba63ead168850dbf0539a41a07f88affd56 else 0) else (if j < 353 then (if j = 352 then 0xad223921a18ad27ffcc99a99a854ddd39c6 else 0) else (if j = 353 then 0xbc65fa8d678091cffcdcaad927e878f6583 else 0))) else (if j < 356 then (if j < 355 then (if j = 354 then 0xb7a48a05818592cffcc0a5d8f82495ecd92 else 0) else (if j = 355 then 0xb564f9e98182585ffc7aa698881caedb9bf else 0)) else (if j < 357 then (if j = 356 then 0xbae63a697180145ffcb3b0d827f492e6d98 else 0) else (if j = 357 then 0xb8e62a51787f175ffc86ad16d828bedc1ab else 0)))) else (if j < 374 then (if j < 372 then (if j < 359 then (if j = 358 then 0xb8a5fa29857e146ffcb7a8574850a2e7d9d else 0) else (if j = 359 then 0xbfa86aa9457c168ffcbdb1d8f7e460fd164 else 0)) else (if j < 373 then (if j = 372 then 0xbf28dab54b7a554ffcd0bb5817d079eb97f else 0) else (if j = 373 then 0xbe68eac5437a985ffca0b9d7d7b4a2e6975 else 0))) else (if j < 441 then (if j < 375 then (if j = 374 then 0xbd28ba915e78d51ffcceb217382486f1176 else 0) else (if j = 375 then 0xbca82a95627b54dffcc2ba56380cb1de58c else 0)) else (if j < 442 then (if j = 441 then 0xbe67baad517dd76ffc9bb357d7ec8bf1d6d else 0) else (if j = 442 then 0xbfe85b01527a98dffc7ab0d6a7f4b3f255a else 0))))) else (if j < 649 then (if j < 452 then (if j < 450 then (if j = 449 then 0xbeaafadd2977181ffcc7c816e790d5d8955 else 0) else (if j < 451 then (if j = 450 then 0xbee89acd537b564ffcabb8d62804b1e9964 else 0) else (if j = 451 then 0xc1ab0b2d2176590ffcaebfd79790b0ef536 else 0))) else (if j < 454 then (if j < 453 then (if j = 452 then 0xbfa96ac13d7a560ffccdc31747c494e416f else 0) else (if j = 453 then 0xbe2b1aa93075975ffcdec21777d09ae216c else 0)) else (if j < 455 then (if j = 454 then 0xbeaa0add4a78562ffcbfbe55280cd3e015f else 0) else (if j = 455 then 0xc1ac3b591e74178ffcc8c656279ce4e990f else 0)))) else (if j < 657 then (if j < 655 then (if j < 654 then (if j = 649 then 0x3d1521bf0ea2801b870b15fb99b48fc95e1 else 0) else (if j = 654 then 0x365420af25b1801c46c8073dca2c6ed85c6 else 0)) else (if j < 656 then (if j = 655 then 0x4ad812bed5a8c01c36be2774d998efbe1d8 else 0) else (if j = 656 then 0x3c17b04b04bd801d927d0eb88aa49fd81ac else 0))) else (if j < 748 then (if j < 747 then (if j = 657 then 0x4b17e2a2cab5001d0e6624f3b9dcfabd9dd else 0) else (if j = 747 then 0x7fab2cb64b189fc9a5c1522ee82c9bffd33 else 0)) else (if j < 749 then (if j = 748 then 0x7cea2a96d621a0e9a9894feec810deffd00 else 0) else (if j = 749 then 0x7c68768b6e379f3a917f51ee27e113ffcd3 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 457 then (if j < 415 then (if j < 406 then (if j < 404 then (if j = 403 then 0x8004f872494c7367d13f7c28e53e11ffc2f else 0) else (if j < 405 then (if j = 404 then 0x8004093a7150f23761027faa04de2effc09 else 0) else (if j = 405 then 0x8000591e6953ef47a1247eea54f61affc15 else 0))) else (if j < 409 then (if j < 407 then (if j = 406 then 0x8001c9da8a5aee670cec826ae4be36fb801 else 0) else (if j = 407 then 0x800368ea5b58719781107da9b5021affc22 else 0)) else (if j < 410 then (if j = 409 then 0x8003194a4d4cf067e92b8029351a12ffc21 else 0) else (if j = 410 then 0x8001aa0681512f9774e285ea04ae34fd401 else 0)))) else (if j < 444 then (if j < 440 then (if j = 415 then 0x800019c2625b711794c787a824b226f304c else 0) else (if j < 443 then (if j = 440 then 0x802f341d4eaa976ac2dc5a27c6daa5f0401 else 0) else (if j = 443 then 0x8038d75fff5b9b84260062bcb599dfb7c8f else 0))) else (if j < 447 then (if j < 445 then (if j = 444 then 0x8039e713ff63d984a1f460fe3555e3b10a7 else 0) else (if j = 445 then 0x8038f79fff5d18e42215603d1591dab8c98 else 0)) else (if j < 456 then (if j = 447 then 0x80398743ff5859a511f8617d35a5dbb18a7 else 0) else (if j = 456 then 0x8038b727ff5e557562175ffce5b1e5b18a6 else 0))))) else (if j < 506 then (if j < 477 then (if j < 459 then (if j = 457 then 0x80382657ff699854722b63bc257a05b3c87 else 0) else (if j < 460 then (if j = 459 then 0x800017c27c65ab2462396aeb14dafb97914 else 0) else (if j = 460 then 0x8000169a5e64eb25267266aa95031d9d4ec else 0))) else (if j < 504 then (if j < 503 then (if j = 477 then 0x80392f59416096c8ddc7d49ff582cc9ec01 else 0) else (if j = 503 then 0x8037b763ff5a19c4920861fc85c5dfbf869 else 0)) else (if j < 505 then (if j = 504 then 0x80380747ff5717d56a05613c95d9ddb7c89 else 0) else (if j = 505 then 0x8037362bff685944ca18657bc59a07b706e else 0)))) else (if j < 616 then (if j < 610 then (if j < 537 then (if j = 506 then 0x803736c7ff635a43e62a653ab5b602b9c73 else 0) else (if j = 537 then 0x803ff83475fae80569b55fe20d8f0e67456 else 0)) else (if j < 615 then (if j = 610 then 0x800018128469a8e4523170ebd5797ca621b else 0) else (if j = 615 then 0x80001946a567a8838a02776c15358b98a37 else 0))) else (if j < 635 then (if j < 617 then (if j = 616 then 0x800018e2665fec34d5ed71ab659569a4233 else 0) else (if j = 617 then 0x800018b24b58b024660f7269b5916898e77 else 0)) else (if j < 688 then (if j = 635 then 0x800013abfe3427e6a619876696068585966 else 0) else (if j = 688 then 0x80001563c446e6e651c38a25a6026a81195 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 319 oHint uHint (319+k)) 0 16 := by
  exact cached_segment 319 oHint uHint 0 16 (by decide) (by decide) (by decide +kernel)


private theorem pass016 :
    segment (fun k => checkPair 319 oHint uHint (319+k)) 16 16 := by
  exact cached_segment 319 oHint uHint 16 16 (by decide) (by decide) (by decide +kernel)


private theorem pass032 :
    segment (fun k => checkPair 319 oHint uHint (319+k)) 32 16 := by
  exact cached_segment 319 oHint uHint 32 16 (by decide) (by decide) (by decide +kernel)


private theorem pass048 :
    segment (fun k => checkPair 319 oHint uHint (319+k)) 48 16 := by
  exact cached_segment 319 oHint uHint 48 16 (by decide) (by decide) (by decide +kernel)


private theorem pass064 :
    segment (fun k => checkPair 319 oHint uHint (319+k)) 64 16 := by
  exact cached_segment 319 oHint uHint 64 16 (by decide) (by decide) (by decide +kernel)


private theorem pass080 :
    segment (fun k => checkPair 319 oHint uHint (319+k)) 80 16 := by
  exact cached_segment 319 oHint uHint 80 16 (by decide) (by decide) (by decide +kernel)


private theorem pass096 :
    segment (fun k => checkPair 319 oHint uHint (319+k)) 96 16 := by
  exact cached_segment 319 oHint uHint 96 16 (by decide) (by decide) (by decide +kernel)


private theorem pass112 :
    segment (fun k => checkPair 319 oHint uHint (319+k)) 112 16 := by
  exact cached_segment 319 oHint uHint 112 16 (by decide) (by decide) (by decide +kernel)


private theorem pass128 :
    segment (fun k => checkPair 319 oHint uHint (319+k)) 128 16 := by
  exact cached_segment 319 oHint uHint 128 16 (by decide) (by decide) (by decide +kernel)


private theorem pass144 :
    segment (fun k => checkPair 319 oHint uHint (319+k)) 144 16 := by
  exact cached_segment 319 oHint uHint 144 16 (by decide) (by decide) (by decide +kernel)


private theorem pass160 :
    segment (fun k => checkPair 319 oHint uHint (319+k)) 160 16 := by
  exact cached_segment 319 oHint uHint 160 16 (by decide) (by decide) (by decide +kernel)


private theorem pass176 :
    segment (fun k => checkPair 319 oHint uHint (319+k)) 176 16 := by
  exact cached_segment 319 oHint uHint 176 16 (by decide) (by decide) (by decide +kernel)


private theorem pass192 :
    segment (fun k => checkPair 319 oHint uHint (319+k)) 192 16 := by
  exact cached_segment 319 oHint uHint 192 16 (by decide) (by decide) (by decide +kernel)


private theorem pass208 :
    segment (fun k => checkPair 319 oHint uHint (319+k)) 208 16 := by
  exact cached_segment 319 oHint uHint 208 16 (by decide) (by decide) (by decide +kernel)


private theorem pass224 :
    segment (fun k => checkPair 319 oHint uHint (319+k)) 224 16 := by
  exact cached_segment 319 oHint uHint 224 16 (by decide) (by decide) (by decide +kernel)


private theorem pass240 :
    segment (fun k => checkPair 319 oHint uHint (319+k)) 240 16 := by
  exact cached_segment 319 oHint uHint 240 16 (by decide) (by decide) (by decide +kernel)


private theorem pass256 :
    segment (fun k => checkPair 319 oHint uHint (319+k)) 256 16 := by
  exact cached_segment 319 oHint uHint 256 16 (by decide) (by decide) (by decide +kernel)


private theorem pass272 :
    segment (fun k => checkPair 319 oHint uHint (319+k)) 272 16 := by
  exact cached_segment 319 oHint uHint 272 16 (by decide) (by decide) (by decide +kernel)


private theorem pass288 :
    segment (fun k => checkPair 319 oHint uHint (319+k)) 288 16 := by
  exact cached_segment 319 oHint uHint 288 16 (by decide) (by decide) (by decide +kernel)


private theorem pass304 :
    segment (fun k => checkPair 319 oHint uHint (319+k)) 304 16 := by
  exact cached_segment 319 oHint uHint 304 16 (by decide) (by decide) (by decide +kernel)


private theorem pass320 :
    segment (fun k => checkPair 319 oHint uHint (319+k)) 320 16 := by
  exact cached_segment 319 oHint uHint 320 16 (by decide) (by decide) (by decide +kernel)


private theorem pass336 :
    segment (fun k => checkPair 319 oHint uHint (319+k)) 336 16 := by
  exact cached_segment 319 oHint uHint 336 16 (by decide) (by decide) (by decide +kernel)


private theorem pass352 :
    segment (fun k => checkPair 319 oHint uHint (319+k)) 352 16 := by
  exact cached_segment 319 oHint uHint 352 16 (by decide) (by decide) (by decide +kernel)


private theorem pass368 :
    segment (fun k => checkPair 319 oHint uHint (319+k)) 368 16 := by
  exact cached_segment 319 oHint uHint 368 16 (by decide) (by decide) (by decide +kernel)


private theorem pass384 :
    segment (fun k => checkPair 319 oHint uHint (319+k)) 384 16 := by
  exact cached_segment 319 oHint uHint 384 16 (by decide) (by decide) (by decide +kernel)


private theorem pass400 :
    segment (fun k => checkPair 319 oHint uHint (319+k)) 400 16 := by
  exact cached_segment 319 oHint uHint 400 16 (by decide) (by decide) (by decide +kernel)


private theorem pass416 :
    segment (fun k => checkPair 319 oHint uHint (319+k)) 416 16 := by
  exact cached_segment 319 oHint uHint 416 16 (by decide) (by decide) (by decide +kernel)


private theorem pass432 :
    segment (fun k => checkPair 319 oHint uHint (319+k)) 432 16 := by
  exact cached_segment 319 oHint uHint 432 16 (by decide) (by decide) (by decide +kernel)


private theorem pass448 :
    segment (fun k => checkPair 319 oHint uHint (319+k)) 448 16 := by
  exact cached_segment 319 oHint uHint 448 16 (by decide) (by decide) (by decide +kernel)


theorem checked : Rows 319 320 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096))) (append_segment (append_segment pass112 (append_segment pass128 pass144)) (append_segment (append_segment pass160 pass176) (append_segment pass192 pass208)))) (append_segment (append_segment (append_segment pass224 (append_segment pass240 pass256)) (append_segment (append_segment pass272 pass288) (append_segment pass304 pass320))) (append_segment (append_segment (append_segment pass336 pass352) (append_segment pass368 pass384)) (append_segment (append_segment pass400 pass416) (append_segment pass432 pass448)))))

end Row319

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
