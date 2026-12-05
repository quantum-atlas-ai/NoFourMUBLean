import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row415

private def oHint (j : Nat) : Nat := (if j < 665 then (if j < 662 then (if j < 660 then (if j = 659 then 0xf6a3cffddf19128eb4e1f54a572d27fc0bb else 0) else (if j < 661 then (if j = 660 then 0xfa655ffe090193af44e0fd47f7bcf2f64ef else 0) else (if j = 661 then 0xfce51ffdc913914edd17fd48c798f5fb0d3 else 0))) else (if j < 663 then (if j = 662 then 0xf5e35f91e41f4f5ec10fffcaf6f54ef3090 else 0) else (if j < 664 then (if j = 663 then 0xf162dffdbf28904dc923efcbb75d69f4c87 else 0) else (if j = 664 then 0xf6642f79f51150dee919ffca375518f0cc6 else 0)))) else (if j < 668 then (if j < 666 then (if j = 665 then 0xf3a5cf0a121d51bf54c1ffc9d6e136eecd1 else 0) else (if j < 667 then (if j = 666 then 0xf5a53ffdff1c0f5ec0e6fc49474960f2896 else 0) else (if j = 667 then 0xf2e62f4a1b1110af08fdffc927812ee7cdc else 0))) else (if j < 670 then (if j < 669 then (if j = 668 then 0xfbe76ffe071392ef7c97fd06d75115fb4e3 else 0) else (if j = 669 then 0xf9e57ffdbb238f1e3932fbc9d76d3af7097 else 0)) else (if j < 671 then (if j = 670 then 0xeea76e85a737cc6d99a9ffcc86e529e80c9 else 0) else (if j = 671 then 0xf9673e499f25d34e456dffc77790eff010f else 0)))))

private def uHint (j : Nat) : Nat := (if j < 461 then (if j < 433 then (if j < 428 then (if j < 425 then (if j < 424 then (if j = 423 then 0x80001a9aa43f26c94cfba1a2e47a81accfb else 0) else (if j = 424 then 0x80001a42ab3b26f919239da244ae78afd05 else 0)) else (if j < 426 then (if j = 425 then 0x80001b2a8b3c66a9a4e6a062745e95b10ea else 0) else (if j < 427 then (if j = 426 then 0x80001ab6604b243979259d61e4d286ab906 else 0) else (if j = 427 then 0x80001b16145be3e94526a021a4e6a8a30f7 else 0)))) else (if j < 430 then (if j < 429 then (if j = 428 then 0x80001a7e4454e3c8e9519ee1e51e85a390b else 0) else (if j = 429 then 0x80001ac27840a53989209b6194be86b1cfd else 0)) else (if j < 431 then (if j = 430 then 0x80001b46265164e9651b9e6164caa9a9cef else 0) else (if j < 432 then (if j = 431 then 0x80001aaa0f5e6328fd5a9ae1054298a410b else 0) else (if j = 432 then 0x80001b5610586259ad289ba0e4faa2aa4fb else 0))))) else (if j < 438 then (if j < 435 then (if j < 434 then (if j = 433 then 0x80001ad6334da2b955619b61053a81ab507 else 0) else (if j = 434 then 0x80001b65de5fa21951539ee0c536a6a44f3 else 0)) else (if j < 436 then (if j = 435 then 0x80001b71d161a1f955559aa02552aba74f6 else 0) else (if j < 437 then (if j = 436 then 0x80001aa9dc702068c57e9be0e596989b913 else 0) else (if j = 437 then 0x80001ab9f06a5fc941699920b57696a0d17 else 0)))) else (if j < 458 then (if j < 439 then (if j = 438 then 0x80001b298d7e1f08d9839a2005bab19a50a else 0) else (if j = 439 then 0x80001ac1d16ca028e58d992045ba929fd13 else 0)) else (if j < 459 then (if j = 458 then 0x8000187a2d999ee8315c955f49b208679aa else 0) else (if j < 460 then (if j = 459 then 0x80001826549edd580d56936029c20a6ad90 else 0) else (if j = 460 then 0x800017b64592dcf8a19190de79a1f274dab else 0)))))) else (if j < 473 then (if j < 468 then (if j < 463 then (if j < 462 then (if j = 461 then 0x80001866339e9de84950931f09d61969995 else 0) else (if j = 462 then 0x800017fa4a8f9d083da0951f3995e1725ae else 0)) else (if j < 464 then (if j = 463 then 0x800018324b975b28458e949f5995f573994 else 0) else (if j < 466 then (if j = 464 then 0x800017d63a915ea88588921e99b1f06f9ba else 0) else (if j = 466 then 0x800016fa4f91a457e97389e659fa515bd32 else 0)))) else (if j < 470 then (if j < 469 then (if j = 468 then 0x800017063496e50871498ae66a364d58132 else 0) else (if j = 469 then 0x800017464495e34811608b65fa0e3d5c93f else 0)) else (if j < 471 then (if j = 470 then 0x8000166e578be338918c87a779d24d5f527 else 0) else (if j < 472 then (if j = 471 then 0x8000164e649463f88d5c87a81a0a445d91f else 0) else (if j = 472 then 0x800016ca3294e3f9094d89e75a12435a130 else 0))))) else (if j < 520 then (if j < 475 then (if j < 474 then (if j = 473 then 0x800015d24a8fa529416886a82a065f5a114 else 0) else (if j = 474 then 0x8000166a4f9a24b8fd2b88a81a463f59d21 else 0)) else (if j < 476 then (if j = 475 then 0x8000156e629024d9496a8568ea12515d909 else 0) else (if j < 508 then (if j = 476 then 0x80001682469123d8a9748726ea12455f12d else 0) else (if j = 508 then 0x8000183e34929b38d192949e895df2751ad else 0)))) else (if j < 780 then (if j < 766 then (if j = 520 then 0x800013179798153b4d227e57c955b197e30 else 0) else (if j < 767 then (if j = 766 then 0x8000174641889da921a98d6277a6717217d else 0) else (if j = 767 then 0x8000174a218ee11921778fa1d78e737b55c else 0))) else (if j < 781 then (if j = 780 then 0x8000172a1195a0b859ad906317d26776952 else 0) else (if j < 782 then (if j = 781 then 0x8000178e258f1fa8d18e91a1b7ca6b75168 else 0) else (if j = 782 then 0x8000175e0295e268cd7492e137da6c7bd4c else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 415 oHint uHint (415+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 415 oHint uHint (415+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 415 oHint uHint (415+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 415 oHint uHint (415+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 415 oHint uHint (415+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 415 oHint uHint (415+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 415 oHint uHint (415+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 415 oHint uHint (415+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 415 oHint uHint (415+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 415 oHint uHint (415+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 415 oHint uHint (415+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 415 oHint uHint (415+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 415 oHint uHint (415+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 415 oHint uHint (415+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 415 oHint uHint (415+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 415 oHint uHint (415+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 415 oHint uHint (415+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 415 oHint uHint (415+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 415 oHint uHint (415+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 415 oHint uHint (415+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 415 oHint uHint (415+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 415 oHint uHint (415+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 415 oHint uHint (415+k)) 352 16 := by
  decide +kernel


theorem checked : Rows 415 416 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 (append_segment pass192 pass208)) (append_segment pass224 (append_segment pass240 pass256))) (append_segment (append_segment pass272 (append_segment pass288 pass304)) (append_segment pass320 (append_segment pass336 pass352)))))

end Row415

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
