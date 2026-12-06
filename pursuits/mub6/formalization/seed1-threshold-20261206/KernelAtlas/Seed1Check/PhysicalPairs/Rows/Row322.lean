import KernelAtlas.Seed1Check.PhysicalPairs.CachedBridge

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row322

private def oHint (j : Nat) : Nat := (if j < 372 then (if j < 354 then (if j < 351 then (if j < 349 then (if j = 348 then 0xbda42c4d6186826d42029cd7471939ffd22 else 0) else (if j < 350 then (if j = 349 then 0xc124fc016b87822eadafa195974d38ffd20 else 0) else (if j = 350 then 0xc2a4dc395484092de988a415e76cfeffd44 else 0))) else (if j < 352 then (if j = 351 then 0xc8a6ac3d6a8009df511bad53c778efffd4e else 0) else (if j < 353 then (if j = 352 then 0xc265fb697d848abffcf0a354878d29f7949 else 0) else (if j = 353 then 0xcaa91c2d667a0e0fd4d4b153f748eaffd4b else 0)))) else (if j < 357 then (if j < 355 then (if j = 354 then 0xc727fbcd747e0dafdcd2ae13f77902ffd31 else 0) else (if j < 356 then (if j = 355 then 0xc568ebb57c79d31ffc80ae54674521f593d else 0) else (if j = 356 then 0xc8e99be57278d06ffcaeb8d3674d03f5143 else 0))) else (if j < 358 then (if j = 357 then 0xc7aa7c01807611fffc8ab612574d3af1d30 else 0) else (if j < 359 then (if j = 358 then 0xc76a2c1d7b764e7f9cd8b012878919ffd23 else 0) else (if j = 359 then 0xc66bac115c7153ef30d1b5959720feffd10 else 0))))) else (if j < 449 then (if j < 375 then (if j < 373 then (if j = 372 then 0xcbecac215671523ffcbcc4539714f0f5132 else 0) else (if j < 374 then (if j = 373 then 0xcb6dcc655b6d94dffc89c4d416b128f5503 else 0) else (if j = 374 then 0xc9ad1c51636f50cfb8d3ba52876508ffd13 else 0))) else (if j < 441 then (if j = 375 then 0xc86c1bed7072911ffcbbc411875d29e8d37 else 0) else (if j < 442 then (if j = 441 then 0xca2c1c456270d36fd89ebc93f70919ffcf7 else 0) else (if j = 442 then 0xc9edacc5766bd37f8890ba9316d15cffcd3 else 0)))) else (if j < 452 then (if j < 450 then (if j = 449 then 0xc8305c495366553ffcb1d753967d5fde8ee else 0) else (if j < 451 then (if j = 450 then 0xca6d6c5d6a6dd1dffcabc491c7253df68f1 else 0) else (if j = 451 then 0xcd716d014b62954ffc98cfd4164d4cfb8af else 0))) else (if j < 454 then (if j < 453 then (if j = 452 then 0xca6d7c0d536ed33ffcbecdd346f912eb519 else 0) else (if j = 453 then 0xc9f01c314768944ffcc9ce5386e918ec50d else 0)) else (if j < 455 then (if j = 454 then 0xc9af5c69696a91bffcbacc1097255dea4f6 else 0) else (if j = 455 then 0xca32ed09555d136ffcc0d952866188ef88e else 0))))))

private def uHint (j : Nat) : Nat := (if j < 477 then (if j < 459 then (if j < 440 then (if j = 401 then 0x803bfffe2b1e9db8fd4ff45446c2dc39969 else 0) else (if j = 440 then 0x803b633578bc502b7eea4ee2c76707ed401 else 0)) else (if j < 460 then (if j = 459 then 0x800017aa62636ca4b63572a4560b2164db7 else 0) else (if j = 460 then 0x8000168e49626ca55a6e6f23c62b33681a7 else 0))) else (if j < 484 then (if j < 482 then (if j = 477 then 0x803b6ffd824cd6b8e5b6f25606a6ce48131 else 0) else (if j = 482 then 0x803a6ffd435298c895ceef9736bed54a913 else 0)) else (if j < 569 then (if j = 484 then 0x803a2ffd9041961945c5ec5676e2e546123 else 0) else (if j < 697 then (if j = 569 then 0x800017b65c9ad5aa2d616e652921a0c2d06 else 0) else (if j = 697 then 0x8000158b1c56a3c6923f999ad74aa91b707 else 0)))))

private theorem pass000 :
    segment (fun k => checkPair 322 oHint uHint (322+k)) 0 16 := by
  exact cached_segment 322 oHint uHint 0 16 (by decide) (by decide) (by decide +kernel)


private theorem pass016 :
    segment (fun k => checkPair 322 oHint uHint (322+k)) 16 16 := by
  exact cached_segment 322 oHint uHint 16 16 (by decide) (by decide) (by decide +kernel)


private theorem pass032 :
    segment (fun k => checkPair 322 oHint uHint (322+k)) 32 16 := by
  exact cached_segment 322 oHint uHint 32 16 (by decide) (by decide) (by decide +kernel)


private theorem pass048 :
    segment (fun k => checkPair 322 oHint uHint (322+k)) 48 16 := by
  exact cached_segment 322 oHint uHint 48 16 (by decide) (by decide) (by decide +kernel)


private theorem pass064 :
    segment (fun k => checkPair 322 oHint uHint (322+k)) 64 16 := by
  exact cached_segment 322 oHint uHint 64 16 (by decide) (by decide) (by decide +kernel)


private theorem pass080 :
    segment (fun k => checkPair 322 oHint uHint (322+k)) 80 16 := by
  exact cached_segment 322 oHint uHint 80 16 (by decide) (by decide) (by decide +kernel)


private theorem pass096 :
    segment (fun k => checkPair 322 oHint uHint (322+k)) 96 16 := by
  exact cached_segment 322 oHint uHint 96 16 (by decide) (by decide) (by decide +kernel)


private theorem pass112 :
    segment (fun k => checkPair 322 oHint uHint (322+k)) 112 16 := by
  exact cached_segment 322 oHint uHint 112 16 (by decide) (by decide) (by decide +kernel)


private theorem pass128 :
    segment (fun k => checkPair 322 oHint uHint (322+k)) 128 16 := by
  exact cached_segment 322 oHint uHint 128 16 (by decide) (by decide) (by decide +kernel)


private theorem pass144 :
    segment (fun k => checkPair 322 oHint uHint (322+k)) 144 16 := by
  exact cached_segment 322 oHint uHint 144 16 (by decide) (by decide) (by decide +kernel)


private theorem pass160 :
    segment (fun k => checkPair 322 oHint uHint (322+k)) 160 16 := by
  exact cached_segment 322 oHint uHint 160 16 (by decide) (by decide) (by decide +kernel)


private theorem pass176 :
    segment (fun k => checkPair 322 oHint uHint (322+k)) 176 16 := by
  exact cached_segment 322 oHint uHint 176 16 (by decide) (by decide) (by decide +kernel)


private theorem pass192 :
    segment (fun k => checkPair 322 oHint uHint (322+k)) 192 16 := by
  exact cached_segment 322 oHint uHint 192 16 (by decide) (by decide) (by decide +kernel)


private theorem pass208 :
    segment (fun k => checkPair 322 oHint uHint (322+k)) 208 16 := by
  exact cached_segment 322 oHint uHint 208 16 (by decide) (by decide) (by decide +kernel)


private theorem pass224 :
    segment (fun k => checkPair 322 oHint uHint (322+k)) 224 16 := by
  exact cached_segment 322 oHint uHint 224 16 (by decide) (by decide) (by decide +kernel)


private theorem pass240 :
    segment (fun k => checkPair 322 oHint uHint (322+k)) 240 16 := by
  exact cached_segment 322 oHint uHint 240 16 (by decide) (by decide) (by decide +kernel)


private theorem pass256 :
    segment (fun k => checkPair 322 oHint uHint (322+k)) 256 16 := by
  exact cached_segment 322 oHint uHint 256 16 (by decide) (by decide) (by decide +kernel)


private theorem pass272 :
    segment (fun k => checkPair 322 oHint uHint (322+k)) 272 16 := by
  exact cached_segment 322 oHint uHint 272 16 (by decide) (by decide) (by decide +kernel)


private theorem pass288 :
    segment (fun k => checkPair 322 oHint uHint (322+k)) 288 16 := by
  exact cached_segment 322 oHint uHint 288 16 (by decide) (by decide) (by decide +kernel)


private theorem pass304 :
    segment (fun k => checkPair 322 oHint uHint (322+k)) 304 16 := by
  exact cached_segment 322 oHint uHint 304 16 (by decide) (by decide) (by decide +kernel)


private theorem pass320 :
    segment (fun k => checkPair 322 oHint uHint (322+k)) 320 16 := by
  exact cached_segment 322 oHint uHint 320 16 (by decide) (by decide) (by decide +kernel)


private theorem pass336 :
    segment (fun k => checkPair 322 oHint uHint (322+k)) 336 16 := by
  exact cached_segment 322 oHint uHint 336 16 (by decide) (by decide) (by decide +kernel)


private theorem pass352 :
    segment (fun k => checkPair 322 oHint uHint (322+k)) 352 16 := by
  exact cached_segment 322 oHint uHint 352 16 (by decide) (by decide) (by decide +kernel)


private theorem pass368 :
    segment (fun k => checkPair 322 oHint uHint (322+k)) 368 16 := by
  exact cached_segment 322 oHint uHint 368 16 (by decide) (by decide) (by decide +kernel)


private theorem pass384 :
    segment (fun k => checkPair 322 oHint uHint (322+k)) 384 16 := by
  exact cached_segment 322 oHint uHint 384 16 (by decide) (by decide) (by decide +kernel)


private theorem pass400 :
    segment (fun k => checkPair 322 oHint uHint (322+k)) 400 16 := by
  exact cached_segment 322 oHint uHint 400 16 (by decide) (by decide) (by decide +kernel)


private theorem pass416 :
    segment (fun k => checkPair 322 oHint uHint (322+k)) 416 16 := by
  exact cached_segment 322 oHint uHint 416 16 (by decide) (by decide) (by decide +kernel)


private theorem pass432 :
    segment (fun k => checkPair 322 oHint uHint (322+k)) 432 16 := by
  exact cached_segment 322 oHint uHint 432 16 (by decide) (by decide) (by decide +kernel)


private theorem pass448 :
    segment (fun k => checkPair 322 oHint uHint (322+k)) 448 13 := by
  exact cached_segment 322 oHint uHint 448 13 (by decide) (by decide) (by decide +kernel)


theorem checked : Rows 322 323 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096))) (append_segment (append_segment pass112 (append_segment pass128 pass144)) (append_segment (append_segment pass160 pass176) (append_segment pass192 pass208)))) (append_segment (append_segment (append_segment pass224 (append_segment pass240 pass256)) (append_segment (append_segment pass272 pass288) (append_segment pass304 pass320))) (append_segment (append_segment (append_segment pass336 pass352) (append_segment pass368 pass384)) (append_segment (append_segment pass400 pass416) (append_segment pass432 pass448)))))

end Row322

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
