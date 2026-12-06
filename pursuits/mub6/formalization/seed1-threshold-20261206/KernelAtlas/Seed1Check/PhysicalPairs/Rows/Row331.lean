import KernelAtlas.Seed1Check.PhysicalPairs.CachedBridge

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row331

private def oHint (j : Nat) : Nat := (if j < 372 then (if j < 354 then (if j < 351 then (if j < 349 then (if j = 348 then 0xbc61ec8d5383474c2a049f5837652dffcff else 0) else (if j < 350 then (if j = 349 then 0xbfe2ac495c8446cd7db9a396b7912affcfe else 0) else (if j = 350 then 0xc0a25c7144818d3cc19ca49757b8f5ffd1e else 0))) else (if j < 352 then (if j = 351 then 0xc5e3ec695a7e4dce053aab95a7bce9ffd28 else 0) else (if j < 353 then (if j = 352 then 0xc4e3dbf965820d3f28faa71567c10effd17 else 0) else (if j = 353 then 0xc8661c655979519e94edaed5d78ce4ffd28 else 0)))) else (if j < 357 then (if j < 355 then (if j = 354 then 0xc5e54c19647c111eacecad5597b4fbffd10 else 0) else (if j < 356 then (if j = 355 then 0xca26fc5d6477553f5c7eb195576505ffd0a else 0) else (if j = 356 then 0xcd675c75587712bf64abb9946778e7ffd14 else 0))) else (if j < 358 then (if j = 357 then 0xcea8ccc96872d3cf7c7fba12f7591affcf9 else 0) else (if j < 359 then (if j = 358 then 0xc6a77c696e74d1ae60f4ae9457b514ffd03 else 0) else (if j = 359 then 0xc6a8fc654f7016fe34dcb3d71754f8ffcf5 else 0))))) else (if j < 449 then (if j < 375 then (if j < 373 then (if j = 372 then 0xd0aa5cb53f6f94cf6cb0c354c738d4ffd07 else 0) else (if j < 374 then (if j = 373 then 0xd12bed21466a178f587bc65536b90cffcd8 else 0) else (if j = 374 then 0xc92a2c995a6e543e8ce2b714778d02ffcfa else 0))) else (if j < 441 then (if j = 375 then 0xd36aecd94f6f128ffc98c8919764fafd0fe else 0) else (if j < 442 then (if j = 441 then 0xca296ca1556e969ec0afba95973112ffcdf else 0) else (if j = 442 then 0xca2b5d357068d65e50a6bb54d6d551ffcbb else 0)))) else (if j < 452 then (if j < 450 then (if j = 449 then 0xd4b01d75305f575ffc81de53d64132f20b8 else 0) else (if j < 451 then (if j = 450 then 0xcf6b7d09566a147f54a5c592d72d25ffcca else 0) else (if j = 451 then 0xd06f2da1405ed89ef497cf15b6493affc97 else 0))) else (if j < 454 then (if j < 453 then (if j = 452 then 0xd52c3cfd2d6ad51ffc99d19396fce5fe4e3 else 0) else (if j = 453 then 0xd52f3d3d2563966fe0a0d25426d8e9ffcd5 else 0)) else (if j < 455 then (if j = 454 then 0xd66eed994964134ff88fd39067012fffcb8 else 0) else (if j = 455 then 0xd532ae453a53d5dfb49de112f61d64ffc58 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 482 then (if j < 440 then (if j < 401 then (if j < 399 then (if j = 398 then 0x803c4ffda557d7e7ed8ff953469e5b435cd else 0) else (if j < 400 then (if j = 399 then 0x803c9ffe07385b981d64f89256b65a3c5f5 else 0) else (if j = 400 then 0x803caffe10339fb7b945f952d6b2543adf9 else 0))) else (if j < 404 then (if j = 401 then 0x803c3ffe2f23ddf8914df2d2a6e665395fb else 0) else (if j < 410 then (if j = 404 then 0x8000198e6351eee7d1089e2335c22ca1d36 else 0) else (if j = 410 then 0x80001a3a6854eb0808fca0a375b22d9c940 else 0)))) else (if j < 479 then (if j < 477 then (if j = 440 then 0x803a930d81be90cb3ee65ee0878f02e4801 else 0) else (if j < 478 then (if j = 477 then 0x803beffd914ed76879acf21416d65c44dc8 else 0) else (if j = 478 then 0x803bdffdb7455b27bda0f69396ce5a40dd3 else 0))) else (if j < 480 then (if j = 479 then 0x803aeffdad4e1638bd95f213b6de7740dc0 else 0) else (if j < 481 then (if j = 480 then 0x803b7ffdbb449c986d5af35406c6653fdd2 else 0) else (if j = 481 then 0x803b8ffd5f615607b9d9f5d446d266469a8 else 0))))) else (if j < 577 then (if j < 486 then (if j < 483 then (if j = 482 then 0x803adffd5954596825c3ef5526f265461ac else 0) else (if j < 484 then (if j = 483 then 0x803afffdf72b9ba85d96f0d3570a723b1dc else 0) else (if j = 484 then 0x803a6ffda04456c8d5baebd4771277421ba else 0))) else (if j < 569 then (if j = 486 then 0x803a9ffd655e52886debedd4c7027b47d99 else 0) else (if j < 575 then (if j = 569 then 0x800017ee5c9956fa394482e3091160c191e else 0) else (if j = 575 then 0x80001bb5a3622f2495d7b894b6860854ad0 else 0)))) else (if j < 582 then (if j < 578 then (if j = 577 then 0x80001b9594526c8631f1ba55267607536cd else 0) else (if j < 580 then (if j = 578 then 0x80001bb5a160a9c4a631b81576820c566ba else 0) else (if j = 580 then 0x80001b99994f65e63e5db895d6720e546bd else 0))) else (if j < 650 then (if j < 646 then (if j = 582 then 0x80001be1715a66b5ee4dbc95566a0c55eb1 else 0) else (if j = 646 then 0x80001b697b67ee55b5c1b755269606572c2 else 0)) else (if j < 652 then (if j = 650 then 0x80001b157a61a8f6f5f3b755e69a0956ab6 else 0) else (if j = 652 then 0x80001b7d7f602345aa8ab615f67e1b55eb0 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 331 oHint uHint (331+k)) 0 16 := by
  exact cached_segment 331 oHint uHint 0 16 (by decide) (by decide) (by decide +kernel)


private theorem pass016 :
    segment (fun k => checkPair 331 oHint uHint (331+k)) 16 16 := by
  exact cached_segment 331 oHint uHint 16 16 (by decide) (by decide) (by decide +kernel)


private theorem pass032 :
    segment (fun k => checkPair 331 oHint uHint (331+k)) 32 16 := by
  exact cached_segment 331 oHint uHint 32 16 (by decide) (by decide) (by decide +kernel)


private theorem pass048 :
    segment (fun k => checkPair 331 oHint uHint (331+k)) 48 16 := by
  exact cached_segment 331 oHint uHint 48 16 (by decide) (by decide) (by decide +kernel)


private theorem pass064 :
    segment (fun k => checkPair 331 oHint uHint (331+k)) 64 16 := by
  exact cached_segment 331 oHint uHint 64 16 (by decide) (by decide) (by decide +kernel)


private theorem pass080 :
    segment (fun k => checkPair 331 oHint uHint (331+k)) 80 16 := by
  exact cached_segment 331 oHint uHint 80 16 (by decide) (by decide) (by decide +kernel)


private theorem pass096 :
    segment (fun k => checkPair 331 oHint uHint (331+k)) 96 16 := by
  exact cached_segment 331 oHint uHint 96 16 (by decide) (by decide) (by decide +kernel)


private theorem pass112 :
    segment (fun k => checkPair 331 oHint uHint (331+k)) 112 16 := by
  exact cached_segment 331 oHint uHint 112 16 (by decide) (by decide) (by decide +kernel)


private theorem pass128 :
    segment (fun k => checkPair 331 oHint uHint (331+k)) 128 16 := by
  exact cached_segment 331 oHint uHint 128 16 (by decide) (by decide) (by decide +kernel)


private theorem pass144 :
    segment (fun k => checkPair 331 oHint uHint (331+k)) 144 16 := by
  exact cached_segment 331 oHint uHint 144 16 (by decide) (by decide) (by decide +kernel)


private theorem pass160 :
    segment (fun k => checkPair 331 oHint uHint (331+k)) 160 16 := by
  exact cached_segment 331 oHint uHint 160 16 (by decide) (by decide) (by decide +kernel)


private theorem pass176 :
    segment (fun k => checkPair 331 oHint uHint (331+k)) 176 16 := by
  exact cached_segment 331 oHint uHint 176 16 (by decide) (by decide) (by decide +kernel)


private theorem pass192 :
    segment (fun k => checkPair 331 oHint uHint (331+k)) 192 16 := by
  exact cached_segment 331 oHint uHint 192 16 (by decide) (by decide) (by decide +kernel)


private theorem pass208 :
    segment (fun k => checkPair 331 oHint uHint (331+k)) 208 16 := by
  exact cached_segment 331 oHint uHint 208 16 (by decide) (by decide) (by decide +kernel)


private theorem pass224 :
    segment (fun k => checkPair 331 oHint uHint (331+k)) 224 16 := by
  exact cached_segment 331 oHint uHint 224 16 (by decide) (by decide) (by decide +kernel)


private theorem pass240 :
    segment (fun k => checkPair 331 oHint uHint (331+k)) 240 16 := by
  exact cached_segment 331 oHint uHint 240 16 (by decide) (by decide) (by decide +kernel)


private theorem pass256 :
    segment (fun k => checkPair 331 oHint uHint (331+k)) 256 16 := by
  exact cached_segment 331 oHint uHint 256 16 (by decide) (by decide) (by decide +kernel)


private theorem pass272 :
    segment (fun k => checkPair 331 oHint uHint (331+k)) 272 16 := by
  exact cached_segment 331 oHint uHint 272 16 (by decide) (by decide) (by decide +kernel)


private theorem pass288 :
    segment (fun k => checkPair 331 oHint uHint (331+k)) 288 16 := by
  exact cached_segment 331 oHint uHint 288 16 (by decide) (by decide) (by decide +kernel)


private theorem pass304 :
    segment (fun k => checkPair 331 oHint uHint (331+k)) 304 16 := by
  exact cached_segment 331 oHint uHint 304 16 (by decide) (by decide) (by decide +kernel)


private theorem pass320 :
    segment (fun k => checkPair 331 oHint uHint (331+k)) 320 16 := by
  exact cached_segment 331 oHint uHint 320 16 (by decide) (by decide) (by decide +kernel)


private theorem pass336 :
    segment (fun k => checkPair 331 oHint uHint (331+k)) 336 16 := by
  exact cached_segment 331 oHint uHint 336 16 (by decide) (by decide) (by decide +kernel)


private theorem pass352 :
    segment (fun k => checkPair 331 oHint uHint (331+k)) 352 16 := by
  exact cached_segment 331 oHint uHint 352 16 (by decide) (by decide) (by decide +kernel)


private theorem pass368 :
    segment (fun k => checkPair 331 oHint uHint (331+k)) 368 16 := by
  exact cached_segment 331 oHint uHint 368 16 (by decide) (by decide) (by decide +kernel)


private theorem pass384 :
    segment (fun k => checkPair 331 oHint uHint (331+k)) 384 16 := by
  exact cached_segment 331 oHint uHint 384 16 (by decide) (by decide) (by decide +kernel)


private theorem pass400 :
    segment (fun k => checkPair 331 oHint uHint (331+k)) 400 16 := by
  exact cached_segment 331 oHint uHint 400 16 (by decide) (by decide) (by decide +kernel)


private theorem pass416 :
    segment (fun k => checkPair 331 oHint uHint (331+k)) 416 16 := by
  exact cached_segment 331 oHint uHint 416 16 (by decide) (by decide) (by decide +kernel)


private theorem pass432 :
    segment (fun k => checkPair 331 oHint uHint (331+k)) 432 16 := by
  exact cached_segment 331 oHint uHint 432 16 (by decide) (by decide) (by decide +kernel)


private theorem pass448 :
    segment (fun k => checkPair 331 oHint uHint (331+k)) 448 4 := by
  exact cached_segment 331 oHint uHint 448 4 (by decide) (by decide) (by decide +kernel)


theorem checked : Rows 331 332 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096))) (append_segment (append_segment pass112 (append_segment pass128 pass144)) (append_segment (append_segment pass160 pass176) (append_segment pass192 pass208)))) (append_segment (append_segment (append_segment pass224 (append_segment pass240 pass256)) (append_segment (append_segment pass272 pass288) (append_segment pass304 pass320))) (append_segment (append_segment (append_segment pass336 pass352) (append_segment pass368 pass384)) (append_segment (append_segment pass400 pass416) (append_segment pass432 pass448)))))

end Row331

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
