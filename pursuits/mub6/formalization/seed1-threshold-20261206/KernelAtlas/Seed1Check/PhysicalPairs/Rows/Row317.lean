import KernelAtlas.Seed1Check.PhysicalPairs.CachedBridge

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row317

private def oHint (j : Nat) : Nat := (if j < 375 then (if j < 357 then (if j < 354 then (if j < 352 then (if j = 351 then 0xc366ebb5727f097fe11aae1537c8caffd49 else 0) else (if j < 353 then (if j = 352 then 0xb5e4fa3d97860d7ffcf09fd6980121e3973 else 0) else (if j = 353 then 0xc1a8cb717179ceaffce6b015b7a4cef8d56 else 0))) else (if j < 355 then (if j = 354 then 0xbde75af5857f0ecffcd9ab95b7dce8f554e else 0) else (if j < 356 then (if j = 355 then 0xbba7dad1867c543ffc95aad5f7c104e9962 else 0) else (if j = 356 then 0xbfe8fb317c79910ffcc5b61517b0e8ecd5a else 0)))) else (if j < 372 then (if j < 358 then (if j = 357 then 0xbde91b218578d32ffca0b1d407d11ae6d54 else 0) else (if j < 359 then (if j = 358 then 0xbf695b4586774f9ffcd6ae5407f4f3f6944 else 0) else (if j = 359 then 0xc16b4b755c7313afacd8b5568790cbffd1c else 0))) else (if j < 373 then (if j = 372 then 0xc2ebcb715d72525ffcdbc1152784d3ef141 else 0) else (if j < 374 then (if j = 373 then 0xc22c2b895c71d50ffcadbf95775104ee91c else 0) else (if j = 374 then 0xc1ec2b896970913ffce2b85407d4e0fa128 else 0))))) else (if j < 452 then (if j < 449 then (if j < 441 then (if j = 375 then 0xc02b0b417574519ffcd3c01327c90be254c else 0) else (if j < 442 then (if j = 441 then 0xc22afb796674d3dffcafb8d54790edf9d16 else 0) else (if j = 442 then 0xc36c1be96d71543ffc94b6d4078523fd4ed else 0))) else (if j < 450 then (if j = 449 then 0xc06e4b7d4b6cd51ffcd3cf94b7313bdccfc else 0) else (if j < 451 then (if j = 450 then 0xc1abcb856c72d29ffcc0bed367b515ef512 else 0) else (if j = 451 then 0xc3eedbf9456a958ffcbdc75567211ef6ccb else 0)))) else (if j < 455 then (if j < 453 then (if j = 452 then 0xc26c5b615671d34ffcdac9149778f2e6d2c else 0) else (if j < 454 then (if j = 453 then 0xc0ee6b65486c545ffcebc8d4f77cf9e711e else 0) else (if j = 454 then 0xc0ed5b91666f927ffcd3c55247b938e490e else 0))) else (if j < 655 then (if j = 455 then 0xc2300c0d496793dffcdccf13d73d57edca7 else 0) else (if j < 656 then (if j = 655 then 0x4d9772e6ccac001caa942a7179e175a5dcb else 0) else (if j = 656 then 0x3fd6908700c0801e124911f47ae94cbb195 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 482 then (if j < 440 then (if j < 404 then (if j = 401 then 0x803c0ffdfc255cc93163ebd8f68b146905a else 0) else (if j < 410 then (if j = 404 then 0x8000194e704cf26779018d66159e3fd786f else 0) else (if j = 410 then 0x80001a067550ae47a4f69265d5963cce08a else 0))) else (if j < 459 then (if j = 440 then 0x803453f975ab94eafad35a652786b9ea801 else 0) else (if j < 477 then (if j = 459 then 0x800017966261ed34aa3b6e2705df4b81d0c else 0) else (if j = 477 then 0x803bdffd545395d911c8ea5ab667077841c else 0)))) else (if j < 569 then (if j < 484 then (if j = 482 then 0x803abff116599828c9dde69c067b0d7b401 else 0) else (if j < 486 then (if j = 484 then 0x803aaffd6547d54975d6e49b269f2175810 else 0) else (if j = 486 then 0x803a0fa92d655129020ae41ba68f167c001 else 0))) else (if j < 690 then (if j < 688 then (if j = 569 then 0x800017a25b9f543a755862e9698167f883e else 0) else (if j = 688 then 0x8000155f7b55e735dde9979da7030a3f200 else 0)) else (if j < 696 then (if j = 690 then 0x800013130e8623f6f614921d57930941de9 else 0) else (if j = 696 then 0x80001393217a25963229949c6767133f5f9 else 0)))))

private theorem pass000 :
    segment (fun k => checkPair 317 oHint uHint (317+k)) 0 16 := by
  exact cached_segment 317 oHint uHint 0 16 (by decide) (by decide) (by decide +kernel)


private theorem pass016 :
    segment (fun k => checkPair 317 oHint uHint (317+k)) 16 16 := by
  exact cached_segment 317 oHint uHint 16 16 (by decide) (by decide) (by decide +kernel)


private theorem pass032 :
    segment (fun k => checkPair 317 oHint uHint (317+k)) 32 16 := by
  exact cached_segment 317 oHint uHint 32 16 (by decide) (by decide) (by decide +kernel)


private theorem pass048 :
    segment (fun k => checkPair 317 oHint uHint (317+k)) 48 16 := by
  exact cached_segment 317 oHint uHint 48 16 (by decide) (by decide) (by decide +kernel)


private theorem pass064 :
    segment (fun k => checkPair 317 oHint uHint (317+k)) 64 16 := by
  exact cached_segment 317 oHint uHint 64 16 (by decide) (by decide) (by decide +kernel)


private theorem pass080 :
    segment (fun k => checkPair 317 oHint uHint (317+k)) 80 16 := by
  exact cached_segment 317 oHint uHint 80 16 (by decide) (by decide) (by decide +kernel)


private theorem pass096 :
    segment (fun k => checkPair 317 oHint uHint (317+k)) 96 16 := by
  exact cached_segment 317 oHint uHint 96 16 (by decide) (by decide) (by decide +kernel)


private theorem pass112 :
    segment (fun k => checkPair 317 oHint uHint (317+k)) 112 16 := by
  exact cached_segment 317 oHint uHint 112 16 (by decide) (by decide) (by decide +kernel)


private theorem pass128 :
    segment (fun k => checkPair 317 oHint uHint (317+k)) 128 16 := by
  exact cached_segment 317 oHint uHint 128 16 (by decide) (by decide) (by decide +kernel)


private theorem pass144 :
    segment (fun k => checkPair 317 oHint uHint (317+k)) 144 16 := by
  exact cached_segment 317 oHint uHint 144 16 (by decide) (by decide) (by decide +kernel)


private theorem pass160 :
    segment (fun k => checkPair 317 oHint uHint (317+k)) 160 16 := by
  exact cached_segment 317 oHint uHint 160 16 (by decide) (by decide) (by decide +kernel)


private theorem pass176 :
    segment (fun k => checkPair 317 oHint uHint (317+k)) 176 16 := by
  exact cached_segment 317 oHint uHint 176 16 (by decide) (by decide) (by decide +kernel)


private theorem pass192 :
    segment (fun k => checkPair 317 oHint uHint (317+k)) 192 16 := by
  exact cached_segment 317 oHint uHint 192 16 (by decide) (by decide) (by decide +kernel)


private theorem pass208 :
    segment (fun k => checkPair 317 oHint uHint (317+k)) 208 16 := by
  exact cached_segment 317 oHint uHint 208 16 (by decide) (by decide) (by decide +kernel)


private theorem pass224 :
    segment (fun k => checkPair 317 oHint uHint (317+k)) 224 16 := by
  exact cached_segment 317 oHint uHint 224 16 (by decide) (by decide) (by decide +kernel)


private theorem pass240 :
    segment (fun k => checkPair 317 oHint uHint (317+k)) 240 16 := by
  exact cached_segment 317 oHint uHint 240 16 (by decide) (by decide) (by decide +kernel)


private theorem pass256 :
    segment (fun k => checkPair 317 oHint uHint (317+k)) 256 16 := by
  exact cached_segment 317 oHint uHint 256 16 (by decide) (by decide) (by decide +kernel)


private theorem pass272 :
    segment (fun k => checkPair 317 oHint uHint (317+k)) 272 16 := by
  exact cached_segment 317 oHint uHint 272 16 (by decide) (by decide) (by decide +kernel)


private theorem pass288 :
    segment (fun k => checkPair 317 oHint uHint (317+k)) 288 16 := by
  exact cached_segment 317 oHint uHint 288 16 (by decide) (by decide) (by decide +kernel)


private theorem pass304 :
    segment (fun k => checkPair 317 oHint uHint (317+k)) 304 16 := by
  exact cached_segment 317 oHint uHint 304 16 (by decide) (by decide) (by decide +kernel)


private theorem pass320 :
    segment (fun k => checkPair 317 oHint uHint (317+k)) 320 16 := by
  exact cached_segment 317 oHint uHint 320 16 (by decide) (by decide) (by decide +kernel)


private theorem pass336 :
    segment (fun k => checkPair 317 oHint uHint (317+k)) 336 16 := by
  exact cached_segment 317 oHint uHint 336 16 (by decide) (by decide) (by decide +kernel)


private theorem pass352 :
    segment (fun k => checkPair 317 oHint uHint (317+k)) 352 16 := by
  exact cached_segment 317 oHint uHint 352 16 (by decide) (by decide) (by decide +kernel)


private theorem pass368 :
    segment (fun k => checkPair 317 oHint uHint (317+k)) 368 16 := by
  exact cached_segment 317 oHint uHint 368 16 (by decide) (by decide) (by decide +kernel)


private theorem pass384 :
    segment (fun k => checkPair 317 oHint uHint (317+k)) 384 16 := by
  exact cached_segment 317 oHint uHint 384 16 (by decide) (by decide) (by decide +kernel)


private theorem pass400 :
    segment (fun k => checkPair 317 oHint uHint (317+k)) 400 16 := by
  exact cached_segment 317 oHint uHint 400 16 (by decide) (by decide) (by decide +kernel)


private theorem pass416 :
    segment (fun k => checkPair 317 oHint uHint (317+k)) 416 16 := by
  exact cached_segment 317 oHint uHint 416 16 (by decide) (by decide) (by decide +kernel)


private theorem pass432 :
    segment (fun k => checkPair 317 oHint uHint (317+k)) 432 16 := by
  exact cached_segment 317 oHint uHint 432 16 (by decide) (by decide) (by decide +kernel)


private theorem pass448 :
    segment (fun k => checkPair 317 oHint uHint (317+k)) 448 16 := by
  exact cached_segment 317 oHint uHint 448 16 (by decide) (by decide) (by decide +kernel)


private theorem pass464 :
    segment (fun k => checkPair 317 oHint uHint (317+k)) 464 2 := by
  exact cached_segment 317 oHint uHint 464 2 (by decide) (by decide) (by decide +kernel)


theorem checked : Rows 317 318 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096))) (append_segment (append_segment (append_segment pass112 pass128) (append_segment pass144 pass160)) (append_segment (append_segment pass176 pass192) (append_segment pass208 pass224)))) (append_segment (append_segment (append_segment pass240 (append_segment pass256 pass272)) (append_segment (append_segment pass288 pass304) (append_segment pass320 pass336))) (append_segment (append_segment (append_segment pass352 pass368) (append_segment pass384 pass400)) (append_segment (append_segment pass416 pass432) (append_segment pass448 pass464)))))

end Row317

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
