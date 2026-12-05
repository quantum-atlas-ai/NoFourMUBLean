import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row094

private def oHint (j : Nat) : Nat := (if j < 397 then (if j < 390 then (if j < 382 then (if j < 380 then (if j = 379 then 0x520ba2f19affe2b27ad6247e871ee11da43 else 0) else (if j < 381 then (if j = 380 then 0x4f8bc2f9c1ffe28292aa243e76e2f022631 else 0) else (if j = 381 then 0x584b7385defae46116bd273ff6beb42ae32 else 0))) else (if j < 383 then (if j = 382 then 0x5fcae319e7f15f02aee72e3ff7028f21e4f else 0) else (if j < 389 then (if j = 383 then 0x55caf31202fda241da9f273ff6a2d128227 else 0) else (if j = 389 then 0x4bce92a188ffe173feb32bf917772a1ce21 else 0)))) else (if j < 393 then (if j < 391 then (if j = 390 then 0x4d4c92759dffe0d422aa2bbae7532d1ba10 else 0) else (if j < 392 then (if j = 391 then 0x4f4d92c1d3ffe42256a029bb87130c25e16 else 0) else (if j = 392 then 0x4d0ef235a3ffe393b2a73177679b47209f2 else 0))) else (if j < 395 then (if j < 394 then (if j = 393 then 0x4c0e6311a6ffe602da792c38b75746289e3 else 0) else (if j = 394 then 0x5309e2a97bffe1d32ae924bf6766f31562f else 0)) else (if j < 396 then (if j = 395 then 0x548c12ad9affe3b252e22a3ca76af91ce20 else 0) else (if j = 396 then 0x534b11fdcbffde53badd29fe073af415a3b else 0))))) else (if j < 642 then (if j < 638 then (if j < 636 then (if j = 397 then 0x4c49e2d60bf964027a7520bff6c7221f20b else 0) else (if j < 637 then (if j = 636 then 0x512dad668a62426a2e006d70700623822f6 else 0) else (if j = 637 then 0x4e6adc9a88730019d22e682e80a2327c70c else 0))) else (if j < 640 then (if j < 639 then (if j = 638 then 0x5d708e4a9b4e87eb496a7eee7005ef91ac3 else 0) else (if j = 639 then 0x546f3dd6ae4e471a85ae713070060e866e9 else 0)) else (if j < 641 then (if j = 640 then 0x4eec4d3eb466401aa9db6bae2052287f712 else 0) else (if j = 641 then 0x48aa5c5e946fc0196656606fa07e3f77b28 else 0)))) else (if j < 645 then (if j < 643 then (if j = 642 then 0x4caa0c168873c019666664ae90e23d78b10 else 0) else (if j < 644 then (if j = 643 then 0x4b679b6a8b7d4018fe7e606cd16e4475323 else 0) else (if j = 644 then 0x4ea72b2a8780c018ea8b62ebf1d24275b0f else 0))) else (if j < 708 then (if j < 707 then (if j = 645 then 0x556ecd969a5c828ab9d975ef10061785ee6 else 0) else (if j = 707 then 0x4f6a6c6a61740019a66368af109e38812ed else 0)) else (if j < 709 then (if j = 708 then 0x51255aae7584c018eea664aac2364379ef5 else 0) else (if j = 709 then 0x4ca74b2a637ec018e6b261ad6162467a305 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 222 then (if j < 158 then (if j < 145 then (if j < 142 then (if j < 140 then (if j = 139 then 0x800017f22e871b794dae8624f6aa50781be else 0) else (if j = 140 then 0x800018865d8c99a90173882536c237765cb else 0)) else (if j < 143 then (if j = 142 then 0x800017824d9994c7a23487a689f57d58a25 else 0) else (if j < 144 then (if j = 143 then 0x800016a6348dd518da6786669a416b55632 else 0) else (if j = 144 then 0x800018ce498656d889db8926570238699d6 else 0)))) else (if j < 148 then (if j < 146 then (if j = 145 then 0x8000190a2b82d927ba0a8ba6971a3568dca else 0) else (if j < 147 then (if j = 146 then 0x8000185e4995187815c08926471e336ddc5 else 0) else (if j = 147 then 0x8000181dff8f5cd8b9c28964a6d655775a7 else 0))) else (if j < 151 then (if j = 148 then 0x8000180a288fdd3811bf892596de4076daf else 0) else (if j < 157 then (if j = 151 then 0x800017d61a9315083e4689a5fa097e56226 else 0) else (if j = 157 then 0x8000165a374c21b84ed96066951666a45da else 0))))) else (if j < 199 then (if j < 168 then (if j < 162 then (if j = 158 then 0x800015563a5da3e8f286612684e672a05e6 else 0) else (if j = 162 then 0x800015aa525d2288369f6126b4f266a11e8 else 0)) else (if j < 196 then (if j = 168 then 0x8000192ec6289fb7a66276e4d4924398e08 else 0) else (if j < 197 then (if j = 196 then 0x800016f2799e10a8c60e8626da5d6f58a1a else 0) else (if j = 197 then 0x8000160245a118686a1084a64a45685de22 else 0)))) else (if j < 204 then (if j < 200 then (if j = 199 then 0x8000154e4593968a0a308426aa99555a626 else 0) else (if j < 201 then (if j = 200 then 0x8000164e08941a38e6398625ca35685ba2d else 0) else (if j = 201 then 0x8000170e6f849219823987a79a216e55a1f else 0))) else (if j < 205 then (if j = 204 then 0x800016561a82946a666e86a66a895f53232 else 0) else (if j < 221 then (if j = 205 then 0x800017e2678f90d8ba2489671a097d5561a else 0) else (if j = 221 then 0x8000198e9c5f61281d68841d551a69b21a0 else 0)))))) else (if j < 524 then (if j < 259 then (if j < 247 then (if j < 227 then (if j = 222 then 0x800019f2ad4f23c87d3c825d84f674b5d93 else 0) else (if j = 227 then 0x80001bb2b56558d841278b5d84de5ab8188 else 0)) else (if j < 249 then (if j = 247 then 0x80001a62923862c65a2b74a5050a3f95205 else 0) else (if j < 254 then (if j = 249 then 0x80001a06e6319e668e42782544962f96a19 else 0) else (if j = 254 then 0x80001afa023ba1f7565570a5e54a4b939f1 else 0)))) else (if j < 520 then (if j < 264 then (if j = 259 then 0x80001ba24f3ae1a5a6547326d50a2d93607 else 0) else (if j < 292 then (if j = 264 then 0x80001bb6573be075127973a7d4a61c98e09 else 0) else (if j = 292 then 0x803ffc49828c228a587e31e448ee2b58f28 else 0))) else (if j < 522 then (if j = 520 then 0x803123cbff82d90975248db0489dd85fd57 else 0) else (if j < 523 then (if j = 522 then 0x8032947fff835b3920e88e7158d9c65e14b else 0) else (if j = 523 then 0x803363b3ff7f5b6929258f32d8e1c85d131 else 0))))) else (if j < 569 then (if j < 566 then (if j < 525 then (if j = 524 then 0x8033c3a7ff8e9c7889008ef2a8b5c15dd42 else 0) else (if j < 526 then (if j = 525 then 0x8032d3bfff85d8b91d368f71b8d9d55d535 else 0) else (if j = 526 then 0x8035c473ff891d384ce88ff3e901ba5e11e else 0))) else (if j < 567 then (if j = 566 then 0x8000157eed8f1a192588575aa8a9ff832bd else 0) else (if j < 568 then (if j = 567 then 0x800016f31b9695587d555599c8ca05826c4 else 0) else (if j = 568 then 0x800015e3299d19087138511ad8de04812c7 else 0)))) else (if j < 592 then (if j < 587 then (if j = 569 then 0x8000164ef496d678c18156d9c8b20185abe else 0) else (if j < 588 then (if j = 587 then 0x8008a65e4375e24ffc2794229682a78293c else 0) else (if j = 588 then 0x800017123a52f18df01f9762458f19888e4 else 0))) else (if j < 593 then (if j = 592 then 0x80001835b269a939f9859260d55b0a8dd13 else 0) else (if j < 600 then (if j = 593 then 0x800017a21968aebcf43395a23592ef8b90a else 0) else (if j = 600 then 0x80353393ff921c6819139033f8e5bc5a92d else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 94 oHint uHint (94+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 94 oHint uHint (94+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 94 oHint uHint (94+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 94 oHint uHint (94+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 94 oHint uHint (94+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 94 oHint uHint (94+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 94 oHint uHint (94+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 94 oHint uHint (94+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 94 oHint uHint (94+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 94 oHint uHint (94+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 94 oHint uHint (94+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 94 oHint uHint (94+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 94 oHint uHint (94+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 94 oHint uHint (94+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 94 oHint uHint (94+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 94 oHint uHint (94+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 94 oHint uHint (94+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 94 oHint uHint (94+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 94 oHint uHint (94+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 94 oHint uHint (94+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 94 oHint uHint (94+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 94 oHint uHint (94+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 94 oHint uHint (94+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 94 oHint uHint (94+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 94 oHint uHint (94+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 94 oHint uHint (94+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 94 oHint uHint (94+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 94 oHint uHint (94+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 94 oHint uHint (94+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 94 oHint uHint (94+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 94 oHint uHint (94+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 94 oHint uHint (94+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 94 oHint uHint (94+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 94 oHint uHint (94+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 94 oHint uHint (94+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 94 oHint uHint (94+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 94 oHint uHint (94+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 94 oHint uHint (94+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 94 oHint uHint (94+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 94 oHint uHint (94+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 94 oHint uHint (94+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 94 oHint uHint (94+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 94 oHint uHint (94+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 94 oHint uHint (94+k)) 688 1 := by
  decide +kernel


theorem checked : Rows 94 95 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 pass192) (append_segment pass208 (append_segment pass224 pass240))) (append_segment (append_segment pass256 (append_segment pass272 pass288)) (append_segment pass304 (append_segment pass320 pass336))))) (append_segment (append_segment (append_segment (append_segment pass352 pass368) (append_segment pass384 (append_segment pass400 pass416))) (append_segment (append_segment pass432 (append_segment pass448 pass464)) (append_segment pass480 (append_segment pass496 pass512)))) (append_segment (append_segment (append_segment pass528 pass544) (append_segment pass560 (append_segment pass576 pass592))) (append_segment (append_segment pass608 (append_segment pass624 pass640)) (append_segment pass656 (append_segment pass672 pass688))))))

end Row094

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
