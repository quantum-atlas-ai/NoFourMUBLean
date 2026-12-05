import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row359

private def oHint (j : Nat) : Nat := (if j < 512 then (if j < 416 then (if j < 404 then (if j = 403 then 0xc455c26aae48fff81d8143b5069aac4ea1a else 0) else (if j < 407 then (if j = 404 then 0xc516529ea24ebff7d17e3ff606a69e4a237 else 0) else (if j = 407 then 0xc596a28abf4efff7cd6641f5462edf525f6 else 0))) else (if j < 418 then (if j < 417 then (if j = 416 then 0x326a2b61576cd03ffd1dc494875166f24a2 else 0) else (if j = 417 then 0x36292b717272cdeffd0ab913b77180f7ca7 else 0)) else (if j < 419 then (if j = 418 then 0x3b672b716c78cbee9575ad9527bd6bffca0 else 0) else (if j = 419 then 0x36e83b715576cfcf8d16b4d6473d6cffc8f else 0)))) else (if j < 588 then (if j < 585 then (if j < 584 then (if j = 512 then 0x9632126ae7b5010a8af100763ae95fc616e else 0) else (if j = 584 then 0x89ebd39a76bac01c868f2aab9a1de0afd7c else 0)) else (if j < 587 then (if j = 585 then 0x7d72b062c4d7466dc5e8006eac31cbcad15 else 0) else (if j = 587 then 0x8e2a55523fac80194b5f2f2cb991e8b495f else 0))) else (if j < 592 then (if j < 589 then (if j = 588 then 0x962f638ea7b10019d3330fb33a5d85c0975 else 0) else (if j = 589 then 0x77737086ced7928de10d006d0cedadc0946 else 0)) else (if j < 593 then (if j = 592 then 0x80b1e1fe9acb0c1a1e6b00709bf5afd090b else 0) else (if j = 593 then 0x9d3013faa9aa8017c7b308f5ba3173c357c else 0)))))

private def uHint (j : Nat) : Nat := (if j < 616 then (if j < 473 then (if j < 397 then (if j < 385 then (if j = 384 then 0x80001886364135b312795ca6a55bc7854f2 else 0) else (if j < 386 then (if j = 385 then 0x800018b2424db1737e5b62e6458b7f8511b else 0) else (if j = 386 then 0x800017f24e4970c42a715e66c5979686904 else 0))) else (if j < 425 then (if j = 397 then 0x800019b6844f70d76cec8367f56a8ae100b else 0) else (if j < 466 then (if j = 425 then 0x803f8ffe7d23a0c80101f315653b1366cd9 else 0) else (if j = 466 then 0x800017fe4e52b1e2f2835da6a56f958890c else 0)))) else (if j < 610 then (if j < 608 then (if j = 473 then 0x8000173a3d5230344e8e5be69597a888cf6 else 0) else (if j < 609 then (if j = 608 then 0x802fe8954685eb1a59435b9ec862a8f8c01 else 0) else (if j = 609 then 0x802ff919147dab1b1146585f486eadf7c01 else 0))) else (if j < 614 then (if j < 613 then (if j = 610 then 0x803058ed8d92a66975355ddd8876b0f7c01 else 0) else (if j = 613 then 0x80321945afa222b99ced5edc2886c0f6c01 else 0)) else (if j < 615 then (if j = 614 then 0x8031e9d5b0992139f0ee5c5c28a2c9f5001 else 0) else (if j = 615 then 0x803249e1b39764393cee5c5be89ebbfa401 else 0))))) else (if j < 671 then (if j < 621 then (if j < 617 then (if j = 616 then 0x8031c9555f8be9da7ceb59dd687eb2fb401 else 0) else (if j < 619 then (if j = 617 then 0x8031692934816c0a05475a1e5872a2fc001 else 0) else (if j = 619 then 0x8000192e6a54306439f06aa8b5a9ce9ee19 else 0))) else (if j < 628 then (if j < 623 then (if j = 621 then 0x800019825c616ee451c76fa7c5a9d29b21f else 0) else (if j = 623 then 0x8000184a294cb494ce1e636825e5b6aca13 else 0)) else (if j < 670 then (if j = 628 then 0x80001885de4bf5e5c60a63a74615a4ae21f else 0) else (if j = 670 then 0x80001a2de96dad16fd4499d60536f77222d else 0)))) else (if j < 674 then (if j < 672 then (if j = 671 then 0x800018a9fc46fe37191499d414cb566ce23 else 0) else (if j < 673 then (if j = 672 then 0x80003303ff3f229822097f20c67ef57e16e else 0) else (if j = 673 then 0x800014a7e83ca5e735cd85df6646f57519b else 0))) else (if j < 676 then (if j < 675 then (if j = 674 then 0x80001293cc6322f755f7819f26830277d88 else 0) else (if j = 675 then 0x800013578066e3f789e7831f5696f072d9f else 0)) else (if j < 683 then (if j = 676 then 0x8000122b846ea0981a207f5f26e2f379980 else 0) else (if j = 683 then 0x80001336d899a126de2586dc1706eb69dcf else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 359 oHint uHint (359+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 359 oHint uHint (359+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 359 oHint uHint (359+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 359 oHint uHint (359+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 359 oHint uHint (359+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 359 oHint uHint (359+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 359 oHint uHint (359+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 359 oHint uHint (359+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 359 oHint uHint (359+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 359 oHint uHint (359+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 359 oHint uHint (359+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 359 oHint uHint (359+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 359 oHint uHint (359+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 359 oHint uHint (359+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 359 oHint uHint (359+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 359 oHint uHint (359+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 359 oHint uHint (359+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 359 oHint uHint (359+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 359 oHint uHint (359+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 359 oHint uHint (359+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 359 oHint uHint (359+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 359 oHint uHint (359+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 359 oHint uHint (359+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 359 oHint uHint (359+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 359 oHint uHint (359+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 359 oHint uHint (359+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 359 oHint uHint (359+k)) 416 8 := by
  decide +kernel


theorem checked : Rows 359 360 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192)))) (append_segment (append_segment (append_segment pass208 (append_segment pass224 pass240)) (append_segment (append_segment pass256 pass272) (append_segment pass288 pass304))) (append_segment (append_segment pass320 (append_segment pass336 pass352)) (append_segment (append_segment pass368 pass384) (append_segment pass400 pass416)))))

end Row359

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
