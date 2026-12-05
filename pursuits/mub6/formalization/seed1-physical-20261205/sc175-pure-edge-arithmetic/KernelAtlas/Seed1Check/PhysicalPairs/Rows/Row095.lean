import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row095

private def oHint (j : Nat) : Nat := (if j < 636 then (if j < 391 then (if j < 382 then (if j < 380 then (if j = 379 then 0x4e8c836db8ffe581c69a1c7c36e332335f0 else 0) else (if j < 381 then (if j = 380 then 0x4ccce37ddcffe571da6f1cfbc6ab4238dde else 0) else (if j = 381 then 0x530b73c9f8ffe7701a8d1bbee6730d3d9e1 else 0))) else (if j < 389 then (if j < 383 then (if j = 382 then 0x598a0335fefb220182bd20bff69eec335fd else 0) else (if j = 383 then 0x51cb838216ffe551026d1ebdc663253d9d5 else 0)) else (if j < 390 then (if j = 389 then 0x490f0309a0ffe43342852277974f762e9d8 else 0) else (if j = 390 then 0x4a4da2f9b7ffe3d3627023b8672381301c0 else 0)))) else (if j < 394 then (if j < 392 then (if j = 391 then 0x4c4d9311eaffe711827c203a76df54379ce else 0) else (if j < 393 then (if j = 392 then 0x4a4eb26db9ffe662ea892736c7738f2f5ad else 0) else (if j = 393 then 0x490ed371bfffe8b21a4f22f71737963899c else 0))) else (if j < 396 then (if j < 395 then (if j = 394 then 0x4fcb53419effe49276a21dbc272f4d2d1d7 else 0) else (if j = 395 then 0x518c330db6ffe66192b620bb573b452f5d4 else 0)) else (if j < 397 then (if j = 396 then 0x504b9279e2ffe182eea921fbe6ff422b5ea else 0) else (if j = 397 then 0x46ca73361effe7316a4115fd26a78b315ba else 0))))) else (if j < 643 then (if j < 639 then (if j < 637 then (if j = 636 then 0x4decfce6a965c299c20b652f60063c8370b else 0) else (if j < 638 then (if j = 637 then 0x4baa6c3ea975c0196e33606d908e467e326 else 0) else (if j = 638 then 0x5aafbdaeae53884ad97c77eda0060c942c7 else 0))) else (if j < 641 then (if j < 640 then (if j = 639 then 0x522ead46c453474a21bd69ef400628896f5 else 0) else (if j = 640 then 0x4cec0cdecd6a001a51e0652d302a3c83b22 else 0)) else (if j < 642 then (if j = 641 then 0x462a0bf6b67280190e59586e60725179b47 else 0) else (if j = 642 then 0x4a29abbaa97680190a675ced70d2507a32e else 0)))) else (if j < 707 then (if j < 644 then (if j = 643 then 0x49e76b22a87fc018b67c5a2ba15e517773f else 0) else (if j < 645 then (if j = 644 then 0x4d26faeaa38380189e875d2ad1c64f77728 else 0) else (if j = 645 then 0x526e0d12b76102ea41e46dae200632872f7 else 0))) else (if j < 709 then (if j < 708 then (if j = 707 then 0x4be9cc0a837600194669602e20924d8170a else 0) else (if j = 708 then 0x4fe52a7a8e86c018aea25f69b22a4e7af0f else 0)) else (if j < 710 then (if j = 709 then 0x4a26eade8480801896b25a6c415a557ab26 else 0) else (if j = 710 then 0x43a4b832c18c0016637b506c41a6586eb6e else 0))))))

private def uHint (j : Nat) : Nat := (if j < 204 then (if j < 147 then (if j < 139 then (if j < 117 then (if j < 116 then (if j = 115 then 0x803ff54b45429e3816613e784072e7ad5ac else 0) else (if j = 116 then 0x803ff5d77f30df168aa03eb7b0eed5a99b7 else 0)) else (if j < 119 then (if j = 117 then 0x803ff3e73e3d5d1906ad443770ced9aa9a2 else 0) else (if j < 120 then (if j = 119 then 0x803ff3eb7e37e317e26c46f610fec4a95bc else 0) else (if j = 120 then 0x803ff56f9038e35811e540b6b09ad6ac9c6 else 0)))) else (if j < 143 then (if j < 140 then (if j = 139 then 0x800017ae2e875cd965a282a6861a7d84179 else 0) else (if j < 142 then (if j = 140 then 0x800018465d8c1b39116984e6c6325f83585 else 0) else (if j = 142 then 0x8000178e6397d56762248829c8e197679dc else 0))) else (if j < 144 then (if j = 143 then 0x800016ba4a8b9588a2588729f92583659e5 else 0) else (if j < 146 then (if j = 144 then 0x800018924a86185895d185e7a6726376d92 else 0) else (if j = 146 then 0x8000181a48955a1819b785a7a6925d7b17e else 0))))) else (if j < 163 then (if j < 157 then (if j < 148 then (if j = 147 then 0x800017ddfe8fde58c9b785e6364a8383161 else 0) else (if j < 151 then (if j = 148 then 0x800017ca28909e8819b48627364e6b82d68 else 0) else (if j = 151 then 0x800017e230911597fe388a2918fd99651de else 0))) else (if j < 158 then (if j = 157 then 0x800016064a4322088eec586a23f692b319f else 0) else (if j < 162 then (if j = 158 then 0x800014ee4e55a4393e965929e3baa0b01ac else 0) else (if j = 162 then 0x8000154a665562d87eae596a43c693b05af else 0)))) else (if j < 199 then (if j < 196 then (if j = 163 then 0x8000159a295663f832d35ca923ee89b01b5 else 0) else (if j < 197 then (if j = 196 then 0x800016f6909c916889fd86aa594589679ce else 0) else (if j = 197 then 0x800016125c9f98c835ff8569c9317e6d5d6 else 0))) else (if j < 200 then (if j = 199 then 0x8000155e5d91d6c9d61e852a49816a6a9d8 else 0) else (if j < 201 then (if j = 200 then 0x8000166620921a88ae29872919297e6ade4 else 0) else (if j = 201 then 0x80001716858352994e29886ae9118664dd5 else 0)))))) else (if j < 523 then (if j < 251 then (if j < 221 then (if j < 205 then (if j = 204 then 0x80001666328014da2e6087a9c9717663de4 else 0) else (if j = 205 then 0x800017e27d8e11887e148a2a390198639d3 else 0)) else (if j < 222 then (if j = 221 then 0x800019c6ac5ae1684d4c832213de8cc4939 else 0) else (if j < 227 then (if j = 222 then 0x80001a2abf49e428b11d816253b697c892a else 0) else (if j = 227 then 0x80001be6c45fd9187d0e8b2113e674c513d else 0)))) else (if j < 292 then (if j < 259 then (if j = 251 then 0x800017134e3ade8752417666a35a39a9a01 else 0) else (if j < 264 then (if j = 259 then 0x80001c0a4c33e16576656f69f3f24fa49c0 else 0) else (if j = 264 then 0x80001bde5a37e024e68b716993d239a59d8 else 0))) else (if j < 520 then (if j = 292 then 0x803ffcb1888e201a38872b23e8ea0d6d319 else 0) else (if j < 522 then (if j = 520 then 0x8031c3d3ff82593951298cf197f9f86dd13 else 0) else (if j = 522 then 0x80331487ff829b78f4ef8df2d821e96dd01 else 0))))) else (if j < 592 then (if j < 526 then (if j < 524 then (if j = 523 then 0x803403bfff7edb98fd2b8e744829ed6cce5 else 0) else (if j < 525 then (if j = 524 then 0x803473b3ff8ddca85d078e3417f9e66dcf6 else 0) else (if j = 525 then 0x803363c7ff851908f13c8eb3381dfa6d0ea else 0))) else (if j < 587 then (if j = 526 then 0x8036747bff885d8814f18f35a829e36f8c9 else 0) else (if j < 588 then (if j = 587 then 0x8009c64a457522cffc2691a4c60ec78650e else 0) else (if j = 588 then 0x800016ce3f52313e880b93a5f4d7528d099 else 0)))) else (if j < 601 then (if j < 593 then (if j = 592 then 0x800017f9b3682a0a95658ee394cb418d4e1 else 0) else (if j < 600 then (if j = 593 then 0x8000176a1c67aecd881a93a4352b1e8a0e1 else 0) else (if j = 600 then 0x8035c39fff915cc7e11b8f359815e36c0db else 0))) else (if j < 605 then (if j = 601 then 0x8037b483ff841f77acfa8ef8487dcd6c4ac else 0) else (if j < 606 then (if j = 605 then 0x803923c7ff92e0c6a9178e79c849ca6c8a4 else 0) else (if j = 606 then 0x8038f3ffff94a026c9038ef92851cb6b8ad else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 95 oHint uHint (95+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 95 oHint uHint (95+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 95 oHint uHint (95+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 95 oHint uHint (95+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 95 oHint uHint (95+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 95 oHint uHint (95+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 95 oHint uHint (95+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 95 oHint uHint (95+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 95 oHint uHint (95+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 95 oHint uHint (95+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 95 oHint uHint (95+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 95 oHint uHint (95+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 95 oHint uHint (95+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 95 oHint uHint (95+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 95 oHint uHint (95+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 95 oHint uHint (95+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 95 oHint uHint (95+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 95 oHint uHint (95+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 95 oHint uHint (95+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 95 oHint uHint (95+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 95 oHint uHint (95+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 95 oHint uHint (95+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 95 oHint uHint (95+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 95 oHint uHint (95+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 95 oHint uHint (95+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 95 oHint uHint (95+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 95 oHint uHint (95+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 95 oHint uHint (95+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 95 oHint uHint (95+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 95 oHint uHint (95+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 95 oHint uHint (95+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 95 oHint uHint (95+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 95 oHint uHint (95+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 95 oHint uHint (95+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 95 oHint uHint (95+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 95 oHint uHint (95+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 95 oHint uHint (95+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 95 oHint uHint (95+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 95 oHint uHint (95+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 95 oHint uHint (95+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 95 oHint uHint (95+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 95 oHint uHint (95+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 95 oHint uHint (95+k)) 672 16 := by
  decide +kernel


theorem checked : Rows 95 96 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 (append_segment pass256 pass272)) (append_segment pass288 (append_segment pass304 pass320))))) (append_segment (append_segment (append_segment (append_segment pass336 pass352) (append_segment pass368 (append_segment pass384 pass400))) (append_segment (append_segment pass416 (append_segment pass432 pass448)) (append_segment pass464 (append_segment pass480 pass496)))) (append_segment (append_segment (append_segment pass512 pass528) (append_segment pass544 (append_segment pass560 pass576))) (append_segment (append_segment pass592 (append_segment pass608 pass624)) (append_segment pass640 (append_segment pass656 pass672))))))

end Row095

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
