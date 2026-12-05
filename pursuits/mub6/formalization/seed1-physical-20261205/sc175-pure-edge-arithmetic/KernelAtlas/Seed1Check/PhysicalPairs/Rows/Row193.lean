import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row193

private def oHint (j : Nat) : Nat := (if j < 755 then (if j < 744 then (if j < 742 then (if j = 741 then 0x5055c79b748297e2da6e65a414153e7cbff else 0) else (if j < 743 then (if j = 742 then 0x5614a7c34e80d7c2ae9d5de464494f7b7ff else 0) else (if j = 743 then 0x5314679f70871882a26260e443fd43813ff else 0))) else (if j < 753 then (if j < 752 then (if j = 744 then 0x5214b7fb5f8057923aa06163c42d4e7bfff else 0) else (if j = 752 then 0x55d4c7236b8719032e5c5fa574293a7d3ff else 0)) else (if j < 754 then (if j = 753 then 0x55d486eb868ada536e1b5e65842533807ff else 0) else (if j = 754 then 0x5894063f858fd983a2345da70409337d3ff else 0)))) else (if j < 759 then (if j < 757 then (if j < 756 then (if j = 755 then 0x5c532723508d5812fa7b57a664194b7d7ff else 0) else (if j = 756 then 0x5b93269f648e59631a685a678409397c7ff else 0)) else (if j < 758 then (if j = 757 then 0x555426ef7d8d98430a54612603d53a7efff else 0) else (if j = 758 then 0x551487a358855622a6a561e503f54d7a7ff else 0))) else (if j < 761 then (if j < 760 then (if j = 759 then 0x5853474b5b895792aa905ea663dd407d7ff else 0) else (if j = 760 then 0x5c134693778e5aa38a275726d4413a7f3ff else 0)) else (if j < 762 then (if j = 761 then 0x5a13065f97939b5385f55967040934817ff else 0) else (if j = 762 then 0x6191f5ef849499a3fa1f51a8741d437e7ff else 0)))))

private def uHint (j : Nat) : Nat := (if j < 435 then (if j < 290 then (if j < 280 then (if j < 266 then (if j < 203 then (if j < 202 then (if j = 195 then 0x803ff4d2b4c0d86931425de5046e017bb32 else 0) else (if j = 202 then 0x803ff4fe95da1269e9246125d436037932d else 0)) else (if j < 256 then (if j = 203 then 0x803ff38a77e456fa3d166663f4160c7ab2d else 0) else (if j < 258 then (if j = 256 then 0x8000fffc9844a245d6b68f5996ee5a7ea17 else 0) else (if j = 258 then 0x80020ffc5e49240682998cd906fa667da1f else 0)))) else (if j < 269 then (if j < 268 then (if j = 266 then 0x803ff606daae99c91d07576574a1f179f50 else 0) else (if j = 268 then 0x803ff546bfc594e9d1175967442ddf7f743 else 0)) else (if j < 277 then (if j = 269 then 0x803ff6569bb795b9d9205da67489e277b42 else 0) else (if j < 279 then (if j = 277 then 0x800015d1a69c14f86f044f2158b1ccc9d95 else 0) else (if j = 279 then 0x800014fd9da82246c6ac4fe318ddadca984 else 0))))) else (if j < 285 then (if j < 282 then (if j < 281 then (if j = 280 then 0x800014c9b3aa1e47e2944f6348f9b3ca977 else 0) else (if j = 281 then 0x8000151957a462d8a67557603831bfced9e else 0)) else (if j < 283 then (if j = 282 then 0x800015b5869d20765af64f61e8a5baca19e else 0) else (if j < 284 then (if j = 283 then 0x8000162dbf965f46b2b754e218b5c0c518f else 0) else (if j = 284 then 0x80001519a7a9e816625452a3d8e9abc717a else 0)))) else (if j < 287 then (if j < 286 then (if j = 285 then 0x80001611b4a2e815b25056e2a8d1b6c0d8f else 0) else (if j = 286 then 0x803ff432ade4938a8cd95da633f1ef7f341 else 0)) else (if j < 288 then (if j = 287 then 0x803ff51a6dcf538aa52e61672411d67f336 else 0) else (if j < 289 then (if j = 288 then 0x803ff4caa7d11859f0e16064644dfb78b4a else 0) else (if j = 289 then 0x803ff59a7de7507aa8cf63a5c425f575f40 else 0)))))) else (if j < 324 then (if j < 313 then (if j < 309 then (if j < 291 then (if j = 290 then 0x803ff63a8cc6d32ab8eb5d67c42dc57bf51 else 0) else (if j = 291 then 0x800016619198a216c6a051a1e8c5c7c4995 else 0)) else (if j < 310 then (if j = 309 then 0x800014d1c7a05d7822a152a338b5b9cb173 else 0) else (if j < 312 then (if j = 310 then 0x80001555e5a0e4b7362b576408e1b0c456b else 0) else (if j = 312 then 0x80001505bfa9a6672e295463d8f5acc716d else 0)))) else (if j < 315 then (if j < 314 then (if j = 313 then 0x800704626d93a2fffc045de1186defbdd74 else 0) else (if j = 314 then 0x800014c26a93a6fea8015a6328ddedbd14b else 0)) else (if j < 317 then (if j = 315 then 0x800c0456828de14ffc246361a85deeb3d81 else 0) else (if j < 318 then (if j = 317 then 0x8000151e3d9928bc94685b627921fdb7d47 else 0) else (if j = 318 then 0x800404526694a8aeb0015da298f1f1bad48 else 0))))) else (if j < 424 then (if j < 330 then (if j < 329 then (if j = 324 then 0x800014ce3e98e8dbf8a15d62e941ffb5938 else 0) else (if j = 329 then 0x800794f2708f68de300160a308d1edb3d5c else 0)) else (if j < 415 then (if j = 330 then 0x8000147a58982a3d0c445ce3a941f1b9d2a else 0) else (if j < 423 then (if j = 415 then 0x800015b6634e25c9923342a8655e67a0a2f else 0) else (if j = 423 then 0x803ffa85a3b89622eabba49a131935d3a87 else 0)))) else (if j < 430 then (if j < 426 then (if j = 424 then 0x803ff9917daeda734ee8a15af3251ed3e9a else 0) else (if j < 427 then (if j = 426 then 0x803ff9956dc85453b6d6a0db730543cee8a else 0) else (if j = 427 then 0x803ffa5d33da562262cd9d5ad2e559d0a8c else 0))) else (if j < 432 then (if j = 430 then 0x803ffa58fcc65ac38ec39a5ae31d54cf297 else 0) else (if j < 434 then (if j = 432 then 0x803ff9bd17d1d56492b49a5c13156cc8e86 else 0) else (if j = 434 then 0x803ff9dd2ad8d812e6be94dc931972d026e else 0))))))) else (if j < 611 then (if j < 585 then (if j < 507 then (if j < 482 then (if j < 481 then (if j = 435 then 0x803ff934dbd69a6422cd91dd431d72cb284 else 0) else (if j = 481 then 0x803885c936a2d92643ad4e56969e3e5ebff else 0)) else (if j < 485 then (if j = 482 then 0x8038363cfd92dbf703af501636c6325f3ff else 0) else (if j < 486 then (if j = 485 then 0x803845412a961af727ba52d656aa385c3ff else 0) else (if j = 486 then 0x803895b13599d80727b351d606ba415afff else 0)))) else (if j < 514 then (if j < 513 then (if j = 507 then 0x8000192aa268df2711b46361c5a24fbc1b9 else 0) else (if j = 513 then 0x800017b55f9412c67b976817e8962b5cf1e else 0)) else (if j < 515 then (if j = 514 then 0x800017616b9510e66fc06497887a1e60739 else 0) else (if j < 519 then (if j = 515 then 0x800017fd758c99f5735e6c18989a1f5e709 else 0) else (if j = 519 then 0x800017ad778bd6c5db8c675878620e6272d else 0))))) else (if j < 595 then (if j < 590 then (if j < 589 then (if j = 585 then 0x800016a13fa68af95f7463d7a8c23f5ab1d else 0) else (if j = 589 then 0x800016d92fa649589bc2641738b6315bb2e else 0)) else (if j < 592 then (if j = 590 then 0x8000178d229d17172b4a6c58d8e62957703 else 0) else (if j < 594 then (if j = 592 then 0x800016d935a315f7bf386dd758da3456f0d else 0) else (if j = 594 then 0x8000174d2d9895c6b79467d76896395872b else 0)))) else (if j < 597 then (if j < 596 then (if j = 595 then 0x80001741139dd1d783a6671828a2245a32d else 0) else (if j = 596 then 0x8000179d549858a60b566b9858de235b306 else 0)) else (if j < 598 then (if j = 597 then 0x800017693e959c05936d6a57a8b63358b1b else 0) else (if j < 610 then (if j = 598 then 0x800017193d90d3f687d96297483e225e759 else 0) else (if j = 610 then 0x800018ba5389d9c7f1bc88218961a2851b4 else 0)))))) else (if j < 642 then (if j < 637 then (if j < 615 then (if j < 612 then (if j = 611 then 0x800019064b7edbf839aa8b2269259f881a1 else 0) else (if j = 612 then 0x800018a235905918c99d87a0c96198895bc else 0)) else (if j < 616 then (if j = 615 then 0x8000198a6487d9e785998ba219319c841b3 else 0) else (if j < 636 then (if j = 616 then 0x8000196e3e82dd883d738ca2f9198a885a9 else 0) else (if j = 636 then 0x80001876847aa346c1906be5390d8e909ee else 0)))) else (if j < 639 then (if j < 638 then (if j = 637 then 0x800018ca7182212729796de4f959998d9d7 else 0) else (if j = 638 then 0x800018aa8f71a6e7753766639909be919eb else 0)) else (if j < 640 then (if j = 639 then 0x8000184e7e6de7d7ad5065a358e9b8979e8 else 0) else (if j < 641 then (if j = 640 then 0x8000190a5c772378394269239945c892dc2 else 0) else (if j = 641 then 0x8000185e557b6367c97e69a42929a8961cf else 0))))) else (if j < 708 then (if j < 644 then (if j < 643 then (if j = 642 then 0x800018ce627bdf86d5cf70a6490d818f9d9 else 0) else (if j = 643 then 0x800018da41819fd7c9946ea4d959a2919bd else 0)) else (if j < 645 then (if j = 644 then 0x8000192a57825c36bde37526f9397b8b5c8 else 0) else (if j < 707 then (if j = 645 then 0x800019167f752176cd9f6fe568f1948d9e7 else 0) else (if j = 707 then 0x8000181e8484e0c655be6da6892d758d9ec else 0)))) else (if j < 749 then (if j < 709 then (if j = 708 then 0x800018ce5c899ba6f5d473e6e95d82899c5 else 0) else (if j < 746 then (if j = 709 then 0x8000181a57845f7701d96e66592d80911d4 else 0) else (if j = 746 then 0x8032299401c5eac67636571e2a4f2c6dd49 else 0))) else (if j < 750 then (if j = 749 then 0x802f3bb001a76a4612485ade39b3057356c else 0) else (if j < 751 then (if j = 750 then 0x802efdb4017dece61246565e19770a74184 else 0) else (if j = 751 then 0x8033acf801867055c22d4e9c49b36870564 else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 193 oHint uHint (193+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 193 oHint uHint (193+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 193 oHint uHint (193+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 193 oHint uHint (193+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 193 oHint uHint (193+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 193 oHint uHint (193+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 193 oHint uHint (193+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 193 oHint uHint (193+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 193 oHint uHint (193+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 193 oHint uHint (193+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 193 oHint uHint (193+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 193 oHint uHint (193+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 193 oHint uHint (193+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 193 oHint uHint (193+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 193 oHint uHint (193+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 193 oHint uHint (193+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 193 oHint uHint (193+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 193 oHint uHint (193+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 193 oHint uHint (193+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 193 oHint uHint (193+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 193 oHint uHint (193+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 193 oHint uHint (193+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 193 oHint uHint (193+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 193 oHint uHint (193+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 193 oHint uHint (193+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 193 oHint uHint (193+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 193 oHint uHint (193+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 193 oHint uHint (193+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 193 oHint uHint (193+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 193 oHint uHint (193+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 193 oHint uHint (193+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 193 oHint uHint (193+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 193 oHint uHint (193+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 193 oHint uHint (193+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 193 oHint uHint (193+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 193 oHint uHint (193+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 193 oHint uHint (193+k)) 576 14 := by
  decide +kernel


theorem checked : Rows 193 194 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192)) (append_segment (append_segment pass208 pass224) (append_segment pass240 (append_segment pass256 pass272))))) (append_segment (append_segment (append_segment (append_segment pass288 pass304) (append_segment pass320 pass336)) (append_segment (append_segment pass352 pass368) (append_segment pass384 (append_segment pass400 pass416)))) (append_segment (append_segment (append_segment pass432 pass448) (append_segment pass464 (append_segment pass480 pass496))) (append_segment (append_segment pass512 pass528) (append_segment pass544 (append_segment pass560 pass576))))))

end Row193

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
