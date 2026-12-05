import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row375

private def oHint (j : Nat) : Nat := (if j < 414 then (if j < 406 then (if j < 404 then (if j = 403 then 0xcb90a09aca417ff8fdc041fae5ba5c59220 else 0) else (if j < 405 then (if j = 404 then 0xcc1140eac045fff8b1b83dbc05ca4f55e35 else 0) else (if j = 405 then 0xccd2e08ede48bff89da944bc058a6a54614 else 0))) else (if j < 408 then (if j < 407 then (if j = 406 then 0xcb13a15ad24cfff80d97403b459a8256a0c else 0) else (if j = 407 then 0xcd11d0cad8497ff875a9403a4552945da00 else 0)) else (if j < 409 then (if j = 408 then 0xcc1280beec45fff8899f44fa3562a95bddd else 0) else (if j = 409 then 0xcc93f1f2bc3c3ff8e1913eb9e6166c54e27 else 0)))) else (if j < 419 then (if j < 417 then (if j < 416 then (if j = 414 then 0xd213b102d7433ff8f191413a656e7a57227 else 0) else (if j = 416 then 0x302adc551770124ea545c255e76537ffc89 else 0)) else (if j < 418 then (if j = 417 then 0x37a98c354275907e3944b5d5c76d5dffc96 else 0) else (if j = 418 then 0x3fe6dbe1447c8facd5a5a956d7c15affca7 else 0))) else (if j < 587 then (if j < 584 then (if j = 419 then 0x3b281c0d2b78530d9d59b0d8274155ffc96 else 0) else (if j = 584 then 0x7fae531e61cbc01c1e9832ebbaa9f2af127 else 0)) else (if j < 724 then (if j = 587 then 0x87ebc4f637b84019175d38eba9d9ebb3d39 else 0) else (if j = 724 then 0x6eaf04db39445c088eae6c59c90fff83862 else 0)))))

private def uHint (j : Nat) : Nat := (if j < 497 then (if j < 434 then (if j < 425 then (if j < 397 then (if j = 384 then 0x800018a24248b2639e5f6fe535cf316f18e else 0) else (if j < 423 then (if j = 397 then 0x800019fe8d516cc7c8f196a6653e86b4499 else 0) else (if j = 423 then 0x803fffaabb26e0f6dd08fd9635aeab359b3 else 0))) else (if j < 430 then (if j < 427 then (if j = 425 then 0x803fffce7925a0f7c10ef75735e6b13e586 else 0) else (if j = 427 then 0x803f4ffdf9469e074d47fbd8158ea547168 else 0)) else (if j < 432 then (if j = 430 then 0x803ebffdeb3b9f77cd4df5d8b5daae47d54 else 0) else (if j = 432 then 0x803d5ffdba451b78a562f09925eac24c53a else 0)))) else (if j < 492 then (if j < 466 then (if j = 434 then 0x803dbffd94481ba7f5a2f29945f2ab51533 else 0) else (if j < 488 then (if j = 466 then 0x8000183a5e596e536e67726575c304709a9 else 0) else (if j = 488 then 0x8037a68bff685764e60c71b8b61a1774142 else 0))) else (if j < 495 then (if j < 493 then (if j = 492 then 0x8036e7abff5cd764860a6ff88642067d12f else 0) else (if j = 493 then 0x8036b6ebff621535960570b8665e0e78d2f else 0)) else (if j < 496 then (if j = 495 then 0x803695dbff7458949e0873f836162977523 else 0) else (if j = 496 then 0x8035f5f3ff76d475022271b79632317b118 else 0))))) else (if j < 628 then (if j < 620 then (if j < 519 then (if j = 497 then 0x803696b3ff655864aa0d72b77652197ad26 else 0) else (if j < 619 then (if j = 519 then 0x80001c3d985c5e843ef4a91c15e69d785a5 else 0) else (if j = 619 then 0x800019ae8b542fe3d5d5836b54cdd277a5b else 0))) else (if j < 622 then (if j < 621 then (if j = 620 then 0x800019068d6969f421f183ea3511d97aa46 else 0) else (if j = 621 then 0x800019f2805fee83edb086ea64d1d47665d else 0)) else (if j < 623 then (if j = 622 then 0x800018f24956f00535dd8029e535c083a47 else 0) else (if j = 623 then 0x800018ca4b4d33b472047daa7501c18524e else 0)))) else (if j < 678 then (if j < 670 then (if j = 628 then 0x800018f2034bb50569f27ca97539b48a24f else 0) else (if j < 671 then (if j = 670 then 0x80001a15e46e2b67056598d8755e9e6ee68 else 0) else (if j = 671 then 0x800018d5eb4db9b7114a9956c51ad365a86 else 0))) else (if j < 682 then (if j < 681 then (if j = 678 then 0x8000170f5837a786bdd79e60560a713f697 else 0) else (if j = 681 then 0x8000148ee58164268e039bdf265a793ca9e else 0)) else (if j < 685 then (if j = 682 then 0x800012a3068ba2d77e0898e0268e7b3ca8c else 0) else (if j = 685 then 0x800014aa6d912287222a9b5ea6be6838eae else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 375 oHint uHint (375+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 375 oHint uHint (375+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 375 oHint uHint (375+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 375 oHint uHint (375+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 375 oHint uHint (375+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 375 oHint uHint (375+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 375 oHint uHint (375+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 375 oHint uHint (375+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 375 oHint uHint (375+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 375 oHint uHint (375+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 375 oHint uHint (375+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 375 oHint uHint (375+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 375 oHint uHint (375+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 375 oHint uHint (375+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 375 oHint uHint (375+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 375 oHint uHint (375+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 375 oHint uHint (375+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 375 oHint uHint (375+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 375 oHint uHint (375+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 375 oHint uHint (375+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 375 oHint uHint (375+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 375 oHint uHint (375+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 375 oHint uHint (375+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 375 oHint uHint (375+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 375 oHint uHint (375+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 375 oHint uHint (375+k)) 400 8 := by
  decide +kernel


theorem checked : Rows 375 376 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192)))) (append_segment (append_segment (append_segment pass208 (append_segment pass224 pass240)) (append_segment pass256 (append_segment pass272 pass288))) (append_segment (append_segment pass304 (append_segment pass320 pass336)) (append_segment (append_segment pass352 pass368) (append_segment pass384 pass400)))))

end Row375

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
