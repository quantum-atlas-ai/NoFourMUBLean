import KernelAtlas.Seed1Check.PhysicalPairs.ThresholdBridge

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row307

private def oHint (j : Nat) : Nat := (if j < 598 then (if j < 420 then (if j < 327 then (if j < 322 then (if j = 321 then 0x3922ba515e700f8ffd63d05288e426de9c7 else 0) else (if j < 326 then (if j = 322 then 0x4162c9b5797311bffd3cc713c8806fc8200 else 0) else (if j = 326 then 0x3ee1b9d57372d0fffd45ce93088499c11de else 0))) else (if j < 331 then (if j = 327 then 0x42a1a9a5757553bffd17c5d4285493bf609 else 0) else (if j < 416 then (if j = 331 then 0x43a079d98b7850effd16ca931848bab7e01 else 0) else (if j = 416 then 0x3f2099917b70d25ffd40c89288b097c05f7 else 0)))) else (if j < 515 then (if j < 421 then (if j = 420 then 0x2da15b8d326a54fffcf6e6cfc83866c05fa else 0) else (if j < 512 then (if j = 421 then 0x339f6b4d5e6b936ffcecdb0f08508eb9e20 else 0) else (if j = 512 then 0x892de306c79b4e2b1a5e55e7e944f23bbff else 0))) else (if j < 518 then (if j = 515 then 0x7f2b6372b29c985ac5c65ee369b50438fff else 0) else (if j < 519 then (if j = 518 then 0x85ad335abc99d26aba2d59a6a950f53b3ff else 0) else (if j = 519 then 0x792bb33aaa9f9bfa71ab5be2ba48db3fbff else 0))))) else (if j < 677 then (if j < 674 then (if j < 672 then (if j = 598 then 0x79aad2e2b49cdcca6db761a219fced3cbff else 0) else (if j < 673 then (if j = 672 then 0x6c53bcdcf75fde3a3deb69de38d0128e7ff else 0) else (if j = 673 then 0x71d5ee44c066201895f8749dc89c9e64bff else 0))) else (if j < 675 then (if j = 674 then 0x70d42d8d0d5b1e195df46e9ef8944f7afff else 0) else (if j < 676 then (if j = 675 then 0x6e945d44f05c9fa9e1e46b1e08cc3784bff else 0) else (if j = 676 then 0x72532ced26521d4a2dfe6b5f387c25897ff else 0)))) else (if j < 682 then (if j < 679 then (if j = 677 then 0x76957e84f9551f18660e779eb844b75d3ff else 0) else (if j < 681 then (if j = 679 then 0x74d5ce64d355e0b8e202759dd868ad633ff else 0) else (if j = 681 then 0x77d5df09014b60d81e0376de9848ca593ff else 0))) else (if j < 685 then (if j = 682 then 0x74137d41294c1eba01f5699f588c2f86fff else 0) else (if j < 718 then (if j = 685 then 0x78d49e6d1440dfb9320d711f4850896cfff else 0) else (if j = 718 then 0x80d5dffd6116a2e8520d70a1383ccd683b7 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 491 then (if j < 432 then (if j < 397 then (if j < 386 then (if j < 385 then (if j = 384 then 0x800e481e1459ec357a474b68b7fdbeffc8c else 0) else (if j = 385 then 0x800c5852275e2a75563a4be8f7e9aeffc99 else 0)) else (if j < 389 then (if j = 386 then 0x800db7aa2d5e29360a484be8d815abffc94 else 0) else (if j < 395 then (if j = 389 then 0x8011287a0f71e5b7a5d46de32844d4ffd36 else 0) else (if j = 395 then 0x8010b8a6157a65b731bc6e237824d7ffd35 else 0)))) else (if j < 413 then (if j < 411 then (if j = 397 then 0x800d48ae4a63ad76b1857562b794dcffd46 else 0) else (if j < 412 then (if j = 411 then 0x80087979919051e862a0721cb9205effdc7 else 0) else (if j = 412 then 0x800769196d8f4fa8f2e2715ba8f839ffe0a else 0))) else (if j < 425 then (if j = 413 then 0x8007e92d739a503816db70dbf93c43ffde9 else 0) else (if j < 430 then (if j = 425 then 0x802cfb35eb54a188e1a78a22d898f7ffc8b else 0) else (if j = 430 then 0x802c7b39a6612058e9c789e3388cf4ffc8e else 0))))) else (if j < 470 then (if j < 435 then (if j < 434 then (if j = 432 then 0x802c2b1d9466de5929d887e36894faffc8c else 0) else (if j = 434 then 0x802cfb697d675df8edef8c232880f8ffc86 else 0)) else (if j < 466 then (if j = 435 then 0x802bcb21686a9e991df38663c898f7ffc8e else 0) else (if j < 467 then (if j = 466 then 0x800d67c22f6469d51a584ba8a7fdaeffc9b else 0) else (if j = 467 then 0x800dc7aa1064a89602564c284821a7ffc9e else 0)))) else (if j < 488 then (if j < 473 then (if j = 470 then 0x800d575e356526f6025e4be888299bffca3 else 0) else (if j < 487 then (if j = 473 then 0x800e67161b666876465c4c28582dabffc94 else 0) else (if j = 487 then 0x802e37271176db05e21f533168b87effcf6 else 0))) else (if j < 489 then (if j = 488 then 0x802ef7573169dba5be26533198c478ffcf7 else 0) else (if j < 490 then (if j = 489 then 0x802e881712641b6626175171a8dc64ffd09 else 0) else (if j = 490 then 0x802ee6eb26705aa6721752b1e8c86effcfc else 0)))))) else (if j < 510 then (if j < 496 then (if j < 493 then (if j < 492 then (if j = 491 then 0x802e47c715655e85a21353f158c86affd03 else 0) else (if j = 492 then 0x802ef8232e5c5c457e3352f138e85dffd0f else 0)) else (if j < 494 then (if j = 493 then 0x802f47873c6059d64630523198ec5effd0b else 0) else (if j < 495 then (if j = 494 then 0x802da79f096a9ce5923054b068d869ffd0c else 0) else (if j = 495 then 0x802e46b324729cf58e2f5570e8bc77ffcfb else 0)))) else (if j < 500 then (if j < 497 then (if j = 496 then 0x802ea6ab3175d925da425470e8cc76ffcfd else 0) else (if j < 499 then (if j = 497 then 0x802ee73f40631ca5863654b0e8d86dffd01 else 0) else (if j = 499 then 0x802e2743126c99a676315330c8ec61ffd0f else 0))) else (if j < 501 then (if j = 500 then 0x802d97530e68def57e2a563038d868ffd0b else 0) else (if j < 502 then (if j = 501 then 0x802e86df2c68dbe6422854b0f8e065ffd07 else 0) else (if j = 502 then 0x802e177b26655ad5d24254f008f861ffd12 else 0))))) else (if j < 754 then (if j < 568 then (if j < 563 then (if j = 510 then 0x8012a62d4a75de5d5e144c28480d90ffcb7 else 0) else (if j < 567 then (if j = 563 then 0x802f27615fc8248681bf53a50be16efe401 else 0) else (if j = 567 then 0x802e87e9abbd618631be52242c154fffc21 else 0))) else (if j < 660 then (if j = 568 then 0x8030065dcfcaa496958052642c2d52ffc16 else 0) else (if j < 753 then (if j = 660 then 0x8006991e454c2f2905116f23b73238ffc05 else 0) else (if j = 753 then 0x8010963e4886a1ab651a4da469d95fffcb0 else 0)))) else (if j < 762 then (if j < 760 then (if j = 754 then 0x8011e59e5c855feb9d434f2499cd5fffcaa else 0) else (if j < 761 then (if j = 760 then 0x801405fe5b7b611bd931516489a955ffcb5 else 0) else (if j = 761 then 0x8011464a6285dfeb91104ca4e9d561ffcab else 0))) else (if j < 778 then (if j = 762 then 0x80136586867e1e9c9d104f64f9b561ffca8 else 0) else (if j < 780 then (if j = 778 then 0x8003d7457673a1c69b2a521eaab152ffccf else 0) else (if j = 780 then 0x800017256786a3d5871b51dd6afd59fe0d0 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 307 oHint uHint (307+k)) 0 16 := by
  exact threshold_segment 307 oHint uHint 0 16 (by decide) (by decide) (by decide +kernel)


private theorem pass016 :
    segment (fun k => checkPair 307 oHint uHint (307+k)) 16 16 := by
  exact threshold_segment 307 oHint uHint 16 16 (by decide) (by decide) (by decide +kernel)


private theorem pass032 :
    segment (fun k => checkPair 307 oHint uHint (307+k)) 32 16 := by
  exact threshold_segment 307 oHint uHint 32 16 (by decide) (by decide) (by decide +kernel)


private theorem pass048 :
    segment (fun k => checkPair 307 oHint uHint (307+k)) 48 16 := by
  exact threshold_segment 307 oHint uHint 48 16 (by decide) (by decide) (by decide +kernel)


private theorem pass064 :
    segment (fun k => checkPair 307 oHint uHint (307+k)) 64 16 := by
  exact threshold_segment 307 oHint uHint 64 16 (by decide) (by decide) (by decide +kernel)


private theorem pass080 :
    segment (fun k => checkPair 307 oHint uHint (307+k)) 80 16 := by
  exact threshold_segment 307 oHint uHint 80 16 (by decide) (by decide) (by decide +kernel)


private theorem pass096 :
    segment (fun k => checkPair 307 oHint uHint (307+k)) 96 16 := by
  exact threshold_segment 307 oHint uHint 96 16 (by decide) (by decide) (by decide +kernel)


private theorem pass112 :
    segment (fun k => checkPair 307 oHint uHint (307+k)) 112 16 := by
  exact threshold_segment 307 oHint uHint 112 16 (by decide) (by decide) (by decide +kernel)


private theorem pass128 :
    segment (fun k => checkPair 307 oHint uHint (307+k)) 128 16 := by
  exact threshold_segment 307 oHint uHint 128 16 (by decide) (by decide) (by decide +kernel)


private theorem pass144 :
    segment (fun k => checkPair 307 oHint uHint (307+k)) 144 16 := by
  exact threshold_segment 307 oHint uHint 144 16 (by decide) (by decide) (by decide +kernel)


private theorem pass160 :
    segment (fun k => checkPair 307 oHint uHint (307+k)) 160 16 := by
  exact threshold_segment 307 oHint uHint 160 16 (by decide) (by decide) (by decide +kernel)


private theorem pass176 :
    segment (fun k => checkPair 307 oHint uHint (307+k)) 176 16 := by
  exact threshold_segment 307 oHint uHint 176 16 (by decide) (by decide) (by decide +kernel)


private theorem pass192 :
    segment (fun k => checkPair 307 oHint uHint (307+k)) 192 16 := by
  exact threshold_segment 307 oHint uHint 192 16 (by decide) (by decide) (by decide +kernel)


private theorem pass208 :
    segment (fun k => checkPair 307 oHint uHint (307+k)) 208 16 := by
  exact threshold_segment 307 oHint uHint 208 16 (by decide) (by decide) (by decide +kernel)


private theorem pass224 :
    segment (fun k => checkPair 307 oHint uHint (307+k)) 224 16 := by
  exact threshold_segment 307 oHint uHint 224 16 (by decide) (by decide) (by decide +kernel)


private theorem pass240 :
    segment (fun k => checkPair 307 oHint uHint (307+k)) 240 16 := by
  exact threshold_segment 307 oHint uHint 240 16 (by decide) (by decide) (by decide +kernel)


private theorem pass256 :
    segment (fun k => checkPair 307 oHint uHint (307+k)) 256 16 := by
  exact threshold_segment 307 oHint uHint 256 16 (by decide) (by decide) (by decide +kernel)


private theorem pass272 :
    segment (fun k => checkPair 307 oHint uHint (307+k)) 272 16 := by
  exact threshold_segment 307 oHint uHint 272 16 (by decide) (by decide) (by decide +kernel)


private theorem pass288 :
    segment (fun k => checkPair 307 oHint uHint (307+k)) 288 16 := by
  exact threshold_segment 307 oHint uHint 288 16 (by decide) (by decide) (by decide +kernel)


private theorem pass304 :
    segment (fun k => checkPair 307 oHint uHint (307+k)) 304 16 := by
  exact threshold_segment 307 oHint uHint 304 16 (by decide) (by decide) (by decide +kernel)


private theorem pass320 :
    segment (fun k => checkPair 307 oHint uHint (307+k)) 320 16 := by
  exact threshold_segment 307 oHint uHint 320 16 (by decide) (by decide) (by decide +kernel)


private theorem pass336 :
    segment (fun k => checkPair 307 oHint uHint (307+k)) 336 16 := by
  exact threshold_segment 307 oHint uHint 336 16 (by decide) (by decide) (by decide +kernel)


private theorem pass352 :
    segment (fun k => checkPair 307 oHint uHint (307+k)) 352 16 := by
  exact threshold_segment 307 oHint uHint 352 16 (by decide) (by decide) (by decide +kernel)


private theorem pass368 :
    segment (fun k => checkPair 307 oHint uHint (307+k)) 368 16 := by
  exact threshold_segment 307 oHint uHint 368 16 (by decide) (by decide) (by decide +kernel)


private theorem pass384 :
    segment (fun k => checkPair 307 oHint uHint (307+k)) 384 16 := by
  exact threshold_segment 307 oHint uHint 384 16 (by decide) (by decide) (by decide +kernel)


private theorem pass400 :
    segment (fun k => checkPair 307 oHint uHint (307+k)) 400 16 := by
  exact threshold_segment 307 oHint uHint 400 16 (by decide) (by decide) (by decide +kernel)


private theorem pass416 :
    segment (fun k => checkPair 307 oHint uHint (307+k)) 416 16 := by
  exact threshold_segment 307 oHint uHint 416 16 (by decide) (by decide) (by decide +kernel)


private theorem pass432 :
    segment (fun k => checkPair 307 oHint uHint (307+k)) 432 16 := by
  exact threshold_segment 307 oHint uHint 432 16 (by decide) (by decide) (by decide +kernel)


private theorem pass448 :
    segment (fun k => checkPair 307 oHint uHint (307+k)) 448 16 := by
  exact threshold_segment 307 oHint uHint 448 16 (by decide) (by decide) (by decide +kernel)


private theorem pass464 :
    segment (fun k => checkPair 307 oHint uHint (307+k)) 464 12 := by
  exact threshold_segment 307 oHint uHint 464 12 (by decide) (by decide) (by decide +kernel)


theorem checked : Rows 307 308 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096))) (append_segment (append_segment (append_segment pass112 pass128) (append_segment pass144 pass160)) (append_segment (append_segment pass176 pass192) (append_segment pass208 pass224)))) (append_segment (append_segment (append_segment pass240 (append_segment pass256 pass272)) (append_segment (append_segment pass288 pass304) (append_segment pass320 pass336))) (append_segment (append_segment (append_segment pass352 pass368) (append_segment pass384 pass400)) (append_segment (append_segment pass416 pass432) (append_segment pass448 pass464)))))

end Row307

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
