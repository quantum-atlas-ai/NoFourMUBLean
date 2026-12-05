import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row354

private def oHint (j : Nat) : Nat := (if j < 586 then (if j < 421 then (if j < 417 then (if j < 416 then (if j = 404 then 0xc819b2eece4efff76d5745b5d69ef34d1c3 else 0) else (if j = 416 then 0x33e5ead13e7490affd37bed5f828fcfa4b8 else 0)) else (if j < 418 then (if j = 417 then 0x38e51acd60798ecffd1fb415783917fc4c3 else 0) else (if j < 419 then (if j = 418 then 0x40638acd677cce4e5d7fa817286510ffcc8 else 0) else (if j = 419 then 0x3be41ab9457e116f4d30aed7e81106ffcc0 else 0)))) else (if j < 512 then (if j < 511 then (if j = 421 then 0x3c23dc251c808efbd1f8af58d7f954ffc66 else 0) else (if j = 511 then 0x91b471072fb9826bfa7b00770bc05ad3dfa else 0)) else (if j < 584 then (if j = 512 then 0x9eb3922312a540197f66043b5ab065d81cf else 0) else (if j < 585 then (if j = 584 then 0x8f6b53a28fae401c42b7352e09a944b91bf else 0) else (if j = 585 then 0x8831d006fcc484ee3a0b1430fb94a5c7200 else 0))))) else (if j < 593 then (if j < 588 then (if j < 587 then (if j = 586 then 0x93b0a286e5b3001b6ec811b44ac8bdd2dc1 else 0) else (if j = 587 then 0x942b05d6459dc086ffff26f2b96d74e18eb else 0)) else (if j < 589 then (if j = 588 then 0x9eb0b382c99f8018a7a60ff87a28b0dad9a else 0) else (if j < 592 then (if j = 589 then 0x7f331006fdca508e413912aebc8089ba23b else 0) else (if j = 592 then 0x8c7430aeecc4082ab29f0075fbd475df5be else 0)))) else (if j < 684 then (if j < 594 then (if j = 593 then 0xa2efe45ebe9743b62bff13f8e9acc4d9994 else 0) else (if j = 594 then 0x8133c006fcbd8e6b3e4e03f45c5c65e19ad else 0)) else (if j < 714 then (if j = 684 then 0x70d4fe8dfc0c6369bd9f4e6c08e494ffd41 else 0) else (if j < 718 then (if j = 714 then 0x7657cb86e709e3a9d1734d6c88ad34ffcab else 0) else (if j = 718 then 0x7b97687713269fbacd944e6d187118ffcc8 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 618 then (if j < 466 then (if j < 397 then (if j = 384 then 0x8001688a2f43b473666f53ab4557d6b3401 else 0) else (if j < 425 then (if j = 397 then 0x800af9466f5ceda7252e7668464a54eec01 else 0) else (if j = 425 then 0x8036bdde1c442018415dbf9f2606daaa401 else 0))) else (if j < 488 then (if j = 466 then 0x800018064f52f152fa80536b9553adb7416 else 0) else (if j < 497 then (if j = 488 then 0x803516cfd666d7e4e228543bd6921dcb401 else 0) else (if j = 497 then 0x803396f3cc645914c22956fa06ce18cd401 else 0)))) else (if j < 623 then (if j < 619 then (if j = 618 then 0x802e385d60a71a4ad5995922186e34ffc25 else 0) else (if j < 621 then (if j = 619 then 0x800018fa695430345df760ad05c5b7ced4b else 0) else (if j = 621 then 0x8000195659622e9475cd662bd5c1b9c915c else 0))) else (if j < 628 then (if j = 623 then 0x8000180a244cb4c4fe2357ecd6019ee0935 else 0) else (if j < 671 then (if j = 628 then 0x80001849d14c7606120d586bb6358ae094b else 0) else (if j = 671 then 0x8000191a4b4efca66ccc86dde4b7abb006f else 0)))))

private theorem pass000 :
    segment (fun k => checkPair 354 oHint uHint (354+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 354 oHint uHint (354+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 354 oHint uHint (354+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 354 oHint uHint (354+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 354 oHint uHint (354+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 354 oHint uHint (354+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 354 oHint uHint (354+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 354 oHint uHint (354+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 354 oHint uHint (354+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 354 oHint uHint (354+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 354 oHint uHint (354+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 354 oHint uHint (354+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 354 oHint uHint (354+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 354 oHint uHint (354+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 354 oHint uHint (354+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 354 oHint uHint (354+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 354 oHint uHint (354+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 354 oHint uHint (354+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 354 oHint uHint (354+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 354 oHint uHint (354+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 354 oHint uHint (354+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 354 oHint uHint (354+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 354 oHint uHint (354+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 354 oHint uHint (354+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 354 oHint uHint (354+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 354 oHint uHint (354+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 354 oHint uHint (354+k)) 416 13 := by
  decide +kernel


theorem checked : Rows 354 355 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192)))) (append_segment (append_segment (append_segment pass208 (append_segment pass224 pass240)) (append_segment (append_segment pass256 pass272) (append_segment pass288 pass304))) (append_segment (append_segment pass320 (append_segment pass336 pass352)) (append_segment (append_segment pass368 pass384) (append_segment pass400 pass416)))))

end Row354

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
