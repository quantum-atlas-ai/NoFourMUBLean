import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row392

private def oHint (j : Nat) : Nat := (if j < 643 then (if j < 639 then (if j < 637 then (if j = 636 then 0xb797ec99c090e54a700162844af6e590e4a else 0) else (if j < 638 then (if j = 637 then 0xb4d4fd559e90e03b8c017342ea8eb79fa29 else 0) else (if j = 638 then 0xb15b3b5e0093a879a4015e48ea4afa86e4f else 0))) else (if j < 641 then (if j < 640 then (if j = 639 then 0xb4da8b81ec926959ac015a479a9b0087e58 else 0) else (if j = 640 then 0xb3989c6dca95a29ad00168866a32e193e39 else 0)) else (if j < 642 then (if j = 641 then 0xba15cd3d889262bb300167c28adec69e241 else 0) else (if j = 642 then 0xc1552de96e96df2b242469c01b4aea9b62b else 0)))) else (if j < 707 then (if j < 644 then (if j = 643 then 0xbb924e5d4e925c1c30237a401a96a5af60a else 0) else (if j < 645 then (if j = 644 then 0xbe927e7d4495984be06d7f401ad2b9a91eb else 0) else (if j = 645 then 0xbb191c89d097249a18015ec47adb1789e45 else 0))) else (if j < 709 then (if j < 708 then (if j = 707 then 0xbb54fdc58c8be14b68016e808b2eb3a2233 else 0) else (if j = 708 then 0xbc918ec9498d96ac686a89c01a5e87b9dcd else 0)) else (if j < 710 then (if j = 709 then 0xbf138e55418f9d2bb04973c01b1a9aade16 else 0) else (if j = 710 then 0xbacf5c4d388599ba658098c01aaa3fbf9b2 else 0)))))

private def uHint (j : Nat) : Nat := (if j < 603 then (if j < 545 then (if j < 486 then (if j < 400 then (if j = 399 then 0x80001aca804ce2a9311f7c5ec55248aaddf else 0) else (if j < 401 then (if j = 400 then 0x80001a7a8c45e778e10d7c9ed52a56ab5d5 else 0) else (if j = 401 then 0x80001b26b928e60a04f77c1ec4f63bb4ddb else 0))) else (if j < 525 then (if j < 490 then (if j = 486 then 0x80001ae5d872d9b955b0799d362e48a89d6 else 0) else (if j = 490 then 0x800015fe5fc39609157242a3c6aee68b603 else 0)) else (if j < 543 then (if j = 525 then 0x80368b15335c95366b9f5316878926907ff else 0) else (if j = 543 then 0x800015e2e2865939a58c4b54ba21729932f else 0)))) else (if j < 550 then (if j < 548 then (if j < 547 then (if j = 545 then 0x800015ae9996dd788da14b562a317e95f12 else 0) else (if j = 547 then 0x800016131a985738a16344947a75799673a else 0)) else (if j < 549 then (if j = 548 then 0x8000165e8b989aa815c74d556a298196b12 else 0) else (if j = 549 then 0x800014eafea59a585d7143551a91779772c else 0))) else (if j < 553 then (if j < 552 then (if j = 550 then 0x8000151b349492c9b19747d34a4d6c9cb40 else 0) else (if j = 552 then 0x80001732ae85d6f931b04e143a097b98f26 else 0)) else (if j < 601 then (if j = 553 then 0x8000175e99931398c9d34f13aa157e9af1c else 0) else (if j = 601 then 0x8035eb8ce955d86673af4fd797e52c887ff else 0))))) else (if j < 757 then (if j < 606 then (if j < 604 then (if j = 603 then 0x8036fb78e0549956bf9f529717ed2688fff else 0) else (if j < 605 then (if j = 604 then 0x8036dd38f55b10a62fb14d9857913789fff else 0) else (if j = 605 then 0x80360af91357da46079e5356e7dd208bbff else 0))) else (if j < 754 then (if j < 752 then (if j = 606 then 0x80361c08e261555657a25057e7913489bff else 0) else (if j = 752 then 0x8000176a5a8ddca865b276e467ae4861625 else 0)) else (if j < 756 then (if j = 754 then 0x800016ce9a8fd9a8fd9e72a4d7be3a5f241 else 0) else (if j = 756 then 0x80001742997fd858ade973a5e7be3359a49 else 0)))) else (if j < 779 then (if j < 761 then (if j < 759 then (if j = 757 then 0x800017d295969787d1b377252812225a640 else 0) else (if j = 759 then 0x8000183e8d89562752097d66b7f21d55a31 else 0)) else (if j < 762 then (if j = 761 then 0x800017b2b68edaa9692275e377ae2f64644 else 0) else (if j = 762 then 0x80001742b7841799d57d79e487863760236 else 0))) else (if j < 781 then (if j < 780 then (if j = 779 then 0x800016e69e8ad608bdee7aa6691db855659 else 0) else (if j = 780 then 0x800017fa4e8e1ae6463d7f256861cc5be5b else 0)) else (if j < 782 then (if j = 781 then 0x800018565a8797474e2c7fa54891d65665a else 0) else (if j = 782 then 0x8000184649941a26b2087f650891d65a252 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 392 oHint uHint (392+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 392 oHint uHint (392+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 392 oHint uHint (392+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 392 oHint uHint (392+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 392 oHint uHint (392+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 392 oHint uHint (392+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 392 oHint uHint (392+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 392 oHint uHint (392+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 392 oHint uHint (392+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 392 oHint uHint (392+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 392 oHint uHint (392+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 392 oHint uHint (392+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 392 oHint uHint (392+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 392 oHint uHint (392+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 392 oHint uHint (392+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 392 oHint uHint (392+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 392 oHint uHint (392+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 392 oHint uHint (392+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 392 oHint uHint (392+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 392 oHint uHint (392+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 392 oHint uHint (392+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 392 oHint uHint (392+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 392 oHint uHint (392+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 392 oHint uHint (392+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 392 oHint uHint (392+k)) 384 7 := by
  decide +kernel


theorem checked : Rows 392 393 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment pass144 (append_segment pass160 pass176)))) (append_segment (append_segment (append_segment pass192 (append_segment pass208 pass224)) (append_segment pass240 (append_segment pass256 pass272))) (append_segment (append_segment pass288 (append_segment pass304 pass320)) (append_segment (append_segment pass336 pass352) (append_segment pass368 pass384)))))

end Row392

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
