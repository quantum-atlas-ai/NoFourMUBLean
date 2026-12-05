import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row393

private def oHint (j : Nat) : Nat := (if j < 642 then (if j < 639 then (if j < 637 then (if j = 636 then 0xb7580cd9c28ee45a8c0170c2faeae28e632 else 0) else (if j < 638 then (if j = 637 then 0xb3d44dc59e8d1e4bd80184812a66b1a060a else 0) else (if j = 638 then 0xb11bab7a0291a849b0016907fa4ef384641 else 0))) else (if j < 640 then (if j = 639 then 0xb4db2b99ef912919ac016546aaa2fe83e48 else 0) else (if j < 641 then (if j = 640 then 0xb2d89cb1cb93618af80175c52a22db92225 else 0) else (if j = 641 then 0xb9d5dd998591e13b50017680eacecb9ba25 else 0)))) else (if j < 645 then (if j < 643 then (if j = 642 then 0xbdd59dfd7393dd6b283f7b401b12dd97a0a else 0) else (if j < 644 then (if j = 643 then 0xb7925e85548f19dc38428bc01a3e9dad1e7 else 0) else (if j = 644 then 0xba124ea94c90d5fbfc8b92001a7eaaa7dc6 else 0))) else (if j < 708 then (if j < 707 then (if j = 645 then 0xba992cc9d293a3ca40016d831adf0c87e30 else 0) else (if j = 707 then 0xb9152df58e8a9f6b74157e801af2b39f612 else 0)) else (if j < 709 then (if j = 708 then 0xb8d13efd5289d41c78889a8019fe82b89a9 else 0) else (if j = 709 then 0xbbd3fe6d458f5afba06783801ace9ea95f3 else 0)))))

private def uHint (j : Nat) : Nat := (if j < 756 then (if j < 550 then (if j < 496 then (if j < 490 then (if j = 486 then 0x80001b29d6755a29199e85ddd50ea6a6591 else 0) else (if j = 490 then 0x8000160251c4d719316250e2f5e6ff8cdea else 0)) else (if j < 547 then (if j = 496 then 0x800015e27ec113e825c04ce4065ef3859f2 else 0) else (if j < 549 then (if j = 547 then 0x80001652fd945768b5796255c915af972cd else 0) else (if j = 549 then 0x8000154ee3a01a28798760965931ae97ac4 else 0)))) else (if j < 604 then (if j < 603 then (if j = 550 then 0x8000157716915349a9a8651498e5a69d2d4 else 0) else (if j = 603 then 0x8038abb4c85417d6afc85e55c6d93190bff else 0)) else (if j < 752 then (if j = 604 then 0x80388da4e35b4e1613da595746694292bff else 0) else (if j < 754 then (if j = 752 then 0x8000177a4f8cddb861ac8364b6ca75629f7 else 0) else (if j = 754 then 0x800016de8f8e5ac8f5997fa506d26561213 else 0))))) else (if j < 767 then (if j < 759 then (if j < 757 then (if j = 756 then 0x80001756907e5958a1e680a646d25f5ae1b else 0) else (if j = 757 then 0x800017e2899558a7c5b08425772e4e5c20f else 0)) else (if j < 761 then (if j = 759 then 0x8000185283879727460786e6e74a3c5720e else 0) else (if j < 762 then (if j = 761 then 0x800017c6ab8cdbd9651c836396b65c67214 else 0) else (if j = 762 then 0x80001756ad8218b9d976822416ea506321e else 0)))) else (if j < 780 then (if j < 779 then (if j = 767 then 0x800018126e825a4736138b6767460457e2a else 0) else (if j = 779 then 0x80001762a58755f865ed886817c9f851e2a else 0)) else (if j < 781 then (if j = 780 then 0x80001886508a5b15d2408c26b7060e59a32 else 0) else (if j < 782 then (if j = 781 then 0x800018d65d841746e6308ce6b7421553630 else 0) else (if j = 782 then 0x800018ce4d915a363a0a8ce677361856e28 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 393 oHint uHint (393+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 393 oHint uHint (393+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 393 oHint uHint (393+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 393 oHint uHint (393+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 393 oHint uHint (393+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 393 oHint uHint (393+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 393 oHint uHint (393+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 393 oHint uHint (393+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 393 oHint uHint (393+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 393 oHint uHint (393+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 393 oHint uHint (393+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 393 oHint uHint (393+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 393 oHint uHint (393+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 393 oHint uHint (393+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 393 oHint uHint (393+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 393 oHint uHint (393+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 393 oHint uHint (393+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 393 oHint uHint (393+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 393 oHint uHint (393+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 393 oHint uHint (393+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 393 oHint uHint (393+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 393 oHint uHint (393+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 393 oHint uHint (393+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 393 oHint uHint (393+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 393 oHint uHint (393+k)) 384 6 := by
  decide +kernel


theorem checked : Rows 393 394 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment pass144 (append_segment pass160 pass176)))) (append_segment (append_segment (append_segment pass192 (append_segment pass208 pass224)) (append_segment pass240 (append_segment pass256 pass272))) (append_segment (append_segment pass288 (append_segment pass304 pass320)) (append_segment (append_segment pass336 pass352) (append_segment pass368 pass384)))))

end Row393

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
