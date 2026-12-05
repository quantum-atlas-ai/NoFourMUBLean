import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row390

private def oHint (j : Nat) : Nat := (if j < 642 then (if j < 639 then (if j < 637 then (if j = 636 then 0xb819ac6dcb94e51a38016c82fa76d794a55 else 0) else (if j < 638 then (if j = 637 then 0xb4d5cd65a1931edba40180c0da069aa7233 else 0) else (if j = 638 then 0xb1dcdb2a0c96a8d9600165c7d9e2f08965c else 0))) else (if j < 640 then (if j = 639 then 0xb55c5b41fb95a9a9600162867a2af889a63 else 0) else (if j < 641 then (if j = 640 then 0xb359bc5dd29821dac8017384c9bac998e47 else 0) else (if j = 641 then 0xba575d2d8d97a1bb1c017380aa5ab6a2a4d else 0)))) else (if j < 645 then (if j < 643 then (if j = 642 then 0xbe177d797c9b1e3ad83f76401a9ac99e636 else 0) else (if j < 644 then (if j = 643 then 0xb713de0558945a3c0c4b898019d679b4213 else 0) else (if j = 644 then 0xb9d42e215097d69bc0908d401a1e8aae5f8 else 0))) else (if j < 708 then (if j < 707 then (if j = 645 then 0xbb1adc55de9a64a9d80168832a5f038e254 else 0) else (if j = 707 then 0xb9d71d799391a03b2c1679401a92a1a4e3c else 0)) else (if j < 709 then (if j = 708 then 0xb7d2fe715290547c549296c019ba5cbd9dc else 0) else (if j = 709 then 0xbbd5dde14a961b9b6c6b7f801a6e83aee21 else 0)))))

private def uHint (j : Nat) : Nat := (if j < 754 then (if j < 549 then (if j < 496 then (if j < 490 then (if j = 486 then 0x80001b65e1699a39719b8c1c041a69c299d else 0) else (if j = 490 then 0x8000161652c1d7a965535820c562f19a9e7 else 0)) else (if j < 547 then (if j = 496 then 0x800015fa7ebd949855b35421d5e6e4935ef else 0) else (if j = 547 then 0x8000164ef9939698e5836914a82d7ead6d8 else 0))) else (if j < 603 then (if j < 550 then (if j = 549 then 0x80001542e19f5958a991671538517dad6ce else 0) else (if j = 550 then 0x8000156b15905269e1b16c1357f973b3ae0 else 0)) else (if j < 604 then (if j = 603 then 0x80391b70e25597a687ca615675d5219fbff else 0) else (if j < 752 then (if j = 604 then 0x80390d58fc5d0e05ebdc5c57d55d35a13ff else 0) else (if j = 752 then 0x8000176e528e1f3881898862163664789ea else 0))))) else (if j < 762 then (if j < 757 then (if j < 756 then (if j = 754 then 0x800016c6928edc59217684e266325677a06 else 0) else (if j = 756 then 0x8000173a937f5ad8d1c28563a6325071a0e else 0)) else (if j < 759 then (if j = 757 then 0x800017ca8a959a87ed8c8922e6863f73600 else 0) else (if j < 761 then (if j = 759 then 0x80001836838858e76de58a6486ca3969201 else 0) else (if j = 761 then 0x800017aeac8d1d8990f988e0f60e4e7da06 else 0)))) else (if j < 780 then (if j < 779 then (if j = 762 then 0x8000173eb1821a6a09538561c66e5272e15 else 0) else (if j = 779 then 0x800017429e88176849e88c664769d96661e else 0)) else (if j < 781 then (if j = 780 then 0x8000186e4c8adc35b23d90a4f6a1f26c228 else 0) else (if j < 782 then (if j = 781 then 0x800018be56845896ca2d90e4e6ddf967225 else 0) else (if j = 782 then 0x800018b247915b6622089124a6d1fb6a21e else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 390 oHint uHint (390+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 390 oHint uHint (390+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 390 oHint uHint (390+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 390 oHint uHint (390+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 390 oHint uHint (390+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 390 oHint uHint (390+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 390 oHint uHint (390+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 390 oHint uHint (390+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 390 oHint uHint (390+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 390 oHint uHint (390+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 390 oHint uHint (390+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 390 oHint uHint (390+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 390 oHint uHint (390+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 390 oHint uHint (390+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 390 oHint uHint (390+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 390 oHint uHint (390+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 390 oHint uHint (390+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 390 oHint uHint (390+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 390 oHint uHint (390+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 390 oHint uHint (390+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 390 oHint uHint (390+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 390 oHint uHint (390+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 390 oHint uHint (390+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 390 oHint uHint (390+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 390 oHint uHint (390+k)) 384 9 := by
  decide +kernel


theorem checked : Rows 390 391 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment pass144 (append_segment pass160 pass176)))) (append_segment (append_segment (append_segment pass192 (append_segment pass208 pass224)) (append_segment pass240 (append_segment pass256 pass272))) (append_segment (append_segment pass288 (append_segment pass304 pass320)) (append_segment (append_segment pass336 pass352) (append_segment pass368 pass384)))))

end Row390

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
