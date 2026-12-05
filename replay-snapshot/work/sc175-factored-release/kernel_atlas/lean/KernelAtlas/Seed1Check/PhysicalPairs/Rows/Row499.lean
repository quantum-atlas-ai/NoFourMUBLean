import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row499

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 630 then (if j < 567 then (if j < 562 then (if j < 544 then (if j < 531 then (if j = 519 then 0x803ff71623a4d04a71e68390f8932263a0e else 0) else (if j = 531 then 0x800017fec897957ab4d983e52a60eaadd68 else 0)) else (if j < 551 then (if j = 544 then 0x800018863697d9ca611786a549dd01a9178 else 0) else (if j = 551 then 0x80001b1e6d8f0de9c1427d274a10f0aa979 else 0))) else (if j < 564 then (if j < 563 then (if j = 562 then 0x8000192da458e0d95a4a83d4b775efa1a53 else 0) else (if j = 563 then 0x8000183d60626419ea4d8055a789dda4a4f else 0)) else (if j < 565 then (if j = 564 then 0x80001839b44f246a0a3a8014576e06a3a4a else 0) else (if j < 566 then (if j = 565 then 0x8000183dd25fa479b1ee80d596fe12a3643 else 0) else (if j = 566 then 0x80001745e05aa46a7a017cd547220ba7645 else 0))))) else (if j < 571 then (if j < 569 then (if j < 568 then (if j = 567 then 0x8000192a0a5cdec975ef8494f6f20fa3648 else 0) else (if j = 568 then 0x800017da2063a349cdb47f95e6a626a4e40 else 0)) else (if j < 570 then (if j = 569 then 0x80001865cd62a099ca1580d59729f5a564e else 0) else (if j = 570 then 0x800018117b67a6291e3a7f16176df79f251 else 0))) else (if j < 573 then (if j < 572 then (if j = 571 then 0x800017dd9b70e449720b7f56d721f2a2a4d else 0) else (if j = 572 then 0x800018956c652249366a8055a7add6a0a5f else 0)) else (if j < 574 then (if j = 573 then 0x800018c1b86de2d8c20382d66709fd9fa4f else 0) else (if j < 583 then (if j = 574 then 0x80001879fa5ee2892dfb8155f6ee1f9e248 else 0) else (if j = 583 then 0x800017ba278bc70e09c387a368dd1fa71c2 else 0)))))) else (if j < 662 then (if j < 653 then (if j < 632 then (if j < 631 then (if j = 630 then 0x800016766186d2c68f2464aec9290479a4a else 0) else (if j = 631 then 0x8000183a5c63988862736c2ea8d91378638 else 0)) else (if j < 649 then (if j = 632 then 0x8000133a77a2862af31262ef193cd982651 else 0) else (if j = 649 then 0x80001762138a059f3dbf8b63d8a505a79d1 else 0))) else (if j < 655 then (if j < 654 then (if j = 653 then 0x800017561893436f29bc8922b8b11eab9c1 else 0) else (if j = 654 then 0x8000173a009646de55ce86e368e922a61c2 else 0)) else (if j < 656 then (if j = 655 then 0x800717261393001f9de8886308753ea19d5 else 0) else (if j < 657 then (if j = 656 then 0x800646820f9b801fb1ed8622d88d50a25c7 else 0) else (if j = 657 then 0x800a8715f79c401fadde87e2185d5b9edd8 else 0))))) else (if j < 669 then (if j < 665 then (if j < 663 then (if j = 662 then 0x803617b1aae991d58e415cddeffd36765a4 else 0) else (if j = 663 then 0x80363685b0e61175ba8e609d6ffd4773596 else 0)) else (if j < 666 then (if j = 665 then 0x803627f5c4e75415a9f25c9e9ffd23761af else 0) else (if j = 666 then 0x8035f771d9e78fc5d63860dd2ffd39759a1 else 0))) else (if j < 730 then (if j < 710 then (if j = 669 then 0x8036569d9ee71504fa8e5e1e3ffd4174596 else 0) else (if j = 710 then 0x803ff26de29c1ce5cbd2ca9967e241938b7 else 0)) else (if j < 736 then (if j = 730 then 0x80001d1af601a7745636b0de14763d6be56 else 0) else (if j < 743 then (if j = 736 then 0x80001c02de13a514f24aaf1ec4be2a6c253 else 0) else (if j = 743 then 0x8036fe6d9a7cd864822fffdd061d8e6a173 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 499 oHint uHint (499+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 499 oHint uHint (499+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 499 oHint uHint (499+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 499 oHint uHint (499+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 499 oHint uHint (499+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 499 oHint uHint (499+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 499 oHint uHint (499+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 499 oHint uHint (499+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 499 oHint uHint (499+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 499 oHint uHint (499+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 499 oHint uHint (499+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 499 oHint uHint (499+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 499 oHint uHint (499+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 499 oHint uHint (499+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 499 oHint uHint (499+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 499 oHint uHint (499+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 499 oHint uHint (499+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 499 oHint uHint (499+k)) 272 12 := by
  decide +kernel


theorem checked : Rows 499 500 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192)) (append_segment (append_segment pass208 pass224) (append_segment pass240 (append_segment pass256 pass272)))))

end Row499

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
