import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row394

private def oHint (j : Nat) : Nat := (if j < 643 then (if j < 639 then (if j < 637 then (if j = 636 then 0xbb1a7c65cb9ca4d9d80170418ab3138a238 else 0) else (if j < 638 then (if j = 637 then 0xb5d6fd35a8985ecb181483c01a46cf9ca16 else 0) else (if j = 638 then 0xb41d7b160b9de8891c016986ca031f81245 else 0))) else (if j < 641 then (if j < 640 then (if j = 639 then 0xb81d2b29fa9ea949080166058a4f317f649 else 0) else (if j = 640 then 0xb5da6c51d59ee1aa6801774349f2ff8fe2d else 0)) else (if j < 642 then (if j = 641 then 0xbb589cf5959ea17a881377401a8ef395e2c else 0) else (if j = 642 then 0xbd18ad2988a05e1a48577bc01abaf993213 else 0)))) else (if j < 707 then (if j < 644 then (if j = 643 then 0xb6157da96c98da8b50668b801a12aea7df6 else 0) else (if j < 645 then (if j = 644 then 0xb8556dc5659a972b1ca691001a4ab5a45d9 else 0) else (if j = 645 then 0xbddb6c49dda1e44988016e01ba933884e36 else 0))) else (if j < 709 then (if j < 708 then (if j = 707 then 0xb9588d359b96e00a98317d401abad39921c else 0) else (if j = 708 then 0xb614ae156692d55b98aa97c019f28bb31c3 else 0)) else (if j < 710 then (if j = 709 then 0xba575d955b9a5baac88283801a96b8a2a01 else 0) else (if j = 710 then 0xb6530bd5578d9899b59b9c401a6a66b35ba else 0)))))

private def uHint (j : Nat) : Nat := (if j < 754 then (if j < 547 then (if j < 401 then (if j < 400 then (if j = 399 then 0x80001b5a7348e2e91d1897dad42e67bed8b else 0) else (if j = 400 then 0x80001b1e7e432728cd05971b041276be582 else 0)) else (if j < 486 then (if j = 401 then 0x80001bbaaa2825b9d4f395dae3d25ec7d8c else 0) else (if j = 486 then 0x80001b79d96e9a69219d91d935226abb98b else 0))) else (if j < 550 then (if j < 549 then (if j = 547 then 0x8000164ef8935628f5877251b8d984a46d3 else 0) else (if j = 549 then 0x8000155ee69dd8c8b1936f9268f584a4eca else 0)) else (if j < 603 then (if j = 550 then 0x8000158b148fd229d1b274d058ad7aaaedc else 0) else (if j < 752 then (if j = 603 then 0x8037aafcf45658b69fb96594467539943ff else 0) else (if j = 752 then 0x800017b649901e98518d8f60f6de4b765d9 else 0))))) else (if j < 762 then (if j < 757 then (if j < 756 then (if j = 754 then 0x8000172a81909bf8d57f8c2126da3d751f5 else 0) else (if j = 756 then 0x800017928282da8889c68ca286e2346edfd else 0)) else (if j < 759 then (if j = 757 then 0x8000180a7b969a47c9939061c73226705ef else 0) else (if j < 761 then (if j = 759 then 0x8000186e768ad8c751e58f24274222671f4 else 0) else (if j = 761 then 0x800017f6988f1d29490c8f5fa6b6377b5f5 else 0)))) else (if j < 780 then (if j < 779 then (if j = 762 then 0x800017969b851a49a161892176ce4171a09 else 0) else (if j = 779 then 0x80001732908a571879ea92e4f85da964a11 else 0)) else (if j < 781 then (if j = 780 then 0x80001852438d1ba61e3395a3a799c46aa1d else 0) else (if j < 782 then (if j = 781 then 0x8000189a508718570a2596a3a7d1cc64e19 else 0) else (if j = 782 then 0x8000188a41929ae6760696e357c9cc68612 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 394 oHint uHint (394+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 394 oHint uHint (394+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 394 oHint uHint (394+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 394 oHint uHint (394+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 394 oHint uHint (394+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 394 oHint uHint (394+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 394 oHint uHint (394+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 394 oHint uHint (394+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 394 oHint uHint (394+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 394 oHint uHint (394+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 394 oHint uHint (394+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 394 oHint uHint (394+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 394 oHint uHint (394+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 394 oHint uHint (394+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 394 oHint uHint (394+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 394 oHint uHint (394+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 394 oHint uHint (394+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 394 oHint uHint (394+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 394 oHint uHint (394+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 394 oHint uHint (394+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 394 oHint uHint (394+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 394 oHint uHint (394+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 394 oHint uHint (394+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 394 oHint uHint (394+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 394 oHint uHint (394+k)) 384 5 := by
  decide +kernel


theorem checked : Rows 394 395 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment pass144 (append_segment pass160 pass176)))) (append_segment (append_segment (append_segment pass192 (append_segment pass208 pass224)) (append_segment pass240 (append_segment pass256 pass272))) (append_segment (append_segment pass288 (append_segment pass304 pass320)) (append_segment (append_segment pass336 pass352) (append_segment pass368 pass384)))))

end Row394

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
