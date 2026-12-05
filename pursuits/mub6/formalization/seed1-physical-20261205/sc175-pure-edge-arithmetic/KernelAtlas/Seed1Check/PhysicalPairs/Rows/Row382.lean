import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row382

private def oHint (j : Nat) : Nat := (if j < 642 then (if j < 639 then (if j < 637 then (if j = 636 then 0xc25a6cd9a5a724398c016c069c37206e9f5 else 0) else (if j < 638 then (if j = 637 then 0xc056adf577a65d9af0017d840bfaed801d2 else 0) else (if j = 638 then 0xb8dd8b4df5a4e858e00165cb8b27266a611 else 0))) else (if j < 640 then (if j = 639 then 0xbd9d0b75dda62918d001628a3b933867611 else 0) else (if j < 641 then (if j = 640 then 0xbc9b1c91b4ab210a1c017088cb5f15729f2 else 0) else (if j = 641 then 0xc7187da55bae20ba580170041c671776de7 else 0)))) else (if j < 645 then (if j < 643 then (if j = 642 then 0xd4976ec930b91c4a500a74401d5b4b709bc else 0) else (if j < 644 then (if j = 643 then 0xca53cf4d0dae979b9c2c85801c62ee8bda5 else 0) else (if j = 644 then 0xcdd3bf8104b2d31b487a8d401cbef886979 else 0))) else (if j < 708 then (if j < 707 then (if j = 645 then 0xc55bbca1baade3c9280168c75c1b4c669f1 else 0) else (if j = 707 then 0xc9177e6d5ba61eba9c017781accefe7ddd3 else 0)) else (if j < 709 then (if j = 708 then 0xc852dfad12a510bbe49195001c0abb9cd6d else 0) else (if j = 709 then 0xcf55ef28f8af990aec567d001d06f3869ae else 0)))))

private def uHint (j : Nat) : Nat := (if j < 759 then (if j < 752 then (if j < 401 then (if j < 400 then (if j = 399 then 0x80001b627f4ce2a8a12093e1d56a6ba7d33 else 0) else (if j = 400 then 0x80001b228945a778550b93a1d5467aa812c else 0)) else (if j < 486 then (if j = 401 then 0x80001bd2b62725f988f7916174fe61b293b else 0) else (if j = 486 then 0x80001b69d6755998b9af8cdf763a73a6541 else 0))) else (if j < 756 then (if j < 754 then (if j = 752 then 0x800017ea42915d9755d0942837f6195f999 else 0) else (if j = 754 then 0x8000175a8093db07c9ba9128a7fe055ddb4 else 0)) else (if j < 757 then (if j = 756 then 0x800017d67c8399876e0e92a9e801fb585ba else 0) else (if j = 757 then 0x800018527b9a18d6add09629584df058dac else 0)))) else (if j < 779 then (if j < 762 then (if j < 761 then (if j = 759 then 0x800018be758c9746322994a9f829f3531c6 else 0) else (if j = 761 then 0x8000182a9d935c18393f936747ddff63db6 else 0)) else (if j < 767 then (if j = 762 then 0x800017c29d885908b9958ba6b7ba115e9eb else 0) else (if j = 767 then 0x8000176e71865a87e5f79be9e8e17a5d1c9 else 0))) else (if j < 781 then (if j < 780 then (if j = 779 then 0x800016b2a98a96291dd69b2ab96168589c1 else 0) else (if j = 780 then 0x800017d24f8fdba682229b6928b1855e9d5 else 0)) else (if j < 782 then (if j = 781 then 0x8000183a608857d786129da958e98d581cc else 0) else (if j = 782 then 0x800018264c959ad6e5ed9d28e8e18f5c5c5 else 0)))))

private theorem pass000 :
    segment (fun k => checkPair 382 oHint uHint (382+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 382 oHint uHint (382+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 382 oHint uHint (382+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 382 oHint uHint (382+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 382 oHint uHint (382+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 382 oHint uHint (382+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 382 oHint uHint (382+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 382 oHint uHint (382+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 382 oHint uHint (382+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 382 oHint uHint (382+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 382 oHint uHint (382+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 382 oHint uHint (382+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 382 oHint uHint (382+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 382 oHint uHint (382+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 382 oHint uHint (382+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 382 oHint uHint (382+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 382 oHint uHint (382+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 382 oHint uHint (382+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 382 oHint uHint (382+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 382 oHint uHint (382+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 382 oHint uHint (382+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 382 oHint uHint (382+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 382 oHint uHint (382+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 382 oHint uHint (382+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 382 oHint uHint (382+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 382 oHint uHint (382+k)) 400 1 := by
  decide +kernel


theorem checked : Rows 382 383 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192)))) (append_segment (append_segment (append_segment pass208 (append_segment pass224 pass240)) (append_segment pass256 (append_segment pass272 pass288))) (append_segment (append_segment pass304 (append_segment pass320 pass336)) (append_segment (append_segment pass352 pass368) (append_segment pass384 pass400)))))

end Row382

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
