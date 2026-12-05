import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row389

private def oHint (j : Nat) : Nat := (if j < 643 then (if j < 639 then (if j < 637 then (if j = 636 then 0xbada5c6dc897a58a000168034aa6fc8fa44 else 0) else (if j < 638 then (if j = 637 then 0xb8975d39a496a08b200177c19a56c79fa28 else 0) else (if j = 638 then 0xb35d0b3a0798e88954016487f9f30c86a49 else 0))) else (if j < 641 then (if j < 640 then (if j = 639 then 0xb75cab51f498a9594c016086ba3f1886650 else 0) else (if j = 640 then 0xb61aac45d19ba2ba74016e0549eaf093638 else 0)) else (if j < 642 then (if j = 641 then 0xbdd89d09909a62fab0016c016a9ae39ba3d else 0) else (if j = 642 then 0xc2988d757d9e1f8a7c346f401ae6fa98228 else 0)))) else (if j < 707 then (if j < 644 then (if j = 643 then 0xbd159de95c98dc8b80397d801a4ab2ac20d else 0) else (if j < 645 then (if j = 644 then 0xbf95de05549c191b347d82401a86c1a69f2 else 0) else (if j = 645 then 0xbd9b5c59d99d64c9b00166036a7f2889a3f else 0))) else (if j < 709 then (if j < 708 then (if j = 707 then 0xbe184d799393e1aad00c71c01aeacc9ee31 else 0) else (if j = 708 then 0xbe154e495595177bb47d89401a3294b59dc else 0)) else (if j < 710 then (if j = 709 then 0xc0975dd94e989d9afc5a76001ad2b4a8219 else 0) else (if j = 710 then 0xbe93cbe14b8f5b599d778e401aa675b6dc8 else 0)))))

private def uHint (j : Nat) : Nat := (if j < 603 then (if j < 545 then (if j < 481 then (if j < 400 then (if j = 399 then 0x80001afa8947e2a929208cdc54ee03b6df2 else 0) else (if j < 401 then (if j = 400 then 0x80001aa29741a748d10f8c5c74d213b69e9 else 0) else (if j = 401 then 0x80001b52c32565b9ecfb8b1c5495f9c01f1 else 0))) else (if j < 523 then (if j < 486 then (if j = 481 then 0x80001ac1de795d3851a18a5b15c616af5e7 else 0) else (if j = 486 then 0x80001b25e16d59a94daf885ad5ca0db49e6 else 0)) else (if j < 543 then (if j = 523 then 0x8036496158539b46939f6094e7690c92bff else 0) else (if j = 543 then 0x800015f2df82d859c99f6352498d3fa1b2b else 0)))) else (if j < 550 then (if j < 548 then (if j < 547 then (if j = 545 then 0x800015ba98935c98b9b26193e9a54f9db10 else 0) else (if j = 547 then 0x8000161b1794d648c9775e51c9dd429f736 else 0)) else (if j < 549 then (if j = 548 then 0x800016628a9559d845d6635309a1539e710 else 0) else (if j = 549 then 0x800014f6fda2196881845c1289f944a0329 else 0))) else (if j < 553 then (if j < 552 then (if j = 550 then 0x8000152b339111e9d1aa615089b137a633d else 0) else (if j = 552 then 0x8000173aac8296295dc065d1b97d4aa1322 else 0)) else (if j < 601 then (if j = 553 then 0x8000175e9a8fd2d8f9e26511398d53a3319 else 0) else (if j = 601 then 0x80362b34f856d8b65fb45b96b7691e8b7ff else 0))))) else (if j < 759 then (if j < 752 then (if j < 605 then (if j < 604 then (if j = 603 then 0x80374b1cef559996afa45d9637711a8bfff else 0) else (if j = 604 then 0x80371cdd045c11061fb659577711298d3ff else 0)) else (if j < 606 then (if j = 605 then 0x80365aa121591a95efa35ed60765118ebff else 0) else (if j = 606 then 0x80365bb0f16215b63ba85c570715258cfff else 0))) else (if j < 756 then (if j < 754 then (if j = 752 then 0x800017a65c8ddca83dab88e347720966628 else 0) else (if j = 754 then 0x8000170e9c8fd9a8d1968563b779fa64244 else 0)) else (if j < 757 then (if j = 756 then 0x8000177e997fd86881e485e4e781f45e64b else 0) else (if j = 757 then 0x800018129796d797a5a989a427d1e45f241 else 0)))) else (if j < 779 then (if j < 762 then (if j < 761 then (if j = 759 then 0x800018768d8996472a028b2627c1ef58631 else 0) else (if j = 761 then 0x800017f2b88f1ab93d188922475df169e46 else 0)) else (if j < 767 then (if j = 762 then 0x80001782b98417a9ad758623d746106323b else 0) else (if j = 767 then 0x8000178e6285da979e138d24c8998a6064d else 0))) else (if j < 781 then (if j < 780 then (if j = 779 then 0x800016de958a5688c9f18a6549217b5be4d else 0) else (if j = 780 then 0x800017fa448e1b6642408e2448599361e53 else 0)) else (if j < 782 then (if j = 781 then 0x8000185a518757b746308ee4388d9d5c650 else 0) else (if j = 782 then 0x800018463e93da96ae0d8ee3d8899d60649 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 389 oHint uHint (389+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 389 oHint uHint (389+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 389 oHint uHint (389+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 389 oHint uHint (389+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 389 oHint uHint (389+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 389 oHint uHint (389+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 389 oHint uHint (389+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 389 oHint uHint (389+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 389 oHint uHint (389+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 389 oHint uHint (389+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 389 oHint uHint (389+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 389 oHint uHint (389+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 389 oHint uHint (389+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 389 oHint uHint (389+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 389 oHint uHint (389+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 389 oHint uHint (389+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 389 oHint uHint (389+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 389 oHint uHint (389+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 389 oHint uHint (389+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 389 oHint uHint (389+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 389 oHint uHint (389+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 389 oHint uHint (389+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 389 oHint uHint (389+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 389 oHint uHint (389+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 389 oHint uHint (389+k)) 384 10 := by
  decide +kernel


theorem checked : Rows 389 390 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment pass144 (append_segment pass160 pass176)))) (append_segment (append_segment (append_segment pass192 (append_segment pass208 pass224)) (append_segment pass240 (append_segment pass256 pass272))) (append_segment (append_segment pass288 (append_segment pass304 pass320)) (append_segment (append_segment pass336 pass352) (append_segment pass368 pass384)))))

end Row389

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
