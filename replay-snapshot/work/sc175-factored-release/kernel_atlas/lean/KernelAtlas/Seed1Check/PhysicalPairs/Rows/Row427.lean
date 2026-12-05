import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row427

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 622 then (if j < 494 then (if j < 487 then (if j < 455 then (if j < 452 then (if j = 449 then 0x803e1ffd4164a1f26e70f76433d9f470d39 else 0) else (if j = 452 then 0x803fcffd2e55eb446da8fe61e439de7353d else 0)) else (if j < 466 then (if j = 455 then 0x803d5ffd5062192336c8f7a4b3e2006d12d else 0) else (if j < 467 then (if j = 466 then 0x80001965ef57acc38a9d98170b418758669 else 0) else (if j = 467 then 0x80001971c4586c047a939997ab257d59a66 else 0)))) else (if j < 489 then (if j < 488 then (if j = 487 then 0x800019619b9162a6e5e772240746677cdd2 else 0) else (if j = 488 then 0x800019ddf87b20f6c1e97c2466ca5b7f9c5 else 0)) else (if j < 491 then (if j = 489 then 0x80001a899c7a22f771d27763d74e4c7f5d1 else 0) else (if j < 493 then (if j = 491 then 0x800019f18c7ca71725ce762207a25d7d9d3 else 0) else (if j = 493 then 0x800019bde16ae1879e087be2b70646831d9 else 0))))) else (if j < 576 then (if j < 499 then (if j < 495 then (if j = 494 then 0x8000197164822696ce1b72a1a7ae5a7c9ea else 0) else (if j = 495 then 0x8000186995886646e6137221678a6c7dde2 else 0)) else (if j < 537 then (if j = 499 then 0x800018c5638024e7fa2170e117b64e811f2 else 0) else (if j < 575 then (if j = 537 then 0x80001b1e099810b47ea899236a51314be72 else 0) else (if j = 575 then 0x803ff509d4740e4c0338587996fe7494088 else 0)))) else (if j < 619 then (if j < 577 then (if j = 576 then 0x803ff4fdd47fcd1c031f5af8072e868b09b else 0) else (if j < 618 then (if j = 577 then 0x803ff5b5aa6f086cff675736f75e7d93495 else 0) else (if j = 618 then 0x803ffb185c8c1f7d15718776c772a323174 else 0))) else (if j < 620 then (if j = 619 then 0x8036989633e291c6b1698a92effd2e605f2 else 0) else (if j < 621 then (if j = 620 then 0x803767ee35ea4e37a16d8a92affd35609f2 else 0) else (if j = 621 then 0x8037587228e611e7653e8a924ffd31601fc else 0)))))) else (if j < 668 then (if j < 629 then (if j < 625 then (if j < 624 then (if j = 622 then 0x80365785e5e71378cd3f8c927ffd375ddf6 else 0) else (if j = 624 then 0x803647a9ffea4df9055b88934ffd435bdf3 else 0)) else (if j < 626 then (if j = 625 then 0x80365729b8e651c9557d8cd32ffd3b5f1e2 else 0) else (if j < 627 then (if j = 626 then 0x8037b7d1eee7cfe8a5658b128ffd38605f0 else 0) else (if j = 627 then 0x80372791ebee4e19c52f88d2bffd455bdfd else 0)))) else (if j < 647 then (if j < 632 then (if j = 629 then 0x8036370db0ec900a5d4b8a133ffd495a9f1 else 0) else (if j = 632 then 0x8037b7918aeccf4a655a88524ffd37621fb else 0)) else (if j < 658 then (if j = 647 then 0x803ff50d8f7f0bbcd3445af5e7b28388ca5 else 0) else (if j < 667 then (if j = 658 then 0x803f75412f81838cffff57f3c6be8f984c5 else 0) else (if j = 667 then 0x800019d5aa7a57295230b11bf80579879e7 else 0))))) else (if j < 767 then (if j < 714 then (if j < 670 then (if j = 668 then 0x800018c199811a6a0a0aac5a983d748d9ed else 0) else (if j = 670 then 0x800019dd998d96d72a83af1c17896a8d206 else 0)) else (if j < 762 then (if j = 714 then 0x8007dffe4300e697917a863135363f84135 else 0) else (if j < 766 then (if j = 762 then 0x803ff392d8939f57aa1b9833f389c67d9cd else 0) else (if j = 766 then 0x8034873b7e6c558999457efff631fe52935 else 0)))) else (if j < 780 then (if j < 778 then (if j = 767 then 0x8034f7a77474d948b90d7dbff659f155132 else 0) else (if j < 779 then (if j = 778 then 0x8034b7b363725707f57980fff62dfb56521 else 0) else (if j = 779 then 0x8034f73b8d7795c9bcfb7c7ff636005253c else 0))) else (if j < 781 then (if j = 780 then 0x8034f7f3617fd936f1557fbff649f557d1d else 0) else (if j < 782 then (if j = 781 then 0x8034c8276c79d6685d267c7ff661fd52532 else 0) else (if j = 782 then 0x8035086f678618b76cfe7b7ff67df75392f else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 427 oHint uHint (427+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 427 oHint uHint (427+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 427 oHint uHint (427+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 427 oHint uHint (427+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 427 oHint uHint (427+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 427 oHint uHint (427+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 427 oHint uHint (427+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 427 oHint uHint (427+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 427 oHint uHint (427+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 427 oHint uHint (427+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 427 oHint uHint (427+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 427 oHint uHint (427+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 427 oHint uHint (427+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 427 oHint uHint (427+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 427 oHint uHint (427+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 427 oHint uHint (427+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 427 oHint uHint (427+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 427 oHint uHint (427+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 427 oHint uHint (427+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 427 oHint uHint (427+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 427 oHint uHint (427+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 427 oHint uHint (427+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 427 oHint uHint (427+k)) 352 4 := by
  decide +kernel


theorem checked : Rows 427 428 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 (append_segment pass192 pass208)) (append_segment pass224 (append_segment pass240 pass256))) (append_segment (append_segment pass272 (append_segment pass288 pass304)) (append_segment pass320 (append_segment pass336 pass352)))))

end Row427

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
