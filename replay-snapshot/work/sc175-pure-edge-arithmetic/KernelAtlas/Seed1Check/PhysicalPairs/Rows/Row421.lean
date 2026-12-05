import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row421

private def oHint (j : Nat) : Nat := (if j < 591 then (if j < 586 then (if j < 584 then (if j = 512 then 0x3de6879994c9f3e00620401cbb5ef38cd30 else 0) else (if j = 584 then 0x7969d69982b8513ffce3b011299e8137e69 else 0)) else (if j < 587 then (if j = 586 then 0x52b4d6dcc7ffd5fd7cc3aa889c4b0523623 else 0) else (if j = 587 then 0x2a2ac491d5e43ff4905242968e9e4b62e13 else 0))) else (if j < 765 then (if j < 593 then (if j = 591 then 0x30aa180919ddb320063a3fda4c332983d0c else 0) else (if j = 593 then 0x362606a1c8c63e100595345d1c96b58bd4e else 0)) else (if j < 772 then (if j = 765 then 0x509e760fff34db2861ea791f9a3e7979128 else 0) else (if j < 776 then (if j = 772 then 0x42d95663ff22d7f7a6807e1c1a76eb56554 else 0) else (if j = 776 then 0x4656e5c7ff2618e7de7e7b5a2a571358157 else 0)))))

private def uHint (j : Nat) : Nat := (if j < 557 then (if j < 537 then (if j < 471 then (if j < 466 then (if j = 422 then 0x803ffb81a45be5043aad7ce3d6758edcd35 else 0) else (if j < 470 then (if j = 466 then 0x800015bdf8785b5cb1dc5ea4c8211a79f38 else 0) else (if j = 470 then 0x8000159df9715b1d2de45d6507f9157bb41 else 0))) else (if j < 498 then (if j < 490 then (if j = 471 then 0x800015961d84990d159c58e608490e78f43 else 0) else (if j = 490 then 0x803ff6e93b9dd70c95ffab5d7775a253eae else 0)) else (if j < 499 then (if j = 498 then 0x803ff794e6895a9cc634a41e47b58552ed3 else 0) else (if j = 499 then 0x803ff779068b972d1635a8de97ad74566bf else 0)))) else (if j < 541 then (if j < 539 then (if j < 538 then (if j = 537 then 0x803ff76ca6f369a5fd9a6d598e8d3547ac8 else 0) else (if j = 538 then 0x803ff70cb1f7eac5999d6fd9be4d4744ac6 else 0)) else (if j < 540 then (if j = 539 then 0x803ff728a1f2eb25fd98701a0e0d524a6ae else 0) else (if j = 540 then 0x803ff640ecf3eb35c98f7418ae6d4e452b6 else 0))) else (if j < 555 then (if j < 542 then (if j = 541 then 0x803ff6f496f8aae62d93701a9df958442bd else 0) else (if j = 542 then 0x803ff5e0eafb6c55c97976991e215b40abf else 0)) else (if j < 556 then (if j = 555 then 0x803ff5212df76b66c5457957deb953356d9 else 0) else (if j = 556 then 0x803ff600d7fe2c064d5f76197e4148386e7 else 0))))) else (if j < 635 then (if j < 560 then (if j < 558 then (if j = 557 then 0x803ff51d11fcab06297d77984e9165376c7 else 0) else (if j < 559 then (if j = 558 then 0x803ff4b52cfb2c56615d7b581e5d6a38ac0 else 0) else (if j = 559 then 0x803fa48129ffebb67d5e7b589e3972332ce else 0))) else (if j < 633 then (if j < 561 then (if j = 560 then 0x803fd49935ffebf715237bd82e8d6c2a2ea else 0) else (if j = 561 then 0x803ff5f4ccfb6b96e15974d96e6156382d7 else 0)) else (if j < 634 then (if j = 633 then 0x800014b75d5aa3061e478b62c7251d6533a else 0) else (if j = 634 then 0x8000155ba63f6435ce3f916326b5166673d else 0)))) else (if j < 691 then (if j < 689 then (if j < 688 then (if j = 635 then 0x800014cf804ca4f5fa3f8f21e6e9246533f else 0) else (if j = 688 then 0x8000155f76526496260f8fe1f6ad316872e else 0)) else (if j < 690 then (if j = 689 then 0x8000155b6158a25676188ce2e6e1286ab20 else 0) else (if j = 690 then 0x800014231d76e2967e318621a7593968b25 else 0))) else (if j < 780 then (if j < 696 then (if j = 691 then 0x8000140f7a5b23c632408b22271d096af43 else 0) else (if j = 696 then 0x800013ff336fe4364e3189e0c73d1669b4b else 0)) else (if j < 782 then (if j = 780 then 0x800014c9a37fa4cd5d895856a9e434b6bae else 0) else (if j = 782 then 0x8000153da583243d755e55d799e030bb39e else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 421 oHint uHint (421+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 421 oHint uHint (421+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 421 oHint uHint (421+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 421 oHint uHint (421+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 421 oHint uHint (421+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 421 oHint uHint (421+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 421 oHint uHint (421+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 421 oHint uHint (421+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 421 oHint uHint (421+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 421 oHint uHint (421+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 421 oHint uHint (421+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 421 oHint uHint (421+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 421 oHint uHint (421+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 421 oHint uHint (421+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 421 oHint uHint (421+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 421 oHint uHint (421+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 421 oHint uHint (421+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 421 oHint uHint (421+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 421 oHint uHint (421+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 421 oHint uHint (421+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 421 oHint uHint (421+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 421 oHint uHint (421+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 421 oHint uHint (421+k)) 352 10 := by
  decide +kernel


theorem checked : Rows 421 422 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 (append_segment pass192 pass208)) (append_segment pass224 (append_segment pass240 pass256))) (append_segment (append_segment pass272 (append_segment pass288 pass304)) (append_segment pass320 (append_segment pass336 pass352)))))

end Row421

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
