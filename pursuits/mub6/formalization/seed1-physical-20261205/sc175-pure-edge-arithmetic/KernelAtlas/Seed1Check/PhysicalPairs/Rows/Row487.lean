import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row487

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 655 then (if j < 570 then (if j < 562 then (if j < 544 then (if j < 531 then (if j = 519 then 0x803ff6e1f39f915b5deaa5145a1ad349da9 else 0) else (if j = 531 then 0x800017e2e998546ac0c984a97b88dca1518 else 0)) else (if j < 551 then (if j = 544 then 0x800018625298593a610a85e87aa0f9a0d42 else 0) else (if j = 551 then 0x80001aea9a8f8cf9c5307cab0b00eb9f136 else 0))) else (if j < 564 then (if j < 563 then (if j = 562 then 0x800019399b5ae1692a4d8798a869d492e1f else 0) else (if j = 563 then 0x80001849556424c9ba4f84d9587dc695a1a else 0)) else (if j < 565 then (if j = 564 then 0x80001841a851a519d23d85d81861eb94a12 else 0) else (if j < 566 then (if j = 565 then 0x8000183dc361e51981f686d90801f894a0a else 0) else (if j = 566 then 0x80001745d25de53a42048398c825f298608 else 0))))) else (if j < 631 then (if j < 581 then (if j < 572 then (if j = 570 then 0x800018197268e6a8fa3d84598851df90e1d else 0) else (if j = 572 then 0x800018a5656662d90a6a83d9688dc09222e else 0)) else (if j < 583 then (if j = 581 then 0x800017ee2d8b8eaca19182667a112d99582 else 0) else (if j < 630 then (if j = 583 then 0x8000178e3d90880d79b780a6da19369b572 else 0) else (if j = 630 then 0x800016466a891386671f5daf69191573a66 else 0)))) else (if j < 649 then (if j < 632 then (if j = 631 then 0x80001822626459684e68666f28c52372653 else 0) else (if j = 632 then 0x8000131682a4471ad7045aefd92cec7c66e else 0)) else (if j < 653 then (if j = 649 then 0x8000171e2f8f076eb1a383a769f1209a581 else 0) else (if j < 654 then (if j = 653 then 0x8000172a2f97c43e95b582263a05389ed6c else 0) else (if j = 654 then 0x800017021a9b489db1ba7fe6ea353c9916f else 0)))))) else (if j < 665 then (if j < 660 then (if j < 657 then (if j < 656 then (if j = 655 then 0x8005d6e62c97c01f81d1822669a54b9758a else 0) else (if j = 656 then 0x8005564625a0401f75e080a629bd6097d78 else 0)) else (if j < 659 then (if j = 657 then 0x800996e60ca0401f8dcb82a4f9756895595 else 0) else (if j = 659 then 0x8035e66dabde552632616062fffd3b65d81 else 0))) else (if j < 662 then (if j < 661 then (if j = 660 then 0x8035166dbdddd775da4260232ffd396697e else 0) else (if j = 661 then 0x8035d62992dfd875767e5e236ffd3e66d7b else 0)) else (if j < 663 then (if j = 662 then 0x80363799a9e412a5b2475d62affd396ad82 else 0) else (if j < 664 then (if j = 663 then 0x80367679aee0d255e29261621ffd4968575 else 0) else (if j = 664 then 0x80356731ade1558592435de2dffd3969d80 else 0))))) else (if j < 670 then (if j < 667 then (if j < 666 then (if j = 665 then 0x803657ddc0e254c5c9fe5be35ffd296a590 else 0) else (if j = 666 then 0x8036175dd4e210a5f64160a20ffd3c6a180 else 0)) else (if j < 668 then (if j = 667 then 0x8035c799d8e294556a145d629ffd346b585 else 0) else (if j < 669 then (if j = 668 then 0x8036669dc9ded675ee305e635ffd3166d8a else 0) else (if j = 669 then 0x8036c6919ce255a526935e22bffd4469977 else 0)))) else (if j < 741 then (if j < 710 then (if j = 670 then 0x80387719bcead533f68157230ffd386d18b else 0) else (if j = 710 then 0x803ff225e09f9a95dffbcfdbb97a198c45e else 0)) else (if j < 742 then (if j = 741 then 0x8035de4d927499944260ffdee7617e5fd3d else 0) else (if j < 743 then (if j = 742 then 0x80362e5166625994daadffdfc7617060d39 else 0) else (if j = 743 then 0x8036ae39a17c5884c227ffdf5741855c547 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 487 oHint uHint (487+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 487 oHint uHint (487+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 487 oHint uHint (487+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 487 oHint uHint (487+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 487 oHint uHint (487+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 487 oHint uHint (487+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 487 oHint uHint (487+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 487 oHint uHint (487+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 487 oHint uHint (487+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 487 oHint uHint (487+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 487 oHint uHint (487+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 487 oHint uHint (487+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 487 oHint uHint (487+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 487 oHint uHint (487+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 487 oHint uHint (487+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 487 oHint uHint (487+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 487 oHint uHint (487+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 487 oHint uHint (487+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 487 oHint uHint (487+k)) 288 8 := by
  decide +kernel


theorem checked : Rows 487 488 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 (append_segment pass192 pass208))) (append_segment (append_segment pass224 pass240) (append_segment pass256 (append_segment pass272 pass288)))))

end Row487

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
