import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row434

private def oHint (j : Nat) : Nat := (if j < 683 then (if j < 676 then (if j = 674 then 0xa632951631a11733db97914dcffd052fb0c else 0) else (if j = 676 then 0xa632e47a29a65504ab9b8d4eeffd0f2532a else 0)) else (if j < 687 then (if j = 683 then 0xa47203a625ba5694ab6c844c5ffd2034b2a else 0) else (if j = 687 then 0xa1f09351fbc5576527547c8ccffd343672b else 0)))

private def uHint (j : Nat) : Nat := (if j < 576 then (if j < 487 then (if j < 453 then (if j < 450 then (if j < 449 then (if j = 441 then 0x803c8f155f5b6916b52effd9b4a9b27dd9d else 0) else (if j = 449 then 0x803e4ff94a68a2929646ffddb3adc97ad8c else 0)) else (if j < 452 then (if j = 450 then 0x803ccf696b5ca2e535cdffdad475c17a993 else 0) else (if j = 452 then 0x803e7f81465c6b54e978ffdb7445b77d997 else 0))) else (if j < 455 then (if j < 454 then (if j = 453 then 0x803e0fc95862ead335afffdc93c9bf80591 else 0) else (if j = 454 then 0x803d3fc98964dfa31232ffdbe401cf7ad8e else 0)) else (if j < 466 then (if j = 455 then 0x803d5ff958661a134e9dffde43b9d576d80 else 0) else (if j < 467 then (if j = 466 then 0x80001969ed576d235aa79993bb9d765b685 else 0) else (if j = 467 then 0x80001975c2582c64469c9b546b796b5ce82 else 0))))) else (if j < 493 then (if j < 489 then (if j < 488 then (if j = 487 then 0x80001929a48c227705fd79dff6ce5086a01 else 0) else (if j = 488 then 0x800019aa0274a0c6e2018420665242895f5 else 0)) else (if j < 491 then (if j = 489 then 0x80001a5da57422c78de87f5fd6da3488dff else 0) else (if j = 491 then 0x800019c99576670739e47d9e17324886e01 else 0))) else (if j < 495 then (if j < 494 then (if j = 493 then 0x80001995ec64a157b61e839ee68a2f8ca06 else 0) else (if j = 494 then 0x8000194d6d7c2676ea2f7a1dd73a4686215 else 0)) else (if j < 499 then (if j = 495 then 0x8000183d9f82a616fe28795d8712588760e else 0) else (if j < 537 then (if j = 499 then 0x8000189d6d7aa4a81235781d473a3b8aa1d else 0) else (if j = 537 then 0x80001b4620948f945aafa19e5a491254e9d else 0)))))) else (if j < 627 then (if j < 620 then (if j < 603 then (if j < 577 then (if j = 576 then 0x803ff509e27ecd2c031161b0e67e699b0fc else 0) else (if j = 577 then 0x803ff5bdb46d47dd275f5d6ff6be61a28f4 else 0)) else (if j < 618 then (if j = 603 then 0x800018120053e4474e935fe136de2c8367c else 0) else (if j = 618 then 0x803ffb1c6c8adf5d0d6a8df436aaa02b198 else 0))) else (if j < 622 then (if j < 621 then (if j = 620 then 0x803607de34e75017796989910ffd3464203 else 0) else (if j = 621 then 0x8036085e28e393a7413b89d0dffd306360b else 0)) else (if j < 624 then (if j = 622 then 0x8035177deae415188d3e8b111ffd3661605 else 0) else (if j < 626 then (if j = 624 then 0x8035079a03e78fd8c1598751cffd425fa03 else 0) else (if j = 626 then 0x803637c5f3e491b869628a113ffd36639ff else 0))))) else (if j < 667 then (if j < 647 then (if j < 629 then (if j = 627 then 0x8035c789f0eb10096d3087917ffd445f608 else 0) else (if j = 629 then 0x8034f709bae911ca014a8891effd485e1fe else 0)) else (if j < 658 then (if j = 647 then 0x803ff50d997dcb6cef3960ef071a6997d00 else 0) else (if j = 658 then 0x803ff5093182c31d6ff157f156668c9eceb else 0))) else (if j < 671 then (if j < 670 then (if j = 667 then 0x800019e991799639da36bb5458494492630 else 0) else (if j = 670 then 0x80001a09768e9527ca8ab51838054490a25 else 0)) else (if j < 762 then (if j = 671 then 0x80001935837e1d68c232ad58580d509561e else 0) else (if j < 779 then (if j = 762 then 0x803ff3bec89adfe72e19a7add3818086215 else 0) else (if j = 779 then 0x80364727b77594f9dce4837ff555df58960 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 434 oHint uHint (434+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 434 oHint uHint (434+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 434 oHint uHint (434+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 434 oHint uHint (434+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 434 oHint uHint (434+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 434 oHint uHint (434+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 434 oHint uHint (434+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 434 oHint uHint (434+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 434 oHint uHint (434+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 434 oHint uHint (434+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 434 oHint uHint (434+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 434 oHint uHint (434+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 434 oHint uHint (434+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 434 oHint uHint (434+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 434 oHint uHint (434+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 434 oHint uHint (434+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 434 oHint uHint (434+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 434 oHint uHint (434+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 434 oHint uHint (434+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 434 oHint uHint (434+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 434 oHint uHint (434+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 434 oHint uHint (434+k)) 336 13 := by
  decide +kernel


theorem checked : Rows 434 435 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 pass192) (append_segment pass208 (append_segment pass224 pass240))) (append_segment (append_segment pass256 (append_segment pass272 pass288)) (append_segment pass304 (append_segment pass320 pass336)))))

end Row434

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
