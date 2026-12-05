import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row491

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 655 then (if j < 567 then (if j < 562 then (if j < 544 then (if j < 531 then (if j = 519 then 0x803ff74deca60e6b55efb0d4578f474b1a2 else 0) else (if j = 531 then 0x800017facf92554a94f188e979c15797d22 else 0)) else (if j < 551 then (if j = 544 then 0x80001876409299ca3d2e886869515a9854d else 0) else (if j = 551 then 0x80001afe8b88cd99a551832bb9395e9393c else 0))) else (if j < 564 then (if j < 563 then (if j = 562 then 0x8000190dca5b6359160c925826625d8fdff else 0) else (if j = 563 then 0x8000183d8e62e639a20e8f19265e5591dfb else 0)) else (if j < 565 then (if j = 564 then 0x80001835dc512679c1fc9017f6427790df4 else 0) else (if j < 566 then (if j = 565 then 0x80001839f96166b965b09218c5de82911ec else 0) else (if j = 566 then 0x8000174e085c666a21c68e58c5fe7d941eb else 0))))) else (if j < 571 then (if j < 569 then (if j < 568 then (if j = 567 then 0x800018f6276061d92db3951815f677919f0 else 0) else (if j = 568 then 0x800017ca4266a5b9757a9258f59692929e5 else 0)) else (if j < 570 then (if j = 569 then 0x80001849f365231979d890d8d61e6592df6 else 0) else (if j = 570 then 0x80001815ab68a818d5fa8e9966366c8cdfe else 0))) else (if j < 630 then (if j < 572 then (if j = 571 then 0x800017d5c971e66921cd8f59e60a65909f8 else 0) else (if j = 572 then 0x800018799a66e478e62e8e19168e498ea0e else 0)) else (if j < 631 then (if j = 630 then 0x800016e66d81d3966b0b706e683d4a71e34 else 0) else (if j < 632 then (if j = 631 then 0x8000187a696218b82668772e08015271a25 else 0) else (if j = 632 then 0x800013f6829bc7aa86f76fae88592779e34 else 0)))))) else (if j < 722 then (if j < 663 then (if j < 657 then (if j < 656 then (if j = 655 then 0x8004f6c62698001f49ed862598b19f93980 else 0) else (if j = 656 then 0x800486221fa0801f49f9846568c1b393d70 else 0)) else (if j < 662 then (if j = 657 then 0x800926ca069fc01f59e886244889b391d8f else 0) else (if j = 662 then 0x80374761a3edd0d56a6455a3dffd7362973 else 0))) else (if j < 666 then (if j < 665 then (if j = 663 then 0x80378615aae990b5a6b55a233ffd835fd64 else 0) else (if j = 665 then 0x803767a9bbec931582145464bffd626197f else 0)) else (if j < 669 then (if j = 666 then 0x80371719d3eb8ea5b65e59631ffd766256f else 0) else (if j < 710 then (if j = 669 then 0x8037c63196eb9444d6b657240ffd7c60d66 else 0) else (if j = 710 then 0x803ff24dbfab9925fff2c8183a020ea2449 else 0))))) else (if j < 733 then (if j < 730 then (if j < 727 then (if j = 722 then 0x80001ac66f3863a5726cb3df35064d60e30 else 0) else (if j = 727 then 0x80001af2942ee5956e44b2dee50a5962e24 else 0)) else (if j < 731 then (if j = 730 then 0x80027d56f90067347e23be5e44e65162617 else 0) else (if j = 731 then 0x8005bcced5006595d62eb49e758e4664a13 else 0))) else (if j < 741 then (if j < 736 then (if j = 733 then 0x80001a729b342315a664b49f95224361229 else 0) else (if j = 736 then 0x80001caaea0a6554d63dc01ee4fa4460614 else 0)) else (if j < 742 then (if j = 741 then 0x8035ce498d78d8c46e57ffdc5719b26b519 else 0) else (if j < 743 then (if j = 742 then 0x80361e4d6467d8b4faa0ffdd2721a66c113 else 0) else (if j = 743 then 0x80369e2d9e7fd7b4f620ffdcc6f9b868121 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 491 oHint uHint (491+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 491 oHint uHint (491+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 491 oHint uHint (491+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 491 oHint uHint (491+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 491 oHint uHint (491+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 491 oHint uHint (491+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 491 oHint uHint (491+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 491 oHint uHint (491+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 491 oHint uHint (491+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 491 oHint uHint (491+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 491 oHint uHint (491+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 491 oHint uHint (491+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 491 oHint uHint (491+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 491 oHint uHint (491+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 491 oHint uHint (491+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 491 oHint uHint (491+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 491 oHint uHint (491+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 491 oHint uHint (491+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 491 oHint uHint (491+k)) 288 4 := by
  decide +kernel


theorem checked : Rows 491 492 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 (append_segment pass192 pass208))) (append_segment (append_segment pass224 pass240) (append_segment pass256 (append_segment pass272 pass288)))))

end Row491

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
