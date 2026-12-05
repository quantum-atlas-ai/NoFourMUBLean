import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row504

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 575 then (if j < 541 then (if j < 529 then (if j < 520 then (if j < 512 then (if j = 511 then 0x8000862a77930e9ffcc67be6d88551a51b3 else 0) else (if j = 512 then 0x8004762a6d8b4f0ffcea8066384d529fdcb else 0)) else (if j < 521 then (if j = 520 then 0x800017fae88414dad10f7c2bf8594b9a98b else 0) else (if j < 528 then (if j = 521 then 0x80001812958857daa5237d6a78554c9d993 else 0) else (if j = 528 then 0x800019da6e7416e9b9757e2bd7a568951a5 else 0)))) else (if j < 538 then (if j < 533 then (if j = 529 then 0x800019266284da09a53d7fea980156975a8 else 0) else (if j = 533 then 0x8000156a4d68a35a15ff779a47f5d59da40 else 0)) else (if j < 539 then (if j = 538 then 0x800018bdd958a50941f49256053a739de20 else 0) else (if j < 540 then (if j = 539 then 0x800018a9c76be5c8bdd3945735066f9c21b else 0) else (if j = 540 then 0x800018721e6ba48891aa9516c4d6859c616 else 0))))) else (if j < 557 then (if j < 554 then (if j < 542 then (if j = 541 then 0x800018619561a6095e138f973566599da27 else 0) else (if j = 542 then 0x800017f5f568a7e8cdb8925734d28b9ba17 else 0)) else (if j < 555 then (if j = 554 then 0x8000189e4654e409c18e959564ae97a1a0e else 0) else (if j < 556 then (if j = 555 then 0x800018427964e4093d519716345aa5a0208 else 0) else (if j = 556 then 0x8000181df75427c9cdc0915674de8f9f213 else 0)))) else (if j < 559 then (if j < 558 then (if j = 557 then 0x800017e2205f236969d98fd6751a799f221 else 0) else (if j = 558 then 0x8000179a406d2698dd819357448a9b9d210 else 0)) else (if j < 560 then (if j = 559 then 0x800017261461a6c99dc78e1744e6869ea1c else 0) else (if j < 561 then (if j = 560 then 0x800017e26853a61a15689296246aaca2209 else 0) else (if j = 561 then 0x8000184a065ca519c5b0929694d680a1e14 else 0)))))) else (if j < 602 then (if j < 590 then (if j < 586 then (if j < 585 then (if j = 575 then 0x803ff7798891530c8605bd13d5dac558e35 else 0) else (if j = 585 then 0x8009c54a63990eaffcfa7d2538298c9ddc2 else 0)) else (if j < 588 then (if j = 586 then 0x800a361260950e8ffcdc8064d81d799d1d2 else 0) else (if j < 589 then (if j = 588 then 0x800c2616568f8d3ffd0f836497f9759a5e2 else 0) else (if j = 589 then 0x800165ae62a34d0ffcd37726788574a75a2 else 0)))) else (if j < 592 then (if j < 591 then (if j = 590 then 0x8000164a4c9e518fb09f7c25b8715ba7db6 else 0) else (if j = 591 then 0x8001366e5b93115ffca480e5c85545a51c8 else 0)) else (if j < 593 then (if j = 592 then 0x800265824ba1ceaffce07826b8a96aa21af else 0) else (if j < 599 then (if j = 593 then 0x800b26563d980c2ffd077f25483d77989dc else 0) else (if j = 599 then 0x80001a8e707d92b9e9577cec17ad5a991a0 else 0))))) else (if j < 764 then (if j < 670 then (if j < 658 then (if j = 602 then 0x80001a5a717b5329558c7cebe7a16e94da3 else 0) else (if j = 658 then 0x803d65713999074ffe90a91766dacf4ee2f else 0)) else (if j < 671 then (if j = 670 then 0x803ff48203ad5e040746bed6493a10a44b5 else 0) else (if j < 679 then (if j = 671 then 0x803ff2dde1a165a57f28c2d4c969ecadcb4 else 0) else (if j = 679 then 0x803c4f6001aa2667216db2c72a8a5bad52e else 0)))) else (if j < 769 then (if j < 765 then (if j = 764 then 0x80001caaec02a474c267b2de6456486c24d else 0) else (if j = 765 then 0x8005acf6ea006554ea46ac5ea4fe3d6f638 else 0)) else (if j < 775 then (if j = 769 then 0x80001a5e3c4823b53e81a5def4564f6ee5f else 0) else (if j < 778 then (if j = 775 then 0x8000196e4a53e5a5126ba09f844a5771659 else 0) else (if j = 778 then 0x80376ebd9a6c97d4ae5effdbb7016c73950 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 504 oHint uHint (504+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 504 oHint uHint (504+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 504 oHint uHint (504+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 504 oHint uHint (504+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 504 oHint uHint (504+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 504 oHint uHint (504+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 504 oHint uHint (504+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 504 oHint uHint (504+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 504 oHint uHint (504+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 504 oHint uHint (504+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 504 oHint uHint (504+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 504 oHint uHint (504+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 504 oHint uHint (504+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 504 oHint uHint (504+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 504 oHint uHint (504+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 504 oHint uHint (504+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 504 oHint uHint (504+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 504 oHint uHint (504+k)) 272 7 := by
  decide +kernel


theorem checked : Rows 504 505 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192)) (append_segment (append_segment pass208 pass224) (append_segment pass240 (append_segment pass256 pass272)))))

end Row504

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
