import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row461

private def oHint (j : Nat) : Nat := (if j < 626 then (if j < 622 then (if j < 620 then (if j = 619 then 0x907556c10dffe178ccdada49b81f73748c1 else 0) else (if j < 621 then (if j = 620 then 0x89b61684f3ffded9f4dee289385b547e893 else 0) else (if j = 621 then 0x9234871105ffe2e8bcbad6c9f8237c730c8 else 0))) else (if j < 624 then (if j < 623 then (if j = 622 then 0x97f3465108ffe4189ce0c80b586bad6a8ca else 0) else (if j = 623 then 0x94f4e68cffffe178d4f5d08b986b9b6a8b6 else 0)) else (if j < 625 then (if j = 624 then 0x8e73e62904ffe0390910ce0a88438c784b4 else 0) else (if j = 625 then 0x91345608daffe039ad16cb0c78a7a56e099 else 0)))) else (if j < 629 then (if j < 627 then (if j = 626 then 0x8df4f6ccd2ffdfb9cce9d60b08738275498 else 0) else (if j < 628 then (if j = 627 then 0x8f733680f3ffe15928efcb4ae8478d770bc else 0) else (if j = 628 then 0x99b336d8efffe3681d04bf4cd863cf648cb else 0))) else (if j < 631 then (if j < 630 then (if j = 629 then 0x943245f4f9ffe1b8e919bf0c587fb56f4bf else 0) else (if j = 630 then 0x7d7af9c4e6f216d8553fffc837ef527e447 else 0)) else (if j < 632 then (if j = 631 then 0x8ffc9ae8f0f7df47d473f7438777ff6ec60 else 0) else (if j = 632 then 0x7cb956d4d3ffd3faed56f348e84b6483837 else 0)))))

private def uHint (j : Nat) : Nat := (if j < 559 then (if j < 555 then (if j < 541 then (if j < 538 then (if j = 515 then 0x803ff79d6c89eb1f0810a68e9aaaefad830 else 0) else (if j = 538 then 0x8037f5c5a84e607eb1f962d3f6a9e4ffd9f else 0)) else (if j < 554 then (if j = 541 then 0x8038b5394d5da30eba106094c695e6ffd9b else 0) else (if j = 554 then 0x8037f5ba1c4d5ddee9a965139689dfffdaa else 0))) else (if j < 557 then (if j < 556 then (if j = 555 then 0x80378526515b5baed5886753b65de5ffda7 else 0) else (if j = 556 then 0x803884c5b14da42f21de645416c1d9ffd98 else 0)) else (if j < 558 then (if j = 557 then 0x8038242e105b5e6ed1de67538671f0ffd96 else 0) else (if j = 558 then 0x8037a3c60e64201ed1b96813e675eaffd91 else 0)))) else (if j < 678 then (if j < 561 then (if j < 560 then (if j = 559 then 0x8038b2f9ec60231f15de67d3d689e9ffd8b else 0) else (if j = 560 then 0x80388462384fa0bf399867939695dcffd9d else 0)) else (if j < 595 then (if j = 561 then 0x80389529ce59a07ee5c163145681e0ffda5 else 0) else (if j = 595 then 0x803d46f92b97a96ffc21a0d1d9feefa4061 else 0))) else (if j < 723 then (if j < 714 then (if j = 678 then 0x80001f50ef3de9d5825a9c57b6ce466e65c else 0) else (if j = 714 then 0x80107ffd1d2ca895ee3d8ddc57361379636 else 0)) else (if j < 766 then (if j = 723 then 0x800adffd02376775f63b909be6b22178e45 else 0) else (if j = 766 then 0x800018fd9f8e5768e63b999faa7d5c98147 else 0)))))

private theorem pass000 :
    segment (fun k => checkPair 461 oHint uHint (461+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 461 oHint uHint (461+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 461 oHint uHint (461+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 461 oHint uHint (461+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 461 oHint uHint (461+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 461 oHint uHint (461+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 461 oHint uHint (461+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 461 oHint uHint (461+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 461 oHint uHint (461+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 461 oHint uHint (461+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 461 oHint uHint (461+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 461 oHint uHint (461+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 461 oHint uHint (461+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 461 oHint uHint (461+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 461 oHint uHint (461+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 461 oHint uHint (461+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 461 oHint uHint (461+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 461 oHint uHint (461+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 461 oHint uHint (461+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 461 oHint uHint (461+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 461 oHint uHint (461+k)) 320 2 := by
  decide +kernel


theorem checked : Rows 461 462 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 (append_segment pass256 pass272)) (append_segment pass288 (append_segment pass304 pass320)))))

end Row461

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
