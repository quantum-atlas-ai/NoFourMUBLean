import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row442

private def oHint (j : Nat) : Nat := (if j < 586 then (if j < 512 then (if j < 474 then (if j = 472 then 0x46eb0768f3cd0e0ffd217c15ecd84cf096e else 0) else (if j < 511 then (if j = 474 then 0x446a077912c94e5ffd0880145d2843e6995 else 0) else (if j = 511 then 0x78f42232b1d6882a524c00700bf241e143f else 0))) else (if j < 584 then (if j = 512 then 0x8a337286bbc502a95b0800749b0604e1c6c else 0) else (if j < 585 then (if j = 584 then 0x78af13ba30d4001a9ae31f6a8ae69bca862 else 0) else (if j = 585 then 0x66f2721641e5cceaba2113e99c1ecbd1801 else 0)))) else (if j < 589 then (if j < 587 then (if j = 586 then 0x7b3372b67bdd007a36c6006fdb9e75e341c else 0) else (if j < 588 then (if j = 587 then 0x85ac158e11b94017b7b02aabe9c275c749c else 0) else (if j = 588 then 0x8bf1539a78c280188b6b0a329a8e25dd875 else 0))) else (if j < 593 then (if j < 592 then (if j = 589 then 0x5a35b1225af3181ba5250628eda6b3cec01 else 0) else (if j = 592 then 0x6bb1930632d90fc82e9c10ab8beaacd8401 else 0)) else (if j < 724 then (if j = 593 then 0x907174266fb9004663ff0633fa6a24dec75 else 0) else (if j = 724 then 0x726fe6933034dc3766c88559b863ff30d75 else 0)))))

private def uHint (j : Nat) : Nat := (if j < 628 then (if j < 620 then (if j < 510 then (if j < 497 then (if j = 488 then 0x80376717ff60d6f4fa09613986f19d8a164 else 0) else (if j = 497 then 0x80365737ff5e17e4c60b63b84715ae8e143 else 0)) else (if j < 619 then (if j = 510 then 0x8000162d44835d4f81764aa876fe7d73a41 else 0) else (if j = 619 then 0x800018fa674ff144b5e76469064d39b3646 else 0))) else (if j < 622 then (if j < 621 then (if j = 620 then 0x8000185e6b666b64de046868067946afa3e else 0) else (if j = 621 then 0x8000195a595d6fd4b9bd692846493ab024d else 0)) else (if j < 623 then (if j = 622 then 0x8000184a245271b5f1f46167e69d31c0229 else 0) else (if j < 625 then (if j = 623 then 0x800018022448755556195de836753bc2629 else 0) else (if j = 625 then 0x800017220c5470e64e405d6706d539c6e16 else 0))))) else (if j < 675 then (if j < 672 then (if j < 671 then (if j = 628 then 0x80001845d84736d63e075d6776853ac6a22 else 0) else (if j = 671 then 0x800018f1f34eb8372d489496b5fa5e64adc else 0)) else (if j < 673 then (if j = 672 then 0x8001c353ff3861587a0a816267616a7ea9e else 0) else (if j < 674 then (if j = 673 then 0x8000151feb33254771ca866157158377ab2 else 0) else (if j = 674 then 0x8000129fe15be1b7a1f98361275971762c6 else 0)))) else (if j < 677 then (if j < 676 then (if j = 675 then 0x8000135f915f6327e5e583e157696f72acc else 0) else (if j = 676 then 0x8000120b98685f3872258260d7b56374ecb else 0)) else (if j < 682 then (if j = 677 then 0x80001417715d2177960f865fe77d6e726d7 else 0) else (if j < 683 then (if j = 682 then 0x800012caf58de177ba10865f97c56d666fa else 0) else (if j = 683 then 0x8000133ad7979fe7122e885e57d16a63711 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 442 oHint uHint (442+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 442 oHint uHint (442+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 442 oHint uHint (442+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 442 oHint uHint (442+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 442 oHint uHint (442+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 442 oHint uHint (442+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 442 oHint uHint (442+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 442 oHint uHint (442+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 442 oHint uHint (442+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 442 oHint uHint (442+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 442 oHint uHint (442+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 442 oHint uHint (442+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 442 oHint uHint (442+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 442 oHint uHint (442+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 442 oHint uHint (442+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 442 oHint uHint (442+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 442 oHint uHint (442+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 442 oHint uHint (442+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 442 oHint uHint (442+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 442 oHint uHint (442+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 442 oHint uHint (442+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 442 oHint uHint (442+k)) 336 5 := by
  decide +kernel


theorem checked : Rows 442 443 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 pass192) (append_segment pass208 (append_segment pass224 pass240))) (append_segment (append_segment pass256 (append_segment pass272 pass288)) (append_segment pass304 (append_segment pass320 pass336)))))

end Row442

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
