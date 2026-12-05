import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row387

private def oHint (j : Nat) : Nat := (if j < 612 then (if j < 608 then (if j < 425 then (if j = 424 then 0xcc68a447ec0635dd086e6da29f5033ffc35 else 0) else (if j < 429 then (if j = 425 then 0xcd67d48bfd08357cc45f6424cee432ffc54 else 0) else (if j = 429 then 0xc8287493790b34ed80aa6a639e9c3fffc53 else 0))) else (if j < 610 then (if j < 609 then (if j = 608 then 0x5eb199f47165658ffd33df9e980ce4af0f1 else 0) else (if j = 609 then 0x5defea28526a642ffd47dddef7bd08a80ff else 0)) else (if j < 611 then (if j = 610 then 0x5e727a50966a229ffd12e59d2834ccb7cda else 0) else (if j = 611 then 0x5db1aa407f69a2cffd2be39d27e8edb3ce4 else 0)))) else (if j < 615 then (if j < 613 then (if j = 612 then 0x5a32dab85c68e49ffd17e41d27c0e2bc8d3 else 0) else (if j < 614 then (if j = 613 then 0x5a739b68906ea12ffcd6ea5d17c4b5c20d0 else 0) else (if j = 614 then 0x59f2bb4493725faffce4eb5c178cd5becd8 else 0))) else (if j < 617 then (if j < 616 then (if j = 615 then 0x5af1dab4ae745faffce5eb9c97ccdbb3ce7 else 0) else (if j = 616 then 0x5b315a8c7b6de3effcfbe51e5790e7ad101 else 0)) else (if j < 618 then (if j = 617 then 0x59b12a34756d629ffd2ee91df7f4f1a90e6 else 0) else (if j = 618 then 0x4c759c849684176f94e8ffdcb724a8c58a8 else 0)))))

private def uHint (j : Nat) : Nat := (if j < 438 then (if j < 409 then (if j < 405 then (if j < 403 then (if j = 397 then 0x8000189df586a09751ec8a64492dba8417e else 0) else (if j < 404 then (if j = 403 then 0x8000176a7b91e745bd7c73e619524884d24 else 0) else (if j = 404 then 0x80001816bd92e705691f6fe6b9464a8951b else 0))) else (if j < 407 then (if j < 406 then (if j = 405 then 0x800017da8d9c23856d7673a679823f87113 else 0) else (if j = 406 then 0x800018d6b8a3a354752d73e6498e4c88d01 else 0)) else (if j < 408 then (if j = 407 then 0x8000181273a46584b17476a5799e568210c else 0) else (if j = 408 then 0x800017da40a66344d1cc7aa549ae4e8010a else 0)))) else (if j < 412 then (if j < 410 then (if j = 409 then 0x800018866093a375f17c77a5c9664282d21 else 0) else (if j < 411 then (if j = 410 then 0x8000190ea894a315b11d72a62956438891f else 0) else (if j = 411 then 0x8000190e57a59ff505927b6569ae4482508 else 0))) else (if j < 414 then (if j < 413 then (if j = 412 then 0x80001846359e6015e5ca7ae5899e3980d1a else 0) else (if j = 413 then 0x8000189a3eb49f044dcc7c250a0248808f8 else 0)) else (if j < 415 then (if j = 414 then 0x800017fa3b9f2365e59c76a529aa4380527 else 0) else (if j = 415 then 0x800018ae74a16455793670a4c98e4b85133 else 0))))) else (if j < 744 then (if j < 710 then (if j < 551 then (if j = 438 then 0x8000194925cf5495429f99ded5e2a84be4e else 0) else (if j < 672 then (if j = 551 then 0x8035effd1b8195f50e3ad262e88dc751d5c else 0) else (if j = 672 then 0x803ff595edb79449e61ec7a3567e7a788ae else 0))) else (if j < 742 then (if j < 741 then (if j = 710 then 0x803ff5eaf3a58ad60ad088ade456b96d576 else 0) else (if j = 741 then 0x80001969669dda078e459da06a356893d38 else 0)) else (if j < 743 then (if j = 742 then 0x8000199946931957ca7f9ee04a2d679692f else 0) else (if j = 743 then 0x800019e1949c9748020ca1e0f9e97390934 else 0)))) else (if j < 757 then (if j < 752 then (if j < 745 then (if j = 744 then 0x800019d1689499072a769fe08a216a9113a else 0) else (if j = 745 then 0x8008fffc206ba195f69f995d06421b7722c else 0)) else (if j < 755 then (if j = 752 then 0x80001919909799d8421d9ce0d9e57795534 else 0) else (if j = 755 then 0x8000198d9c9355f8e21ba02109d97f95d1f else 0))) else (if j < 759 then (if j < 758 then (if j = 757 then 0x80001979d29b564859e99ea1b9bd898f92f else 0) else (if j = 758 then 0x800019cd7597d647c6619f20ba397292d26 else 0)) else (if j < 761 then (if j = 759 then 0x800019a1d490d5b85a109e6199998e8fd35 else 0) else (if j = 761 then 0x8000193617951799098d9e22a9219d8dd3f else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 387 oHint uHint (387+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 387 oHint uHint (387+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 387 oHint uHint (387+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 387 oHint uHint (387+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 387 oHint uHint (387+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 387 oHint uHint (387+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 387 oHint uHint (387+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 387 oHint uHint (387+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 387 oHint uHint (387+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 387 oHint uHint (387+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 387 oHint uHint (387+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 387 oHint uHint (387+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 387 oHint uHint (387+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 387 oHint uHint (387+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 387 oHint uHint (387+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 387 oHint uHint (387+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 387 oHint uHint (387+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 387 oHint uHint (387+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 387 oHint uHint (387+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 387 oHint uHint (387+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 387 oHint uHint (387+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 387 oHint uHint (387+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 387 oHint uHint (387+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 387 oHint uHint (387+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 387 oHint uHint (387+k)) 384 12 := by
  decide +kernel


theorem checked : Rows 387 388 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment pass144 (append_segment pass160 pass176)))) (append_segment (append_segment (append_segment pass192 (append_segment pass208 pass224)) (append_segment pass240 (append_segment pass256 pass272))) (append_segment (append_segment pass288 (append_segment pass304 pass320)) (append_segment (append_segment pass336 pass352) (append_segment pass368 pass384)))))

end Row387

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
