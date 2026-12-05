import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row337

private def oHint (j : Nat) : Nat := (if j < 471 then (if j < 466 then (if j < 386 then (if j < 385 then (if j = 384 then 0x41b61418019c600f66bd594ccfb17e8ca3e else 0) else (if j = 385 then 0x3f362450049e9eff9ea651cb5ffd968ca49 else 0)) else (if j < 387 then (if j = 386 then 0x37b583703295de7ffec75e096ff1888d246 else 0) else (if j < 388 then (if j = 387 then 0x3a74c440319a1e2f9a9e5a4a6ffd8b8f236 else 0) else (if j = 388 then 0x3bf5d42c0196e15f22c95d4c7f7d8287653 else 0)))) else (if j < 468 then (if j < 467 then (if j = 466 then 0x39f2d3e8359edd6f96ab5c0b1ffda98522e else 0) else (if j = 467 then 0x39343410019ce0bf16c7598c2fbda47ce5f else 0)) else (if j < 469 then (if j = 468 then 0x3bf39494019ee09ebab55bcd6fc58e81a41 else 0) else (if j < 470 then (if j = 469 then 0x37733460249d9eef22a657cb1ffdab8124d else 0) else (if j = 470 then 0x31b2a35c4d969d9fdec35e88affdb98064e else 0))))) else (if j < 476 then (if j < 473 then (if j < 472 then (if j = 471 then 0x327113a06d975cafbea56348dffdb186628 else 0) else (if j = 472 then 0x33f554440197a18ef2cb59cb3fe18980e6f else 0)) else (if j < 474 then (if j = 473 then 0x32f3f34c17999fef92de648adffd8580648 else 0) else (if j < 475 then (if j = 474 then 0x327294203a985f4efaba624adffd8683a44 else 0) else (if j = 475 then 0x2e31430059959edf6edb68894ffd947ea49 else 0)))) else (if j < 662 then (if j < 659 then (if j = 476 then 0x31b173c82b9e1f9ec2d15fcb2ffda176e5f else 0) else (if j < 661 then (if j = 659 then 0x88bbb0c0a19bdfabfbd214d9cffd56b45e6 else 0) else (if j = 661 then 0x847cc040a89e1f9be3e91859cffd25ae223 else 0))) else (if j < 663 then (if j = 662 then 0x87bac190a4961ebb93dd10db4ffd69ab9ef else 0) else (if j < 669 then (if j = 663 then 0x8d7d20c89893e18c73bc101a3ffd45c1dcc else 0) else (if j = 669 then 0x83fc905cc699e0dbdfc218da7ffd32b1dfb else 0))))))

private def uHint (j : Nat) : Nat := (if j < 555 then (if j < 523 then (if j < 365 then (if j < 362 then (if j < 361 then (if j = 360 then 0x800015e6b29a132a7995676899ed1bb2d74 else 0) else (if j = 361 then 0x8000167a8a97d34a1db764a7d9e129b417d else 0)) else (if j < 363 then (if j = 362 then 0x800015d6859d162a559368a7ba0512b5976 else 0) else (if j = 363 then 0x80001516aa9d15eac1866ae869f90ab6569 else 0))) else (if j < 368 then (if j < 366 then (if j = 365 then 0x800015f681989589d1cd65a879bd2bb0983 else 0) else (if j = 366 then 0x80001626969714caa9866a2789e515b7d6f else 0)) else (if j < 415 then (if j = 368 then 0x800015928999155a61ba67a829d11eb6d6f else 0) else (if j < 520 then (if j = 415 then 0x800019794c7b9898eeac8999c626d471616 else 0) else (if j = 520 then 0x803f015dbdeaec78297c6fde2e6bff2881b else 0))))) else (if j < 539 then (if j < 537 then (if j < 524 then (if j = 523 then 0x803cb34154e0ad0741c270df4ddfff2b021 else 0) else (if j = 524 then 0x803ff32948ea6d86f9b66e9efe6ff72a017 else 0)) else (if j < 538 then (if j = 537 then 0x803ffb96085495454b1b4aed184159d2156 else 0) else (if j = 538 then 0x803ffa79e54a1c25673b4facc8753fd5d46 else 0))) else (if j < 541 then (if j < 540 then (if j = 539 then 0x803ffae5b460db44ff1e52ad481929d5161 else 0) else (if j = 540 then 0x803ffb5dfb5a9a64aaf6502b87f144d9965 else 0)) else (if j < 542 then (if j = 541 then 0x803ff9ed8b555dd5eb4d54ed88712ed553a else 0) else (if j < 554 then (if j = 542 then 0x803ff9add5566074ff1f53ebc8551ad9d63 else 0) else (if j = 554 then 0x803ffa7a2b4958d5bb17492c389159d2955 else 0)))))) else (if j < 630 then (if j < 559 then (if j < 557 then (if j < 556 then (if j = 555 then 0x803ffaea2b5698f546e24aab083159d656a else 0) else (if j = 556 then 0x803ff8edea475ff5e745502c98d526d4150 else 0)) else (if j < 558 then (if j = 557 then 0x803ffa79ee48dc45f313512b08395edc931 else 0) else (if j = 558 then 0x803ff9fdf3585ef542ef526a882136dc563 else 0))) else (if j < 571 then (if j < 561 then (if j = 559 then 0x803ff8ddd34ba146531f54ead8793cdc13b else 0) else (if j = 561 then 0x803ff9edd7535ab63b294eacf88d48d2147 else 0)) else (if j < 604 then (if j = 571 then 0x803726b978ffe165b15b669c8e31a27898d else 0) else (if j < 607 then (if j = 604 then 0x803ffa3c2ee122e53a4961208e93b535445 else 0) else (if j = 607 then 0x803ff8ac31ddea64ce5668e07e0ff82a831 else 0))))) else (if j < 760 then (if j < 632 then (if j < 631 then (if j = 630 then 0x80001689f35e31068642562445daf29799c else 0) else (if j = 631 then 0x80001781e6443477ede7542485e2f49bd8b else 0)) else (if j < 753 then (if j = 632 then 0x8000150204672d67ae5d566485ff0c94583 else 0) else (if j < 754 then (if j = 753 then 0x8000155e1b8a23fd24e0535e994a17cdd2b else 0) else (if j = 754 then 0x8000148a3187e27d750e55def94a0bcf922 else 0)))) else (if j < 762 then (if j < 761 then (if j = 760 then 0x8000149a317c23ee98db509dd93a06dc91c else 0) else (if j = 761 then 0x800015823688a20d30df53df993e0bcad34 else 0)) else (if j < 778 then (if j = 762 then 0x800014c2367e614e3d02531db929eed8542 else 0) else (if j < 780 then (if j = 778 then 0x800017b53d7ae11633506359e99e0bba177 else 0) else (if j = 780 then 0x800017814e8661c5e3276459e9b215b417d else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 337 oHint uHint (337+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 337 oHint uHint (337+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 337 oHint uHint (337+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 337 oHint uHint (337+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 337 oHint uHint (337+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 337 oHint uHint (337+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 337 oHint uHint (337+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 337 oHint uHint (337+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 337 oHint uHint (337+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 337 oHint uHint (337+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 337 oHint uHint (337+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 337 oHint uHint (337+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 337 oHint uHint (337+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 337 oHint uHint (337+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 337 oHint uHint (337+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 337 oHint uHint (337+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 337 oHint uHint (337+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 337 oHint uHint (337+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 337 oHint uHint (337+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 337 oHint uHint (337+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 337 oHint uHint (337+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 337 oHint uHint (337+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 337 oHint uHint (337+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 337 oHint uHint (337+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 337 oHint uHint (337+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 337 oHint uHint (337+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 337 oHint uHint (337+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 337 oHint uHint (337+k)) 432 14 := by
  decide +kernel


theorem checked : Rows 337 338 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096))) (append_segment (append_segment pass112 (append_segment pass128 pass144)) (append_segment (append_segment pass160 pass176) (append_segment pass192 pass208)))) (append_segment (append_segment (append_segment pass224 (append_segment pass240 pass256)) (append_segment (append_segment pass272 pass288) (append_segment pass304 pass320))) (append_segment (append_segment pass336 (append_segment pass352 pass368)) (append_segment (append_segment pass384 pass400) (append_segment pass416 pass432)))))

end Row337

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
