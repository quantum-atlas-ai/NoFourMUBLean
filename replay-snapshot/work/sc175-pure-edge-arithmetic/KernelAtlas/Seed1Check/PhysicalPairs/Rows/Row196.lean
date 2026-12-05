import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row196

private def oHint (j : Nat) : Nat := (if j < 767 then (if j < 519 then (if j < 514 then (if j = 513 then 0xc458c893672658b77e7a58ea83a9f9ffd25 else 0) else (if j < 515 then (if j = 514 then 0xc3d8b8477e2a16075a9b5ae9d345feffd3d else 0) else (if j = 515 then 0xc49a68df731f5c56827c5a6a63a5faffd24 else 0))) else (if j < 598 then (if j = 519 then 0xc299686f8d1eda17227f59a8a36208ffd46 else 0) else (if j < 766 then (if j = 598 then 0xc39a487f722057b7a6915c2873a5ffffd36 else 0) else (if j = 766 then 0x6b4cc693ff36d0b93a34c16213c49c6cfc0 else 0)))) else (if j < 780 then (if j < 778 then (if j = 767 then 0x764ac6e3ff30930a1ddad021d3b46c77794 else 0) else (if j < 779 then (if j = 778 then 0x6f8b06e3ff370f893a30ca61f3c095687b7 else 0) else (if j = 779 then 0x790c0667ff38d1c9f5f6cb21c388857ab8e else 0))) else (if j < 781 then (if j = 780 then 0x7d4936dfff37d039d5fbd961b3887871388 else 0) else (if j < 782 then (if j = 781 then 0x72cc071fff3dd1687619c3e07398ab727b5 else 0) else (if j = 782 then 0x814a771fff3cd28919e2d35fe360907bf84 else 0)))))

private def uHint (j : Nat) : Nat := (if j < 624 then (if j < 353 then (if j < 214 then (if j < 210 then (if j < 208 then (if j = 207 then 0x803ff4b298bb5b88e1637c2195561c626fe else 0) else (if j < 209 then (if j = 208 then 0x803ff52ed3a59ee7ed657321f5620c6ab0b else 0) else (if j = 209 then 0x803ff4b6a3d215d94d3d7ca2751e1f5f301 else 0))) else (if j < 212 then (if j < 211 then (if j = 210 then 0x803ff51ed9ba9a085d407422f5260f66f0e else 0) else (if j = 211 then 0x803ff4fa71bddada21297ae32509e467b1c else 0)) else (if j < 213 then (if j = 212 then 0x803ff5b6d4a51e98c5137062e541ec6b72b else 0) else (if j = 213 then 0x803ff56ec0cdd429950a75e454f1fc64718 else 0)))) else (if j < 277 then (if j < 270 then (if j < 264 then (if j = 214 then 0x803ff692a2af57e965287424054df263b1c else 0) else (if j = 264 then 0x803d6ffcc97b1b53aaa44bac396148a75bf else 0)) else (if j < 275 then (if j = 270 then 0x8036affd976dde26513fd121c8b96e545a1 else 0) else (if j = 275 then 0x803505fe3d65c01eb6f29be535f8b49d695 else 0))) else (if j < 337 then (if j < 309 then (if j = 277 then 0x803677ae465b001e12d09a669600a39c69d else 0) else (if j = 309 then 0x8039469a544d801e8f1ea3a6b5c8619fab9 else 0)) else (if j < 351 then (if j = 337 then 0x800014ba03aaa54789f56365790568c3157 else 0) else (if j = 351 then 0x800e44a27193e14ffc036de20881d7a758f else 0))))) else (if j < 420 then (if j < 357 then (if j < 355 then (if j < 354 then (if j = 353 then 0x800b045e6594e6bf0c016c62c8c5daa8d74 else 0) else (if j = 354 then 0x800d24ba6b9227ee74016d22b8addda697f else 0)) else (if j < 356 then (if j = 355 then 0x8009a4c656972abdbc016b23990ddca7960 else 0) else (if j = 356 then 0x8005150658986a1d88016863d909ddaad59 else 0))) else (if j < 359 then (if j < 358 then (if j = 357 then 0x800014d65f9d6a1c783866e62989d2a9528 else 0) else (if j = 358 then 0x800393fe7993eb1e180168a51919d2ae13d else 0)) else (if j < 397 then (if j = 359 then 0x800083fa559aaccdd8016523b92ddeb5137 else 0) else (if j = 397 then 0x800014b6b028aa6a2e5348a9052a479ae44 else 0)))) else (if j < 620 then (if j < 510 then (if j < 442 then (if j = 420 then 0x80001b1e2bb696d40dcc87e5ba7a756c0af else 0) else (if j = 442 then 0x8000150e4ba0251af8e66925f999d6a4d27 else 0)) else (if j < 619 then (if j = 510 then 0x803ff5cd538828e8b65663a1ca02aa1eaa6 else 0) else (if j = 619 then 0x800019aa7c69e1d7997f9b67f8c95c88950 else 0))) else (if j < 622 then (if j < 621 then (if j = 620 then 0x8000193e6d875bd7bd8798e50921628697c else 0) else (if j = 621 then 0x80001a1659809fd7b9419e25f8fd4d86974 else 0)) else (if j < 623 then (if j = 622 then 0x8000195a457521a865679b66d8e14b8b967 else 0) else (if j = 623 then 0x800019265964e457b9a49a67d8c55f8a94d else 0)))))) else (if j < 669 then (if j < 661 then (if j < 628 then (if j < 626 then (if j = 624 then 0x8000192269781d58917f996648dd598c968 else 0) else (if j < 627 then (if j = 626 then 0x8000196a2e8cdcf82d729ba3d935598698c else 0) else (if j = 627 then 0x8000197e3e8edb38e5439be449154c8a58c else 0))) else (if j < 659 then (if j < 629 then (if j = 628 then 0x8000197a1d6a651849839d26b8c1568c15c else 0) else (if j = 629 then 0x800018ea337e5df92d7599e588ed508e176 else 0)) else (if j < 660 then (if j = 659 then 0x800018ce4376a0a841967da5f975758c99e else 0) else (if j = 660 then 0x800018b2856824375d947da6993d5e8adbf else 0)))) else (if j < 665 then (if j < 663 then (if j < 662 then (if j = 661 then 0x800018766274621711cb8026b94d508b9ba else 0) else (if j = 662 then 0x8000195e437e1d77adac83e68995678619f else 0)) else (if j < 664 then (if j = 663 then 0x800018d2497d9ca769e98227b97558879a1 else 0) else (if j = 664 then 0x800019326272a07755ab8266a9655c881b0 else 0))) else (if j < 667 then (if j < 666 then (if j = 665 then 0x80001936687ee0a7d150812579ad73851ac else 0) else (if j = 666 then 0x800019267d7ddce711b18267f99158819af else 0)) else (if j < 668 then (if j = 667 then 0x8000193e9d762026719d82e7595d53819ca else 0) else (if j = 668 then 0x8000186a8879e2e7716d7ca6296d6887dc0 else 0))))) else (if j < 769 then (if j < 763 then (if j < 719 then (if j < 710 then (if j = 669 then 0x8000189667819e3659f683e7e9713e85dba else 0) else (if j = 710 then 0x803ff8a0df9a5e393e5d7c5f48b5fdda886 else 0)) else (if j < 762 then (if j = 719 then 0x803787a801e32dd59644589eaac36f65903 else 0) else (if j = 762 then 0x80001939fd9b958b1928bb1b1af5706758b else 0))) else (if j < 765 then (if j < 764 then (if j = 763 then 0x803ffa6bc502e5686d25c49ac93cfe76e15 else 0) else (if j = 764 then 0x80346b4b640063282d8da9db28f17678a0e else 0)) else (if j < 768 then (if j = 765 then 0x802ffbcb440065478d92a09c88c58e79e06 else 0) else (if j = 768 then 0x803ff7df473ca309b533ca1c48b8f277617 else 0)))) else (if j < 774 then (if j < 772 then (if j < 771 then (if j = 769 then 0x803ff95b441de1694189c459c9292276e0a else 0) else (if j = 771 then 0x803ff65f0447646a197bcf9cc884fe795f2 else 0)) else (if j < 773 then (if j = 772 then 0x803e691b930064098186c85bc91117731f9 else 0) else (if j = 773 then 0x803ff7f74e2d1f6ab560cf1b888d0e7460f else 0))) else (if j < 776 then (if j < 775 then (if j = 774 then 0x803ff5fef856a13b0d5ad15cb8190376e11 else 0) else (if j = 775 then 0x803ff85b542c66a89d53cadb88dcfd7d9ee else 0)) else (if j < 777 then (if j = 776 then 0x803ff9bb6f146039d15ccb1968bd2378e0b else 0) else (if j = 777 then 0x803ffaa3b00a642900ffc8d928bd167b617 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 196 oHint uHint (196+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 196 oHint uHint (196+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 196 oHint uHint (196+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 196 oHint uHint (196+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 196 oHint uHint (196+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 196 oHint uHint (196+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 196 oHint uHint (196+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 196 oHint uHint (196+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 196 oHint uHint (196+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 196 oHint uHint (196+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 196 oHint uHint (196+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 196 oHint uHint (196+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 196 oHint uHint (196+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 196 oHint uHint (196+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 196 oHint uHint (196+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 196 oHint uHint (196+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 196 oHint uHint (196+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 196 oHint uHint (196+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 196 oHint uHint (196+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 196 oHint uHint (196+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 196 oHint uHint (196+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 196 oHint uHint (196+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 196 oHint uHint (196+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 196 oHint uHint (196+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 196 oHint uHint (196+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 196 oHint uHint (196+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 196 oHint uHint (196+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 196 oHint uHint (196+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 196 oHint uHint (196+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 196 oHint uHint (196+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 196 oHint uHint (196+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 196 oHint uHint (196+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 196 oHint uHint (196+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 196 oHint uHint (196+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 196 oHint uHint (196+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 196 oHint uHint (196+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 196 oHint uHint (196+k)) 576 11 := by
  decide +kernel


theorem checked : Rows 196 197 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192)) (append_segment (append_segment pass208 pass224) (append_segment pass240 (append_segment pass256 pass272))))) (append_segment (append_segment (append_segment (append_segment pass288 pass304) (append_segment pass320 pass336)) (append_segment (append_segment pass352 pass368) (append_segment pass384 (append_segment pass400 pass416)))) (append_segment (append_segment (append_segment pass432 pass448) (append_segment pass464 (append_segment pass480 pass496))) (append_segment (append_segment pass512 pass528) (append_segment pass544 (append_segment pass560 pass576))))))

end Row196

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
