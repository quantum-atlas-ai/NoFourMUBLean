import KernelAtlas.Seed1Check.PhysicalPairs.ThresholdBridge

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row289

private def oHint (j : Nat) : Nat := (if j < 722 then (if j < 456 then (if j < 446 then (if j < 444 then (if j = 443 then 0x5b942a02469dc53b49ae9e264005d99a2dd else 0) else (if j < 445 then (if j = 444 then 0x5e144a724da4034b3592a0a5f005de9becc else 0) else (if j = 445 then 0x5f543a9e4aa041aafdc09f65a005e89b2cf else 0))) else (if j < 447 then (if j = 446 then 0x61534b56049cc35bb99e9fe4b005d9a1ad0 else 0) else (if j < 448 then (if j = 447 then 0x60935a7e3fa483bb31969ee5b005e29e2c9 else 0) else (if j = 448 then 0x6552db6e1fa2c2fb5981a1a45005e1a36c1 else 0)))) else (if j < 504 then (if j < 457 then (if j = 456 then 0x66d2eb9626a4002b2da4a0644005eea2abd else 0) else (if j < 503 then (if j = 457 then 0x66533afa43a242aad5a1a2e44005eea02be else 0) else (if j = 503 then 0x6092cb15e69505cc15b29ee46005d3a22dc else 0))) else (if j < 720 then (if j < 505 then (if j = 504 then 0x64924b71f09bc3fbd1a19ea43005dca52cc else 0) else (if j = 505 then 0x65d26b32049b45ab9992a1e3c005dda46c8 else 0)) else (if j < 721 then (if j = 720 then 0x88f97981d675fb3564d2ffe7265eca40431 else 0) else (if j = 721 then 0x88789a65977f78f574d7ffe485bedf43462 else 0))))) else (if j < 729 then (if j < 726 then (if j < 724 then (if j = 722 then 0x8af6ea158c79f8f59102ffe485aee745c54 else 0) else (if j < 725 then (if j = 724 then 0x833ba8f6266a7e2568a4ffeb168eb43bc10 else 0) else (if j = 725 then 0x817cb87e4070fdb5b881ffea860ee13741e else 0))) else (if j < 727 then (if j = 726 then 0x7e7c17f26765fdb62c8affebb686d330c16 else 0) else (if j < 728 then (if j = 727 then 0x83fa99061a6d3b8600a6ffe7259b023a443 else 0) else (if j = 728 then 0x7ff86991f374f96624a7ffe6f5a6ca3ec68 else 0)))) else (if j < 737 then (if j < 732 then (if j = 729 then 0x7ff8989e226b7a468cafffe805dadb39450 else 0) else (if j < 734 then (if j = 732 then 0x8339088208703c75f4bfffe955cad33fc2e else 0) else (if j = 734 then 0x7e7aa75a7168bd36b483ffeaa572f93642f else 0))) else (if j < 739 then (if j < 738 then (if j = 737 then 0x75ba08168064bc56ec55ffec659ec133c4a else 0) else (if j = 738 then 0x79b8d6fa9d5ebb77947bffeab546f53244e else 0)) else (if j < 740 then (if j = 739 then 0x76ba785ea261fb370838ffea0532ee31c65 else 0) else (if j = 740 then 0x7bf886f6b95d7b77b45fffe8f45b1938c66 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 418 then (if j < 326 then (if j < 321 then (if j < 316 then (if j = 311 then 0x8037b5f60f8f06fffdceba59d70a8a501ee else 0) else (if j < 320 then (if j = 316 then 0x8000180e867f1adc5cba7267aa60fcaad7e else 0) else (if j = 320 then 0x8000172aa07e97dc111f6f682a7111ab169 else 0))) else (if j < 323 then (if j < 322 then (if j = 321 then 0x8000182a53831c49c9616f66ca9919a8d76 else 0) else (if j = 322 then 0x8000171a56919a1a79606be70ad128a9562 else 0)) else (if j < 325 then (if j = 323 then 0x8000181e8c8815fc98ca6d679aa4ffaed6f else 0) else (if j = 325 then 0x800017c6a784123b855969a83ac10baf95f else 0)))) else (if j < 353 then (if j < 327 then (if j = 326 then 0x8000181e538f58b8b5b26866ab1124aa965 else 0) else (if j < 331 then (if j = 327 then 0x800016c6429cd6da7d9068668b1136aad54 else 0) else (if j = 331 then 0x800018566090143a51756726cb1112afd64 else 0))) else (if j < 416 then (if j < 356 then (if j = 353 then 0x803ff563fb5df2b5e8896d7ee4b9696ba12 else 0) else (if j = 356 then 0x803ff73fa65a2b02e5b659fe655d527323b else 0)) else (if j < 417 then (if j = 416 then 0x8000171a679095d985d468e6eaed36ab554 else 0) else (if j = 417 then 0x8000168a9e970eab959965e80af929af147 else 0))))) else (if j < 675 then (if j < 429 then (if j < 419 then (if j = 418 then 0x8000169aba83cfbda5317167c9ad45ab161 else 0) else (if j < 421 then (if j = 419 then 0x800016526799d21c9d586b66ca893dad552 else 0) else (if j = 421 then 0x800018ea5c961057be2065666a3d6ea8968 else 0))) else (if j < 536 then (if j < 431 then (if j = 429 then 0x800014c9e282699955f96856ba1e308c20e else 0) else (if j = 431 then 0x800014ada89767c86a396c167a1e328561d else 0)) else (if j < 673 then (if j = 536 then 0x803ff6ea1f942c25a1ab46a008fb0077dc7 else 0) else (if j = 673 then 0x800014d244c498270a3b32e6de74a793639 else 0)))) else (if j < 766 then (if j < 679 then (if j < 677 then (if j = 675 then 0x8000149218cb9977862837268e50ac93630 else 0) else (if j = 677 then 0x8000157a0cd75456466e2ca74f388692a3d else 0)) else (if j < 719 then (if j = 679 then 0x80001569d9cf18273e4b34a65e80a494635 else 0) else (if j = 719 then 0x8001bbdc4bf954731ae435671ffc678b225 else 0))) else (if j < 779 then (if j < 767 then (if j = 766 then 0x8036555ddc59228ffd444cd9f9a573e25c9 else 0) else (if j = 767 then 0x80377591a75d254ffd305299497d6be7dba else 0)) else (if j < 781 then (if j = 779 then 0x80361581d75de1bffd3b51d9795177e25cd else 0) else (if j = 781 then 0x803835dd9862a52ffd174919e9cd64ecdb4 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 289 oHint uHint (289+k)) 0 16 := by
  exact threshold_segment 289 oHint uHint 0 16 (by decide) (by decide) (by decide +kernel)


private theorem pass016 :
    segment (fun k => checkPair 289 oHint uHint (289+k)) 16 16 := by
  exact threshold_segment 289 oHint uHint 16 16 (by decide) (by decide) (by decide +kernel)


private theorem pass032 :
    segment (fun k => checkPair 289 oHint uHint (289+k)) 32 16 := by
  exact threshold_segment 289 oHint uHint 32 16 (by decide) (by decide) (by decide +kernel)


private theorem pass048 :
    segment (fun k => checkPair 289 oHint uHint (289+k)) 48 16 := by
  exact threshold_segment 289 oHint uHint 48 16 (by decide) (by decide) (by decide +kernel)


private theorem pass064 :
    segment (fun k => checkPair 289 oHint uHint (289+k)) 64 16 := by
  exact threshold_segment 289 oHint uHint 64 16 (by decide) (by decide) (by decide +kernel)


private theorem pass080 :
    segment (fun k => checkPair 289 oHint uHint (289+k)) 80 16 := by
  exact threshold_segment 289 oHint uHint 80 16 (by decide) (by decide) (by decide +kernel)


private theorem pass096 :
    segment (fun k => checkPair 289 oHint uHint (289+k)) 96 16 := by
  exact threshold_segment 289 oHint uHint 96 16 (by decide) (by decide) (by decide +kernel)


private theorem pass112 :
    segment (fun k => checkPair 289 oHint uHint (289+k)) 112 16 := by
  exact threshold_segment 289 oHint uHint 112 16 (by decide) (by decide) (by decide +kernel)


private theorem pass128 :
    segment (fun k => checkPair 289 oHint uHint (289+k)) 128 16 := by
  exact threshold_segment 289 oHint uHint 128 16 (by decide) (by decide) (by decide +kernel)


private theorem pass144 :
    segment (fun k => checkPair 289 oHint uHint (289+k)) 144 16 := by
  exact threshold_segment 289 oHint uHint 144 16 (by decide) (by decide) (by decide +kernel)


private theorem pass160 :
    segment (fun k => checkPair 289 oHint uHint (289+k)) 160 16 := by
  exact threshold_segment 289 oHint uHint 160 16 (by decide) (by decide) (by decide +kernel)


private theorem pass176 :
    segment (fun k => checkPair 289 oHint uHint (289+k)) 176 16 := by
  exact threshold_segment 289 oHint uHint 176 16 (by decide) (by decide) (by decide +kernel)


private theorem pass192 :
    segment (fun k => checkPair 289 oHint uHint (289+k)) 192 16 := by
  exact threshold_segment 289 oHint uHint 192 16 (by decide) (by decide) (by decide +kernel)


private theorem pass208 :
    segment (fun k => checkPair 289 oHint uHint (289+k)) 208 16 := by
  exact threshold_segment 289 oHint uHint 208 16 (by decide) (by decide) (by decide +kernel)


private theorem pass224 :
    segment (fun k => checkPair 289 oHint uHint (289+k)) 224 16 := by
  exact threshold_segment 289 oHint uHint 224 16 (by decide) (by decide) (by decide +kernel)


private theorem pass240 :
    segment (fun k => checkPair 289 oHint uHint (289+k)) 240 16 := by
  exact threshold_segment 289 oHint uHint 240 16 (by decide) (by decide) (by decide +kernel)


private theorem pass256 :
    segment (fun k => checkPair 289 oHint uHint (289+k)) 256 16 := by
  exact threshold_segment 289 oHint uHint 256 16 (by decide) (by decide) (by decide +kernel)


private theorem pass272 :
    segment (fun k => checkPair 289 oHint uHint (289+k)) 272 16 := by
  exact threshold_segment 289 oHint uHint 272 16 (by decide) (by decide) (by decide +kernel)


private theorem pass288 :
    segment (fun k => checkPair 289 oHint uHint (289+k)) 288 16 := by
  exact threshold_segment 289 oHint uHint 288 16 (by decide) (by decide) (by decide +kernel)


private theorem pass304 :
    segment (fun k => checkPair 289 oHint uHint (289+k)) 304 16 := by
  exact threshold_segment 289 oHint uHint 304 16 (by decide) (by decide) (by decide +kernel)


private theorem pass320 :
    segment (fun k => checkPair 289 oHint uHint (289+k)) 320 16 := by
  exact threshold_segment 289 oHint uHint 320 16 (by decide) (by decide) (by decide +kernel)


private theorem pass336 :
    segment (fun k => checkPair 289 oHint uHint (289+k)) 336 16 := by
  exact threshold_segment 289 oHint uHint 336 16 (by decide) (by decide) (by decide +kernel)


private theorem pass352 :
    segment (fun k => checkPair 289 oHint uHint (289+k)) 352 16 := by
  exact threshold_segment 289 oHint uHint 352 16 (by decide) (by decide) (by decide +kernel)


private theorem pass368 :
    segment (fun k => checkPair 289 oHint uHint (289+k)) 368 16 := by
  exact threshold_segment 289 oHint uHint 368 16 (by decide) (by decide) (by decide +kernel)


private theorem pass384 :
    segment (fun k => checkPair 289 oHint uHint (289+k)) 384 16 := by
  exact threshold_segment 289 oHint uHint 384 16 (by decide) (by decide) (by decide +kernel)


private theorem pass400 :
    segment (fun k => checkPair 289 oHint uHint (289+k)) 400 16 := by
  exact threshold_segment 289 oHint uHint 400 16 (by decide) (by decide) (by decide +kernel)


private theorem pass416 :
    segment (fun k => checkPair 289 oHint uHint (289+k)) 416 16 := by
  exact threshold_segment 289 oHint uHint 416 16 (by decide) (by decide) (by decide +kernel)


private theorem pass432 :
    segment (fun k => checkPair 289 oHint uHint (289+k)) 432 16 := by
  exact threshold_segment 289 oHint uHint 432 16 (by decide) (by decide) (by decide +kernel)


private theorem pass448 :
    segment (fun k => checkPair 289 oHint uHint (289+k)) 448 16 := by
  exact threshold_segment 289 oHint uHint 448 16 (by decide) (by decide) (by decide +kernel)


private theorem pass464 :
    segment (fun k => checkPair 289 oHint uHint (289+k)) 464 16 := by
  exact threshold_segment 289 oHint uHint 464 16 (by decide) (by decide) (by decide +kernel)


private theorem pass480 :
    segment (fun k => checkPair 289 oHint uHint (289+k)) 480 14 := by
  exact threshold_segment 289 oHint uHint 480 14 (by decide) (by decide) (by decide +kernel)


theorem checked : Rows 289 290 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096))) (append_segment (append_segment (append_segment pass112 pass128) (append_segment pass144 pass160)) (append_segment (append_segment pass176 pass192) (append_segment pass208 pass224)))) (append_segment (append_segment (append_segment (append_segment pass240 pass256) (append_segment pass272 pass288)) (append_segment (append_segment pass304 pass320) (append_segment pass336 pass352))) (append_segment (append_segment (append_segment pass368 pass384) (append_segment pass400 pass416)) (append_segment (append_segment pass432 pass448) (append_segment pass464 pass480)))))

end Row289

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
