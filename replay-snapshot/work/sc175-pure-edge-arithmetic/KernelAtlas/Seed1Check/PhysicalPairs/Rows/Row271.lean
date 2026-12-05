import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row271

private def oHint (j : Nat) : Nat := (if j < 720 then (if j < 505 then (if j < 448 then (if j < 445 then (if j < 444 then (if j = 443 then 0x6893dabe1f9b47dad59cae21300629992a3 else 0) else (if j = 444 then 0x6b13cb3e26a145eacd7eae60f006269ce9a else 0)) else (if j < 446 then (if j = 445 then 0x6c13bb42289e848a95aaaf60c0062f9ae98 else 0) else (if j < 447 then (if j = 446 then 0x6c534bc1f09b060b2d94ad609006219fe9d else 0) else (if j = 447 then 0x6ed31b5a17a106aacd7caea030062e9f693 else 0)))) else (if j < 457 then (if j < 456 then (if j = 448 then 0x70130be607a0056ad97daca0500626a2a95 else 0) else (if j = 456 then 0x71d2fc0610a182fab196ade0100630a1e8d else 0)) else (if j < 503 then (if j = 457 then 0x71132b92279fc50a5997af5ff006319fe90 else 0) else (if j < 504 then (if j = 503 then 0x6c52db81d494086b71a6aea00006229f6a1 else 0) else (if j = 504 then 0x70d27be9dc9986eb3d92addfa00627a3a95 else 0))))) else (if j < 663 then (if j < 507 then (if j < 506 then (if j = 505 then 0x7092aba9ef99080afd8eae9f900627a2a97 else 0) else (if j = 506 then 0x7092eb46159ac74a81a4b11f7006359e693 else 0)) else (if j < 618 then (if j = 507 then 0x7f50ea9a528b09c9bdd5b4dc50062eb1a71 else 0) else (if j < 662 then (if j = 618 then 0xc95e24f288407b3be4913f2cb007c2bf973 else 0) else (if j = 662 then 0x4e8eb875a7f880120bdbec10a2230b1a74b else 0)))) else (if j < 665 then (if j < 664 then (if j = 663 then 0x5c0fa78da6e38352f7ffe310028f0829b21 else 0) else (if j = 664 then 0x4f8c08a977fec0b17ffffc4e20cf3c16366 else 0)) else (if j < 666 then (if j = 665 then 0x564bb9cd7dfac01207a6ffce40eb431a739 else 0) else (if j < 669 then (if j = 666 then 0x628f0919ade3c0136ba7e58fc2371c2ef0a else 0) else (if j = 669 then 0x59cf776997e847420bffde90c2daf12a329 else 0)))))) else (if j < 731 then (if j < 726 then (if j < 722 then (if j < 721 then (if j = 720 then 0x8a37091dd575fb1640b9ffe4e5c6b64208b else 0) else (if j = 721 then 0x8a35d9c5a18038765cc0ffe23552c3460b3 else 0)) else (if j < 724 then (if j = 722 then 0x8bb4b9919c79f8e654e4ffe23556cb474a7 else 0) else (if j < 725 then (if j = 724 then 0x8439689a1e69fe16548bffe925cea73b86f else 0) else (if j = 725 then 0x8438e8523070fc46ac78ffe7b54ecb39c88 else 0)))) else (if j < 728 then (if j < 727 then (if j = 726 then 0x803917da5a65bcc6f07dffe945bec231c7d else 0) else (if j = 727 then 0x857738be196e7a06d09affe4a516e53bca4 else 0)) else (if j < 729 then (if j = 728 then 0x8275a92df07538f6e099ffe46536b5410bb else 0) else (if j < 730 then (if j = 729 then 0x81b5e87e1c6bb9b720a1ffe5655ac53acaa else 0) else (if j = 730 then 0x86752a61c36d787664c3ffe1b4b2e1454c9 else 0))))) else (if j < 736 then (if j < 733 then (if j < 732 then (if j = 731 then 0x827509ce2c55387724adffe284baf03c8ce else 0) else (if j = 732 then 0x84b67866026e3c06b8abffe6b536c04048e else 0)) else (if j < 734 then (if j = 733 then 0x86f4e8a9e77079a6e0cbffe3d4fad942ca9 else 0) else (if j < 735 then (if j = 734 then 0x807737aa59677b97507fffe7b4e6df37898 else 0) else (if j = 735 then 0x7eb4c8721c6ef9a7608affe594aac3408c0 else 0)))) else (if j < 738 then (if j < 737 then (if j = 736 then 0x8274c9161465b8f71cabffe35476e7418c7 else 0) else (if j = 737 then 0x78b7081e68647ba78454ffe9950eb2354a7 else 0)) else (if j < 739 then (if j = 738 then 0x7b75e77a7d5f3a67d47bffe7c4e2d933cad else 0) else (if j < 740 then (if j = 739 then 0x7a36e8668263f9c79445ffe734c6d3348bf else 0) else (if j = 740 then 0x7cf577a6895eba07f068ffe65432f338cc1 else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 425 then (if j < 353 then (if j < 311 then (if j < 285 then (if j = 281 then 0x803ff57552aecdfe9e11bf16670aca43e03 else 0) else (if j = 285 then 0x803ff6e57f96992b6e03ce92d68aba42634 else 0)) else (if j < 323 then (if j = 311 then 0x8038a652159343dffdd0b057d6deb04ea20 else 0) else (if j < 325 then (if j = 323 then 0x800017a27688d73cccdd7b2347f5b2975d1 else 0) else (if j = 325 then 0x800017528c84549bc55877e3c80dbc97dc5 else 0)))) else (if j < 417 then (if j < 356 then (if j = 353 then 0x803ff51bee62f4c7301b8a3c11ce0e4ea54 else 0) else (if j = 356 then 0x803ff743845fabd3a97e7b3ab1e61d52287 else 0)) else (if j < 418 then (if j = 417 then 0x8000163e829511abc1947423983dd796db5 else 0) else (if j < 419 then (if j = 418 then 0x8000163aa08551adbd3979e477e1bd9a1b4 else 0) else (if j = 419 then 0x8000160e5598543cb15a7762e81dd7979b7 else 0))))) else (if j < 713 then (if j < 429 then (if j < 428 then (if j = 425 then 0x800015560a7e2b18d9cb73527882ab7c64f else 0) else (if j = 428 then 0x80001515dc9567c76e357b121892977665e else 0)) else (if j < 521 then (if j = 429 then 0x80001469d280ebd932107851189aa87aa55 else 0) else (if j < 536 then (if j = 521 then 0x80001732325d654a31af91548602609b224 else 0) else (if j = 536 then 0x803ff532359670b6d165645ea5d76b66a08 else 0)))) else (if j < 719 then (if j < 715 then (if j = 713 then 0x80001a88ced7d7e43eb341e55b91597d66d else 0) else (if j < 718 then (if j = 715 then 0x800019c4eada954506b54024cbbd567de74 else 0) else (if j = 718 then 0x80001d242aca197456cb45a48b695f7d26d else 0))) else (if j < 766 then (if j = 719 then 0x80001af8b4de95841ec63d662c89307c661 else 0) else (if j < 779 then (if j = 766 then 0x80364511f35ba17ffd4955d6e721f8db60d else 0) else (if j = 779 then 0x8035f53dee6020bffd3d5a9666f5f5dc20d else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 271 oHint uHint (271+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 271 oHint uHint (271+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 271 oHint uHint (271+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 271 oHint uHint (271+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 271 oHint uHint (271+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 271 oHint uHint (271+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 271 oHint uHint (271+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 271 oHint uHint (271+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 271 oHint uHint (271+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 271 oHint uHint (271+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 271 oHint uHint (271+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 271 oHint uHint (271+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 271 oHint uHint (271+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 271 oHint uHint (271+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 271 oHint uHint (271+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 271 oHint uHint (271+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 271 oHint uHint (271+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 271 oHint uHint (271+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 271 oHint uHint (271+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 271 oHint uHint (271+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 271 oHint uHint (271+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 271 oHint uHint (271+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 271 oHint uHint (271+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 271 oHint uHint (271+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 271 oHint uHint (271+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 271 oHint uHint (271+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 271 oHint uHint (271+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 271 oHint uHint (271+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 271 oHint uHint (271+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 271 oHint uHint (271+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 271 oHint uHint (271+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 271 oHint uHint (271+k)) 496 16 := by
  decide +kernel


theorem checked : Rows 271 272 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112))) (append_segment (append_segment (append_segment pass128 pass144) (append_segment pass160 pass176)) (append_segment (append_segment pass192 pass208) (append_segment pass224 pass240)))) (append_segment (append_segment (append_segment (append_segment pass256 pass272) (append_segment pass288 pass304)) (append_segment (append_segment pass320 pass336) (append_segment pass352 pass368))) (append_segment (append_segment (append_segment pass384 pass400) (append_segment pass416 pass432)) (append_segment (append_segment pass448 pass464) (append_segment pass480 pass496)))))

end Row271

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
