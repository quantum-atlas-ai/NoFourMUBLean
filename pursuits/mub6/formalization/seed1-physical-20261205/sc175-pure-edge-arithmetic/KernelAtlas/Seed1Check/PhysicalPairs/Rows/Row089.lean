import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row089

private def oHint (j : Nat) : Nat := (if j < 636 then (if j < 391 then (if j < 382 then (if j < 380 then (if j = 379 then 0x54cc33d5bbffe1a22aa21abb372f302b618 else 0) else (if j < 381 then (if j = 380 then 0x52cc63dddfffe1a23a781afb36fb3d2fa07 else 0) else (if j = 381 then 0x584b6439f6ffe3c0a68c19fd76d71134609 else 0))) else (if j < 389 then (if j < 383 then (if j = 382 then 0x5d493385fdffde41c2c31a3fa6fefc25a28 else 0) else (if j = 383 then 0x574b43f217ffe1a1766e1c7ce6c327331fc else 0)) else (if j < 390 then (if j = 389 then 0x4fce7369a8ffe0438693217707736e285fc else 0) else (if j = 390 then 0x510cc351bfffdfe3a281223867577627de7 else 0)))) else (if j < 394 then (if j < 392 then (if j = 391 then 0x528d638decffe311ea801f79671b53301f1 else 0) else (if j < 393 then (if j = 392 then 0x510e72e5beffe26332942735f793882a1cf else 0) else (if j = 393 then 0x4f8e43d5c4ffe4f2625a2236b7638c321bf else 0))) else (if j < 396 then (if j < 395 then (if j = 394 then 0x56caa399a5ffe092beb31c7bb76f4424200 else 0) else (if j = 395 then 0x578c3389b8ffe261f2bb20ba077346289f7 else 0)) else (if j < 397 then (if j = 396 then 0x56cb42f1e7ffdd7342b1207b3743412260f else 0) else (if j = 397 then 0x4ec9538625ffe2d1ba5815bdb6e38226dd8 else 0))))) else (if j < 643 then (if j < 639 then (if j < 637 then (if j = 636 then 0x502ded428c62830a5df167f0b00637842ee else 0) else (if j < 638 then (if j = 637 then 0x4d2b0c928e730019f224602f3092437df10 else 0) else (if j = 638 then 0x5e312e1e8c5088fb91577f6e3005fb95eab else 0))) else (if j < 641 then (if j < 640 then (if j = 639 then 0x55afedbaa04f881acd9c6f7020061d8c2d0 else 0) else (if j = 640 then 0x4e6cfd46af66c01ae9cc662eb0263583f0c else 0)) else (if j < 642 then (if j = 641 then 0x47aaac5a976f40198a4d57b0306a527a72a else 0) else (if j = 642 then 0x4a29ebfa95734019725e5aaf30da547871a else 0)))) else (if j < 707 then (if j < 644 then (if j = 643 then 0x4aa79b628f7d40191278576d716a5476b29 else 0) else (if j < 645 then (if j = 644 then 0x4c66bb0a9780c018da87582ca1e6557431e else 0) else (if j = 645 then 0x532eed66a15cc32addca6faf60062e85ee3 else 0))) else (if j < 709 then (if j < 708 then (if j = 707 then 0x4d6a8c566973c019c65a60efa0924c816f1 else 0) else (if j = 708 then 0x50252a9e7d84c018f2a15cab42425279afc else 0)) else (if j < 710 then (if j = 709 then 0x4b272b166b7e4018f2ae58edf166597a70b else 0) else (if j = 710 then 0x4323c812b68a801657974aae71e2666b752 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 201 then (if j < 146 then (if j < 127 then (if j < 118 then (if j < 116 then (if j = 115 then 0x803ff57f5242ddc7f2532777f172ab9c64c else 0) else (if j < 117 then (if j = 116 then 0x803ff60b85325e7682932a3741dea399e45 else 0) else (if j = 117 then 0x803ff41f493e1cc8da9f2e3731baa09ae3a else 0))) else (if j < 119 then (if j = 118 then 0x803ff54f511f5e681adb2ef6c23a9b99a2a else 0) else (if j < 120 then (if j = 119 then 0x803ff42782392287d2603275a1ea9199e4a else 0) else (if j = 120 then 0x803ff5a39739e2b7f9dc2af6419a9e9be5e else 0)))) else (if j < 142 then (if j < 139 then (if j = 127 then 0x803ff42b651ae7d8d26035f49256869b637 else 0) else (if j < 140 then (if j = 139 then 0x800017b245865b0945b47b6746b248755d4 else 0) else (if j = 140 then 0x80001846758bd948f5787d6796ca2d73de1 else 0))) else (if j < 143 then (if j = 142 then 0x8000171e5d9a554796367628d9e5655fa44 else 0) else (if j < 144 then (if j = 143 then 0x80001646448ed588d2677468fa25515ce54 else 0) else (if j = 144 then 0x800018926085568879e17e68570632685ec else 0))))) else (if j < 162 then (if j < 151 then (if j < 147 then (if j = 146 then 0x8000181e6194581805c57e2857222c6c5db else 0) else (if j < 148 then (if j = 147 then 0x800017e2168e1c78a9c97ea6d6de4d751bd else 0) else (if j = 148 then 0x800017d23f8edcc801c57ee7c6e237745c5 else 0))) else (if j < 157 then (if j = 151 then 0x8000177e279395983646786829f5685d245 else 0) else (if j < 158 then (if j = 157 then 0x8000161a4c44e1987ee84e69b48270ac5e9 else 0) else (if j = 158 then 0x80001506505763d922924f29844a7fa8df5 else 0)))) else (if j < 197 then (if j < 163 then (if j = 162 then 0x8000155e6956e2786aaa4ee9e45271a91fa else 0) else (if j < 196 then (if j = 163 then 0x800015b22b5823981acf53e8d4726ba91f5 else 0) else (if j = 196 then 0x8000168a899e9148ba1074293a45575fe3a else 0))) else (if j < 199 then (if j = 197 then 0x8000159a55a218e866107268ca354b65245 else 0) else (if j < 200 then (if j = 199 then 0x800014ea5494d70a022e71e92a7d386264b else 0) else (if j = 200 then 0x800015f216955ab8ea3674a82a214d62a4f else 0)))))) else (if j < 523 then (if j < 251 then (if j < 221 then (if j < 204 then (if j = 201 then 0x800016ae7f8592997a397629da09565d240 else 0) else (if j < 205 then (if j = 204 then 0x800015f62a83550a5e6c74e8aa65465b655 else 0) else (if j = 205 then 0x8000178676901168b22478a929f5685c638 else 0))) else (if j < 222 then (if j = 221 then 0x80001932b956219875676fa184a239b95de else 0) else (if j < 227 then (if j = 222 then 0x8000198acc45e418d53f6d21d47e42bd1d3 else 0) else (if j = 227 then 0x80001b5ed05cd908a1297ca0d47e29bd1c0 else 0)))) else (if j < 292 then (if j < 259 then (if j = 251 then 0x80001763413c9df73e40762683be27a221c else 0) else (if j < 264 then (if j = 259 then 0x80001c0e5035a0f57e5f67e9547a2d9b60f else 0) else (if j = 264 then 0x80001bfe5f375fb4f2846f29243a219e604 else 0))) else (if j < 520 then (if j = 292 then 0x803ffca9918be1aa007e20a598d22265b37 else 0) else (if j < 522 then (if j = 520 then 0x8031a3b3ff83d9e9611c85f06841d168d69 else 0) else (if j = 522 then 0x80333467ff845c3904df86719871bd6855f else 0))))) else (if j < 588 then (if j < 526 then (if j < 524 then (if j = 523 then 0x8034039fff80dc49011c86b30879c067546 else 0) else (if j < 525 then (if j = 524 then 0x8034938bff8fdd8864f88672d84db868157 else 0) else (if j = 525 then 0x803373a3ff86d9b8f92f87320869cd67949 else 0))) else (if j < 569 then (if j = 526 then 0x8036c457ff8a5e7818df86b45889ae69935 else 0) else (if j < 574 then (if j = 569 then 0x80001603069b96d8b96b3add88b5e98aef1 else 0) else (if j = 574 then 0x800015df07a01b47b55b3bde28f1e883af3 else 0)))) else (if j < 678 then (if j < 600 then (if j = 588 then 0x800016f23b5570edac3686e4954b088b115 else 0) else (if j < 605 then (if j = 600 then 0x80362373ff93ddb7e50b8734686db266142 else 0) else (if j = 605 then 0x8039b3abff9621c69504853878b19265d15 else 0))) else (if j < 682 then (if j = 678 then 0x8038782325005efdc571811726516cfa9a9 else 0) else (if j < 685 then (if j = 682 then 0x803922e30555d7bef1ab7a173601a9ffd83 else 0) else (if j = 685 then 0x8038c42ec15017aec1c279573609a0ffd8c else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 89 oHint uHint (89+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 89 oHint uHint (89+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 89 oHint uHint (89+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 89 oHint uHint (89+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 89 oHint uHint (89+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 89 oHint uHint (89+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 89 oHint uHint (89+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 89 oHint uHint (89+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 89 oHint uHint (89+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 89 oHint uHint (89+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 89 oHint uHint (89+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 89 oHint uHint (89+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 89 oHint uHint (89+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 89 oHint uHint (89+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 89 oHint uHint (89+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 89 oHint uHint (89+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 89 oHint uHint (89+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 89 oHint uHint (89+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 89 oHint uHint (89+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 89 oHint uHint (89+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 89 oHint uHint (89+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 89 oHint uHint (89+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 89 oHint uHint (89+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 89 oHint uHint (89+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 89 oHint uHint (89+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 89 oHint uHint (89+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 89 oHint uHint (89+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 89 oHint uHint (89+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 89 oHint uHint (89+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 89 oHint uHint (89+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 89 oHint uHint (89+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 89 oHint uHint (89+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 89 oHint uHint (89+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 89 oHint uHint (89+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 89 oHint uHint (89+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 89 oHint uHint (89+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 89 oHint uHint (89+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 89 oHint uHint (89+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 89 oHint uHint (89+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 89 oHint uHint (89+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 89 oHint uHint (89+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 89 oHint uHint (89+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 89 oHint uHint (89+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 89 oHint uHint (89+k)) 688 6 := by
  decide +kernel


theorem checked : Rows 89 90 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 pass192) (append_segment pass208 (append_segment pass224 pass240))) (append_segment (append_segment pass256 (append_segment pass272 pass288)) (append_segment pass304 (append_segment pass320 pass336))))) (append_segment (append_segment (append_segment (append_segment pass352 pass368) (append_segment pass384 (append_segment pass400 pass416))) (append_segment (append_segment pass432 (append_segment pass448 pass464)) (append_segment pass480 (append_segment pass496 pass512)))) (append_segment (append_segment (append_segment pass528 pass544) (append_segment pass560 (append_segment pass576 pass592))) (append_segment (append_segment pass608 (append_segment pass624 pass640)) (append_segment pass656 (append_segment pass672 pass688))))))

end Row089

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
