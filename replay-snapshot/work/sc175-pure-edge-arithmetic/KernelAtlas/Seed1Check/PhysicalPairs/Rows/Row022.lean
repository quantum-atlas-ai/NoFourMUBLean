import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row022

private def oHint (j : Nat) : Nat := (if j < 425 then (if j < 237 then (if j < 233 then (if j < 231 then (if j < 230 then (if j = 229 then 0x28df842283853ff311a11c211d65d42ff83 else 0) else (if j = 230 then 0x23a242fe9686bff359bf1f230c4dba297d2 else 0)) else (if j < 232 then (if j = 231 then 0x28e053369b89fff3659c1ea30ca5cb2b7a2 else 0) else (if j = 232 then 0x255fd346c8897ff2d99115e0ecdde52ffae else 0))) else (if j < 235 then (if j < 234 then (if j = 233 then 0x2360a32e7889bff33dcd21601cf9be2dfb8 else 0) else (if j = 234 then 0x2ade62be5395bff3a5c028e0ad51bd2b388 else 0)) else (if j < 236 then (if j = 235 then 0x251f630e9491bff315a21d1ded6ddd317a2 else 0) else (if j = 236 then 0x299e41e2429e7ff3e9d52f5e3d65b92c392 else 0)))) else (if j < 241 then (if j < 239 then (if j < 238 then (if j = 237 then 0x2d1ce322649a3ff3519b245dae0dde30f61 else 0) else (if j = 238 then 0x89bf27649927d911eb505a00f89b6127ff else 0)) else (if j < 240 then (if j = 239 then 0x23220182808e7ff3c1f82a622bcd9f28bf3 else 0) else (if j = 240 then 0x2262d15ab28ebfe3a5d724234b85ad283ff else 0))) else (if j < 423 then (if j < 265 then (if j = 241 then 0x21e191b66872787442cb2723db61982cbff else 0) else (if j = 265 then 0x21e160068f93be145e2b22e21be5b32bbee else 0)) else (if j < 424 then (if j = 423 then 0x45e34866bf00608a868c7073f908685e6cc else 0) else (if j = 424 then 0x48e29896b40060cabe777571a8fc6e636c7 else 0))))) else (if j < 433 then (if j < 429 then (if j < 427 then (if j < 426 then (if j = 425 then 0x47e3586aa400611a929c6ff45904775f6b7 else 0) else (if j = 426 then 0x3fe118e679005deb8a9c71f3d8ec42626e6 else 0)) else (if j < 428 then (if j = 427 then 0x3c6148ea6d005cfbcaa5713548f02b5eef5 else 0) else (if j = 428 then 0x40dfc94a7d005cdbba81793178f43664eef else 0))) else (if j < 431 then (if j < 430 then (if j = 429 then 0x456178de78005f9b46967332b8e862646cb else 0) else (if j = 430 then 0x4161a8f668005e9b8e9d72b448e84761ada else 0)) else (if j < 432 then (if j = 431 then 0x3bdf098243005bdc8e897ab268c00d68302 else 0) else (if j = 432 then 0x399f196623005bbc62c1717588bc1c652f4 else 0)))) else (if j < 437 then (if j < 435 then (if j < 434 then (if j = 433 then 0x439d09fa31005c1c368e7df028b4396e2d9 else 0) else (if j = 434 then 0x3d9d59ea12005abc8ab479b368b81d67eec else 0)) else (if j < 436 then (if j = 435 then 0x3b1c5a41de005a9d16b37c335878026d6f5 else 0) else (if j = 436 then 0x3a9c89da140a180d06977fb138a4016af0e else 0))) else (if j < 439 then (if j < 438 then (if j = 437 then 0x381c79bdfe0e577d16ad7ab2587c016d310 else 0) else (if j = 438 then 0x3ada6a25ad1995dd76b68171982c0171308 else 0)) else (if j < 440 then (if j = 439 then 0x3fd97a89d40e179d668a896ec8480176ef5 else 0) else (if j = 440 then 0x4356a8c9ff3696ac1e8d92ebf7dc01876d9 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 378 then (if j < 227 then (if j < 119 then (if j < 116 then (if j = 78 then 0x8000157dcf77258932555d6037b6668f5f6 else 0) else (if j = 116 then 0x800018d97084d54902b0b698c9c1068061e else 0)) else (if j < 133 then (if j = 119 then 0x800017c1938116e9f28bb357c9a91785e17 else 0) else (if j < 221 then (if j = 133 then 0x8000189d4a60e635e333822ad7ca1e545d9 else 0) else (if j = 221 then 0x803ff742a48cce14276591a16a98334f78c else 0)))) else (if j < 326 then (if j < 313 then (if j = 227 then 0x803ffa16ec98030442e2951faa60645136d else 0) else (if j < 314 then (if j = 313 then 0x800015c2a78a8ddfece98d1ca9351d732c8 else 0) else (if j = 314 then 0x800016dea07fcb1d59a291ddc944fc742bf else 0))) else (if j < 363 then (if j = 326 then 0x800017aa527b102872b999a03928e778e88 else 0) else (if j < 366 then (if j = 363 then 0x80001696146a2438de1f641ac8e9b78f299 else 0) else (if j = 366 then 0x8000184dd266e069262c685ba929a08ee83 else 0))))) else (if j < 526 then (if j < 421 then (if j < 418 then (if j = 378 then 0x80001709de63a538865a685d186dc28ae8a else 0) else (if j = 418 then 0x800185ce9a79401d76b19861386ce67b2a4 else 0)) else (if j < 522 then (if j = 421 then 0x80001852417fc4591721a4e25884d27aa72 else 0) else (if j < 525 then (if j = 522 then 0x800017fed48b15265a179f9d09f51161a9c else 0) else (if j = 525 then 0x8000183edb8cd155d255a1dcba2cfb5d2b3 else 0)))) else (if j < 719 then (if j < 600 then (if j = 526 then 0x80001932aa8ed4b4ba50a29d5a4cec5deaa else 0) else (if j < 714 then (if j = 600 then 0x800018fa809913e4c6669e1d3a84eb5c6b7 else 0) else (if j = 714 then 0x80051ffc2d8d9d46ea1d7d904b9d5697e60 else 0))) else (if j < 723 then (if j = 719 then 0x80001b00b4cfd417d221828f3ca93f92e48 else 0) else (if j < 765 then (if j = 723 then 0x8002bdd001bd1b372e25818fdc214295257 else 0) else (if j = 765 then 0x80068d36c9006698496e79e7451652985b1 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 22 oHint uHint (22+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 22 oHint uHint (22+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 22 oHint uHint (22+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 22 oHint uHint (22+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 22 oHint uHint (22+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 22 oHint uHint (22+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 22 oHint uHint (22+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 22 oHint uHint (22+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 22 oHint uHint (22+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 22 oHint uHint (22+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 22 oHint uHint (22+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 22 oHint uHint (22+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 22 oHint uHint (22+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 22 oHint uHint (22+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 22 oHint uHint (22+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 22 oHint uHint (22+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 22 oHint uHint (22+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 22 oHint uHint (22+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 22 oHint uHint (22+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 22 oHint uHint (22+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 22 oHint uHint (22+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 22 oHint uHint (22+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 22 oHint uHint (22+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 22 oHint uHint (22+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 22 oHint uHint (22+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 22 oHint uHint (22+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 22 oHint uHint (22+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 22 oHint uHint (22+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 22 oHint uHint (22+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 22 oHint uHint (22+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 22 oHint uHint (22+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 22 oHint uHint (22+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 22 oHint uHint (22+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 22 oHint uHint (22+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 22 oHint uHint (22+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 22 oHint uHint (22+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 22 oHint uHint (22+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 22 oHint uHint (22+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 22 oHint uHint (22+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 22 oHint uHint (22+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 22 oHint uHint (22+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 22 oHint uHint (22+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 22 oHint uHint (22+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 22 oHint uHint (22+k)) 688 16 := by
  decide +kernel


private theorem pass704 :
    segment (fun k => checkPair 22 oHint uHint (22+k)) 704 16 := by
  decide +kernel


private theorem pass720 :
    segment (fun k => checkPair 22 oHint uHint (22+k)) 720 16 := by
  decide +kernel


private theorem pass736 :
    segment (fun k => checkPair 22 oHint uHint (22+k)) 736 16 := by
  decide +kernel


private theorem pass752 :
    segment (fun k => checkPair 22 oHint uHint (22+k)) 752 9 := by
  decide +kernel


theorem checked : Rows 22 23 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment pass144 (append_segment pass160 pass176)))) (append_segment (append_segment (append_segment pass192 (append_segment pass208 pass224)) (append_segment pass240 (append_segment pass256 pass272))) (append_segment (append_segment pass288 (append_segment pass304 pass320)) (append_segment pass336 (append_segment pass352 pass368))))) (append_segment (append_segment (append_segment (append_segment pass384 (append_segment pass400 pass416)) (append_segment pass432 (append_segment pass448 pass464))) (append_segment (append_segment pass480 (append_segment pass496 pass512)) (append_segment pass528 (append_segment pass544 pass560)))) (append_segment (append_segment (append_segment pass576 (append_segment pass592 pass608)) (append_segment pass624 (append_segment pass640 pass656))) (append_segment (append_segment pass672 (append_segment pass688 pass704)) (append_segment pass720 (append_segment pass736 pass752))))))

end Row022

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
