import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row158

private def oHint (j : Nat) : Nat := (if j < 326 then (if j < 201 then (if j < 198 then (if j < 197 then (if j = 196 then 0x481dcb3482649e1bc66ba4204aaa18ab001 else 0) else (if j = 197 then 0x495dea647264a17b8e86a2616a6615ad001 else 0)) else (if j < 199 then (if j = 198 then 0x499bfb0c9364a09ae2769ea05abe26ab401 else 0) else (if j < 200 then (if j = 199 then 0x4c5c1a84686823bac28a9a20aabe33ab001 else 0) else (if j = 200 then 0x4b5c9a384d62e35b969da0e16a6620ab401 else 0)))) else (if j < 205 then (if j < 204 then (if j = 201 then 0x4b9b1b38885e61cabe879b5f5aee3da9c01 else 0) else (if j = 204 then 0x4cdbead84860e30b62979c603ac234aa401 else 0)) else (if j < 206 then (if j = 205 then 0x495bdb5c7f601e9bb276a2dfaace27a8c01 else 0) else (if j < 325 then (if j = 206 then 0x4a9c3abc606ae0db9a70a2e10a8e1ca9c01 else 0) else (if j = 325 then 0x8fb5184b6a2822169a2a30b1a34661ffce3 else 0))))) else (if j < 767 then (if j < 416 then (if j < 331 then (if j = 326 then 0x8cf398976d2d62459a3e34f0631e6bffce4 else 0) else (if j = 331 then 0x88f3383754319ea71e35356f23565bffcfb else 0)) else (if j < 417 then (if j = 416 then 0x8f7537bb7e2b1f56ce4e356f52e679ffcf5 else 0) else (if j < 766 then (if j = 417 then 0x8fb59727783999579670383032ba5bffd07 else 0) else (if j = 766 then 0xb46bf0a68f67e95942cf5f64ad9aa400633 else 0)))) else (if j < 780 then (if j < 778 then (if j = 767 then 0xb56c007e8a67a90996cc5f66dd5e9d00626 else 0) else (if j < 779 then (if j = 778 then 0xb26d802e967369d93ab05de41dfac00060f else 0) else (if j = 779 then 0xb4ac10928c68a81916f260a77d5e8400632 else 0))) else (if j < 781 then (if j = 780 then 0xb0ecf0068779a9593eb65fa62db2aa03a01 else 0) else (if j < 782 then (if j = 781 then 0xb2ece0fa996b287926b55aa5ddd6a500624 else 0) else (if j = 782 then 0xb3ec50b68b6f277946cd5c689d9a8d00618 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 463 then (if j < 303 then (if j < 293 then (if j < 282 then (if j < 279 then (if j < 278 then (if j = 277 then 0x800017097093d4b64b9a85cdf9126a3e369 else 0) else (if j = 278 then 0x800015ed4595da959fd1820b692281357a8 else 0)) else (if j < 280 then (if j = 279 then 0x80001669669a1f850b58828d3946763b373 else 0) else (if j = 280 then 0x800016716a9c5b55b762844db94a703c367 else 0))) else (if j < 284 then (if j < 283 then (if j = 282 then 0x800016a964931ee4d77b81cca922783bb83 else 0) else (if j = 283 then 0x80001765918c1e74e34085ce990e6b40f50 else 0)) else (if j < 291 then (if j = 284 then 0x800016d170982564caf1830ec946743e34b else 0) else (if j = 291 then 0x800017b96a8ea1a53b01864fa91e6840f3b else 0)))) else (if j < 297 then (if j < 295 then (if j < 294 then (if j = 293 then 0x80001a122a93a30461bb98e3075a3d661bd else 0) else (if j = 294 then 0x80001a965a99e9a2456c9ca3f71238625c0 else 0)) else (if j < 296 then (if j = 295 then 0x80001a3e3f9aef72d9149de2c6c23e61dde else 0) else (if j = 296 then 0x80001a2a69a3f3816ce49d23c68a3e621dc else 0))) else (if j < 299 then (if j < 298 then (if j = 297 then 0x80001a067aa6b0429cb99ba3d70e3a5fdcf else 0) else (if j = 298 then 0x800019aa519f2764314497a3475e3e639c5 else 0)) else (if j < 301 then (if j = 299 then 0x800019ea5d971f14d9a5976437963d649ab else 0) else (if j = 301 then 0x800019c24a95a8a36d889723c7063e671c7 else 0))))) else (if j < 401 then (if j < 332 then (if j < 309 then (if j < 304 then (if j = 303 then 0x80001a3e488a6703bd9e9a23c70a3c655c2 else 0) else (if j = 304 then 0x80001a168597eb5359079b24d70e39611be else 0)) else (if j < 313 then (if j = 309 then 0x800016757894db357b81854d3926753a375 else 0) else (if j = 313 then 0x800904fa558e232ffc0d7a5678b64867aa7 else 0))) else (if j < 399 then (if j < 398 then (if j = 332 then 0x80001a0a639326d4a5349b23e74a3b615be else 0) else (if j = 398 then 0x80001982c46766c5f94b9ad1a72e724db0a else 0)) else (if j < 400 then (if j = 399 then 0x800019b722512a15a5189c90e7267549320 else 0) else (if j = 400 then 0x800018e3414f6ee4e11b998fd7568946b26 else 0)))) else (if j < 459 then (if j < 415 then (if j < 402 then (if j = 401 then 0x800019df3c3c6bb668fe9d91770e7346f24 else 0) else (if j = 402 then 0x80001872d9632a05d96198514766744b313 else 0)) else (if j < 458 then (if j = 415 then 0x803ffc496d8be0750e12c91ca62a1478193 else 0) else (if j = 458 then 0x80001a159248a6277e889bd1e5ba3196280 else 0))) else (if j < 461 then (if j < 460 then (if j = 459 then 0x800018a1d05c20c766b39593a5d6109c679 else 0) else (if j = 460 then 0x800017b5c3605f07c6ef949335be009da92 else 0)) else (if j < 462 then (if j = 461 then 0x800018e59a61a157aea8979395b21399685 else 0) else (if j = 462 then 0x80001901cb4862a6c6fb9911959e179c295 else 0)))))) else (if j < 501 then (if j < 491 then (if j < 478 then (if j < 465 then (if j < 464 then (if j = 463 then 0x80001855c95d1de70f0c9693357dfea0e91 else 0) else (if j = 464 then 0x800018c5ad5023979ac597d205d21d98291 else 0)) else (if j < 477 then (if j = 465 then 0x80001885a853e0973f1198519586099beaa else 0) else (if j = 477 then 0x80001a5aaa57e4c6c15e9c9297166d4d303 else 0))) else (if j < 483 then (if j < 480 then (if j = 478 then 0x80001956d2576a25597a9890e7727e49f12 else 0) else (if j = 480 then 0x80001932d6592a469d299a51b722784b711 else 0)) else (if j < 489 then (if j = 483 then 0x80001936e0452a6661799911e7667248712 else 0) else (if j = 489 then 0x803ff8e5d9dae0983c789d51540a7d57b9e else 0)))) else (if j < 497 then (if j < 494 then (if j < 492 then (if j = 491 then 0x803ff78e1dcf2647888797d0e42a7b5e39a else 0) else (if j = 492 then 0x803ff86e35bee366a4e19950446a8e55f9a else 0)) else (if j < 495 then (if j = 494 then 0x803ff745d2d4e40754ff9a11c3ee7f63779 else 0) else (if j = 495 then 0x803ff67200dd26c6e8d39dd0540a925e37b else 0))) else (if j < 499 then (if j < 498 then (if j = 497 then 0x803ff7524abd684658dd9e4e3496a452396 else 0) else (if j = 498 then 0x803ff7cd92c726f908b89f106432745bf92 else 0)) else (if j < 500 then (if j = 499 then 0x803ff7856adae408b0eaa450a3fe875b378 else 0) else (if j = 500 then 0x803ff629ebc4ea075d0798d0942a7b65f7a else 0))))) else (if j < 630 then (if j < 532 then (if j < 508 then (if j < 502 then (if j = 501 then 0x803ff6a5cdc7e9d818d1a3ce645a945678b else 0) else (if j = 502 then 0x803ff731d1bf26f7193ba0cf645e9959375 else 0)) else (if j < 509 then (if j = 508 then 0x8000190dad53dfb7dad2989265a60f9da89 else 0) else (if j = 509 then 0x8000193d7e4823282ad89a90d5ae1b986a2 else 0))) else (if j < 551 then (if j < 548 then (if j = 532 then 0x8000146a58a72b28f10349a28a5e8298d39 else 0) else (if j = 548 then 0x8000186160a4a7b709b659e08a2a599794f else 0)) else (if j < 553 then (if j = 551 then 0x8000177dfb9fa3a8914950a1ea56509b14f else 0) else (if j = 553 then 0x800019614ba1e2b7b1bd5a610a36459954e else 0)))) else (if j < 658 then (if j < 632 then (if j < 631 then (if j = 630 then 0x803ff6224f8be82153226ad4b9fea618392 else 0) else (if j = 631 then 0x803ff88a295bb113aa4d5fd6ca5aa91df6b else 0)) else (if j < 644 then (if j = 632 then 0x803ff20677a9dd053b347a92b9d28b03fe5 else 0) else (if j = 644 then 0x800018ae47a194b546706b638951828163c else 0))) else (if j < 708 then (if j < 707 then (if j = 658 then 0x8005337da2a51f8ffcf44461a77235ee10c else 0) else (if j = 707 then 0x800017c66c9b59f4da626ce4993d7681a36 else 0)) else (if j < 742 then (if j = 708 then 0x8000180645ad516586926364199d8986624 else 0) else (if j = 742 then 0x800016e23a991b967e535a28f995ad849e7 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 158 oHint uHint (158+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 158 oHint uHint (158+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 158 oHint uHint (158+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 158 oHint uHint (158+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 158 oHint uHint (158+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 158 oHint uHint (158+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 158 oHint uHint (158+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 158 oHint uHint (158+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 158 oHint uHint (158+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 158 oHint uHint (158+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 158 oHint uHint (158+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 158 oHint uHint (158+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 158 oHint uHint (158+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 158 oHint uHint (158+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 158 oHint uHint (158+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 158 oHint uHint (158+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 158 oHint uHint (158+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 158 oHint uHint (158+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 158 oHint uHint (158+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 158 oHint uHint (158+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 158 oHint uHint (158+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 158 oHint uHint (158+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 158 oHint uHint (158+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 158 oHint uHint (158+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 158 oHint uHint (158+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 158 oHint uHint (158+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 158 oHint uHint (158+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 158 oHint uHint (158+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 158 oHint uHint (158+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 158 oHint uHint (158+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 158 oHint uHint (158+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 158 oHint uHint (158+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 158 oHint uHint (158+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 158 oHint uHint (158+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 158 oHint uHint (158+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 158 oHint uHint (158+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 158 oHint uHint (158+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 158 oHint uHint (158+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 158 oHint uHint (158+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 158 oHint uHint (158+k)) 624 1 := by
  decide +kernel


theorem checked : Rows 158 159 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 pass256) (append_segment pass272 (append_segment pass288 pass304))))) (append_segment (append_segment (append_segment (append_segment pass320 pass336) (append_segment pass352 (append_segment pass368 pass384))) (append_segment (append_segment pass400 pass416) (append_segment pass432 (append_segment pass448 pass464)))) (append_segment (append_segment (append_segment pass480 pass496) (append_segment pass512 (append_segment pass528 pass544))) (append_segment (append_segment pass560 pass576) (append_segment pass592 (append_segment pass608 pass624))))))

end Row158

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
