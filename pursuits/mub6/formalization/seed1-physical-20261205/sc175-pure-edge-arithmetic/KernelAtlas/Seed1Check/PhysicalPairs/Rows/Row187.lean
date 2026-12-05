import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row187

private def oHint (j : Nat) : Nat := (if j < 447 then (if j < 428 then (if j < 425 then (if j < 424 then (if j = 423 then 0xc2074b1fff6dad603c9499e205cbf623179 else 0) else (if j = 424 then 0xc0481a8bf46ded600cd094e305cbff26169 else 0)) else (if j < 426 then (if j = 425 then 0xc349eaf7fb676c512092949f3677ff20991 else 0) else (if j < 427 then (if j = 426 then 0xc54aba9bff61ede118a68f2595e3e824171 else 0) else (if j = 427 then 0xc70b1abfff66af605ca38da2460fff2a570 else 0)))) else (if j < 443 then (if j < 430 then (if j = 428 then 0xc1cafa63d0702e8004e692a4c5cbcf32954 else 0) else (if j = 430 then 0xc54c9a6ff6636e00f0bc8aa14667ff2917c else 0)) else (if j < 444 then (if j = 443 then 0xc794dffe286d67a5943a8157c8fbd2728a9 else 0) else (if j < 445 then (if j = 444 then 0xc4942ffe496fa735282d84d9588bb570cc4 else 0) else (if j = 445 then 0xc5d4dffe3b6d2565106986d8c8d3ae754a8 else 0))))) else (if j < 678 then (if j < 672 then (if j < 456 then (if j = 447 then 0xc815effe396ba7759c2e80d8c90fbc6fcb8 else 0) else (if j = 456 then 0xc715dffe466825751c6c8c1a08ab9c6e8b6 else 0)) else (if j < 673 then (if j = 672 then 0x51772ffd372e97acf162ea11f40da6d912a else 0) else (if j < 675 then (if j = 673 then 0x4cb55f3d1c3cd6dd3d6fffd2e32d86c815e else 0) else (if j = 675 then 0x48363ffd1838177d0d58f193734d7dd894d else 0)))) else (if j < 684 then (if j < 679 then (if j = 678 then 0x4cb3cff0df36995d097effd662d982c2156 else 0) else (if j = 679 then 0x4c746ffd082e199cf575f05613558dce140 else 0)) else (if j < 714 then (if j = 684 then 0x55300ffcec2bdd5c1195e41a33b5a1b8558 else 0) else (if j < 716 then (if j = 714 then 0x566dcffcf6285f8b9d94dd1b63dda4b216b else 0) else (if j = 716 then 0x45f27ffd18221b8d3564ef18a2c599cbd3c else 0))))))

private def uHint (j : Nat) : Nat := (if j < 496 then (if j < 361 then (if j < 316 then (if j < 223 then (if j < 192 then (if j < 190 then (if j = 189 then 0x803ff5f32162942a99f1be0d3762085d2de else 0) else (if j < 191 then (if j = 190 then 0x803ff5c7657e52d93db2bbcc36fa2060ee8 else 0) else (if j = 191 then 0x803ff4b30270188aa1e4be4fa6c5fc5fade else 0))) else (if j < 193 then (if j = 192 then 0x803ff5f7277b5489a9bbc54b875200642ca else 0) else (if j < 194 then (if j = 193 then 0x803ff48f378414f9d5d1c80fd64dfe61ec7 else 0) else (if j = 194 then 0x803ff5b74473163a558cc24d26d1fd63ae2 else 0)))) else (if j < 265 then (if j < 238 then (if j = 223 then 0x8000191e1d41261a799c7e5c474e619e997 else 0) else (if j < 241 then (if j = 238 then 0x800019a2e072d7174da866a68b558b8f562 else 0) else (if j = 241 then 0x800018229d611d88d9c77164caa9a292d5c else 0))) else (if j < 313 then (if j < 270 then (if j = 265 then 0x8000161eee77a408e9326e241b299b95951 else 0) else (if j = 270 then 0x803ff6f5b569ad5a298b3d9df50af2b7e1b else 0)) else (if j < 314 then (if j = 313 then 0x8004f63e907f72fad0014d9a6c4a349498a else 0) else (if j = 314 then 0x8000166e698574c83c8844d95d16379458d else 0))))) else (if j < 324 then (if j < 321 then (if j < 317 then (if j = 316 then 0x800016ea2889f506191946173d524491d99 else 0) else (if j < 320 then (if j = 317 then 0x800016ba2b8f7205596e4217bd9e2b931a5 else 0) else (if j = 320 then 0x800016a2288e2f7491d84058ad8230915a6 else 0))) else (if j < 322 then (if j = 321 then 0x800016fa008fb0f439de4096ddaa408fdaf else 0) else (if j < 323 then (if j = 322 then 0x800016aa0596acd386433c577df623919ba else 0) else (if j = 323 then 0x8000172e0d8dace509db42d75d6e2b91db9 else 0)))) else (if j < 327 then (if j < 325 then (if j = 324 then 0x8000165a0f96a88486543d17ddea12945b9 else 0) else (if j < 326 then (if j = 325 then 0x800016f21a9365b3da893b584db21e91dc4 else 0) else (if j = 326 then 0x800016da09986883029536175e1a27901cd else 0))) else (if j < 331 then (if j < 328 then (if j = 327 then 0x80001651f79ce3939ae135579e420893dd2 else 0) else (if j = 328 then 0x800016b60d98605476c038d79df20b94dd0 else 0)) else (if j < 360 then (if j = 331 then 0x80001705fb93e3641ab738578dd217929d9 else 0) else (if j = 360 then 0x80001611a68d1e29aa564852499a609f679 else 0)))))) else (if j < 378 then (if j < 367 then (if j < 364 then (if j < 362 then (if j = 361 then 0x800016c16f8c9d09a6764392e98e5aa1a82 else 0) else (if j < 363 then (if j = 362 then 0x800015f95892e1797a6b49d1f94261a1685 else 0) else (if j = 363 then 0x800015058590a239d65f4a50b96265a2a85 else 0))) else (if j < 365 then (if j = 364 then 0x800016a136926169167f4a92c91a5c9ee8f else 0) else (if j < 366 then (if j = 365 then 0x80001619698da1693e774a91a946609f290 else 0) else (if j = 366 then 0x800015fd788c1ee9f2704311d9965ea5a7f else 0)))) else (if j < 370 then (if j < 368 then (if j = 367 then 0x800016ad528be1692a764a12c91661a0a85 else 0) else (if j < 369 then (if j = 368 then 0x80001591568d6129e687435089825ea5e95 else 0) else (if j = 369 then 0x800016852a8b21796e994491b93e5ca3a9b else 0))) else (if j < 376 then (if j < 371 then (if j = 370 then 0x80001698e093a48906a649d238ce5ba16a4 else 0) else (if j = 371 then 0x800015990298a5a9428c4c50e8f262a1e9d else 0)) else (if j < 377 then (if j = 376 then 0x800015b9519024793a6d4fd268b267a0287 else 0) else (if j = 377 then 0x8000166d308fa488b28550d2f88e639de92 else 0))))) else (if j < 488 then (if j < 417 then (if j < 397 then (if j = 378 then 0x80001575358fe4398a8b5054a82259a1291 else 0) else (if j < 416 then (if j = 397 then 0x803c08f1d5355adffd6f5d019d41eddcdc3 else 0) else (if j = 416 then 0x800016620c9c21d3370131d8ce260f929d3 else 0))) else (if j < 419 then (if j = 417 then 0x800016321da29ad39b3c3018be51fe959d5 else 0) else (if j < 487 then (if j = 419 then 0x80001631ed9c5ca4ff0c38995db9f7961d3 else 0) else (if j = 487 then 0x8000166612f350b6e9ca798dff418d60659 else 0)))) else (if j < 491 then (if j < 489 then (if j = 488 then 0x800016aa31dd53a69dd479502e759963654 else 0) else (if j < 490 then (if j = 489 then 0x800016e602d892479dde764f6e71986725c else 0) else (if j = 490 then 0x80001641f5e193e7c5ce78502e659066e55 else 0))) else (if j < 494 then (if j < 493 then (if j = 491 then 0x8000164e23d016d6fde377900e499368e56 else 0) else (if j = 493 then 0x8000169a06c754b7c20175d22d899c6a25e else 0)) else (if j < 495 then (if j = 494 then 0x8000162e01d3d4f71e1376cfae519167a65 else 0) else (if j = 495 then 0x800015ae15ddd626cdfa79103e6d8b6565a else 0))))))) else (if j < 662 then (if j < 563 then (if j < 533 then (if j < 520 then (if j < 499 then (if j = 496 then 0x80001621ffe45287060779100e699262663 else 0) else (if j < 510 then (if j = 499 then 0x80001621cbd553b83a157690cde19169a66 else 0) else (if j = 510 then 0x803ff6d97254198b17361a58bd01ee70b21 else 0))) else (if j < 531 then (if j = 520 then 0x8000124fce9661595ce1456e296e5c73980 else 0) else (if j < 532 then (if j = 531 then 0x800014c3bf7f2008f0dfa5cfca7e8a6c58c else 0) else (if j = 532 then 0x800014e74885e2d87522a2504a56816e99c else 0)))) else (if j < 540 then (if j < 537 then (if j = 533 then 0x800014576f7c61991d2f9d914a7e8271588 else 0) else (if j < 539 then (if j = 537 then 0x80001d4124899f957213c48d79a64c59dfe else 0) else (if j = 539 then 0x80001c7d278ae225b201b94eb9ca525b600 else 0))) else (if j < 546 then (if j < 541 then (if j = 540 then 0x80001c454d8ce1955601b84e49d2505e5ff else 0) else (if j = 541 then 0x80001b7d1585e4064e23aacfb9da555da1a else 0)) else (if j < 562 then (if j = 546 then 0x800015bf6484a19890e3a54f7a66816bda4 else 0) else (if j = 562 then 0x80001d4d7c649f65c23b655f6a8a9856de3 else 0))))) else (if j < 571 then (if j < 567 then (if j < 564 then (if j = 563 then 0x80001ba92d70e426d233681dfa8690579f5 else 0) else (if j < 565 then (if j = 564 then 0x80001bbd5660e4b66258641d6a9aa0581f5 else 0) else (if j = 565 then 0x80001bc16d7523266607645f8a52905c1e7 else 0))) else (if j < 569 then (if j = 567 then 0x80001d6dba761bb5b1ed63228a22845c5d4 else 0) else (if j < 570 then (if j = 569 then 0x80001bf5857adf8691fa6520ea3a7c5d5e2 else 0) else (if j = 570 then 0x80001b8d416ca5c63246675d3a8ea357dec else 0)))) else (if j < 574 then (if j < 572 then (if j = 571 then 0x80001b41668162e6a9ef67604a327f5d9e2 else 0) else (if j < 573 then (if j = 572 then 0x80001c355d6ba2161a43681e5a8e95575e8 else 0) else (if j = 573 then 0x80001cbd927b6005b1e96620da4a8a5bdd3 else 0))) else (if j < 660 then (if j < 659 then (if j = 574 then 0x80001c25a971e105b20d676319b28b5b5d1 else 0) else (if j = 659 then 0x803ffd46323aea969d3ef2c03ba638481ea else 0)) else (if j < 661 then (if j = 660 then 0x803e0c868a2630161134de001c4e2d519fa else 0) else (if j = 661 then 0x803ffc9a50346dd5797beac07c061f4e1ef else 0)))))) else (if j < 744 then (if j < 668 then (if j < 665 then (if j < 663 then (if j = 662 then 0x803ffd9a304f64460163fa411ada344c5e6 else 0) else (if j < 664 then (if j = 663 then 0x803fdda60e492565d595ffc1cad638471d6 else 0) else (if j = 664 then 0x803fbd265f39a9e5d15bedc01baa2b4f1f1 else 0))) else (if j < 666 then (if j = 665 then 0x803eed1e735027762102ee001b263251601 else 0) else (if j < 667 then (if j = 666 then 0x803f0d9a684ae595c139f8c01ae23e4c5f0 else 0) else (if j = 667 then 0x803f3d2ea13e2a253129ee001b462e51dfb else 0)))) else (if j < 671 then (if j < 669 then (if j = 668 then 0x803edca28b402da5e4f5eb401b8a314e9ff else 0) else (if j < 670 then (if j = 669 then 0x803ffd1e314ee7c4a1a5fbc22ad2224c9e2 else 0) else (if j = 670 then 0x803cbcea4770e0436dd9ffcc98420e4f5db else 0))) else (if j < 742 then (if j < 741 then (if j = 671 then 0x803ffc965a57297355b6fd0909760a4b1e3 else 0) else (if j = 741 then 0x803c47f98eb7b70301651705efff4b8a5d4 else 0)) else (if j < 743 then (if j = 742 then 0x803d58215fb0f773119915457fff72869c9 else 0) else (if j = 743 then 0x803af83196b7b663e52015c72fff3c889dc else 0))))) else (if j < 758 then (if j < 755 then (if j < 753 then (if j = 744 then 0x803c98796fb1b731e9bf16c61fff558a5c7 else 0) else (if j < 754 then (if j = 753 then 0x803cc745d9b8776558ab15c63fff56855e0 else 0) else (if j = 754 then 0x803c462200b6f6b568db1a853fff5a85dd6 else 0))) else (if j < 756 then (if j = 755 then 0x803ba731aeb2f645310b16c62fff66839d4 else 0) else (if j < 757 then (if j = 756 then 0x803cc659e9b23774b9151a84bfff76849c8 else 0) else (if j = 757 then 0x803a4731d6b6b5a4850a1a464fff38891dc else 0)))) else (if j < 761 then (if j < 759 then (if j = 758 then 0x803ad7e187b275d309991985dfff4a8a1cc else 0) else (if j < 760 then (if j = 759 then 0x803c4759bdb737838d3717468fff5e871c3 else 0) else (if j = 760 then 0x803e3691f5b1b816489116055fff80809d7 else 0))) else (if j < 773 then (if j < 762 then (if j = 761 then 0x803bb6ce0cb576b6048219464fff4784de3 else 0) else (if j = 762 then 0x803e75f613b7b806747814c72fff77805ca else 0)) else (if j < 774 then (if j = 773 then 0x8000163e569697ab5d7b5e986b49b8b35b2 else 0) else (if j = 774 then 0x8000157a2aa4990b957d605a5af9b4b21a9 else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 187 oHint uHint (187+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 187 oHint uHint (187+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 187 oHint uHint (187+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 187 oHint uHint (187+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 187 oHint uHint (187+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 187 oHint uHint (187+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 187 oHint uHint (187+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 187 oHint uHint (187+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 187 oHint uHint (187+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 187 oHint uHint (187+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 187 oHint uHint (187+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 187 oHint uHint (187+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 187 oHint uHint (187+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 187 oHint uHint (187+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 187 oHint uHint (187+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 187 oHint uHint (187+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 187 oHint uHint (187+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 187 oHint uHint (187+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 187 oHint uHint (187+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 187 oHint uHint (187+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 187 oHint uHint (187+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 187 oHint uHint (187+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 187 oHint uHint (187+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 187 oHint uHint (187+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 187 oHint uHint (187+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 187 oHint uHint (187+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 187 oHint uHint (187+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 187 oHint uHint (187+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 187 oHint uHint (187+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 187 oHint uHint (187+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 187 oHint uHint (187+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 187 oHint uHint (187+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 187 oHint uHint (187+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 187 oHint uHint (187+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 187 oHint uHint (187+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 187 oHint uHint (187+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 187 oHint uHint (187+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 187 oHint uHint (187+k)) 592 4 := by
  decide +kernel


theorem checked : Rows 187 188 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 (append_segment pass192 pass208))) (append_segment (append_segment pass224 pass240) (append_segment pass256 (append_segment pass272 pass288))))) (append_segment (append_segment (append_segment (append_segment pass304 pass320) (append_segment pass336 pass352)) (append_segment (append_segment pass368 pass384) (append_segment pass400 (append_segment pass416 pass432)))) (append_segment (append_segment (append_segment pass448 pass464) (append_segment pass480 (append_segment pass496 pass512))) (append_segment (append_segment pass528 pass544) (append_segment pass560 (append_segment pass576 pass592))))))

end Row187

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
