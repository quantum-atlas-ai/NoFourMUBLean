import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row173

private def oHint (j : Nat) : Nat := (if j < 678 then (if j < 445 then (if j < 428 then (if j < 425 then (if j < 424 then (if j = 423 then 0xc51288abff5e6eb208ed6b28e70f783e58d else 0) else (if j = 424 then 0xc492d82fff5daeb1dd196a6a26cf8b3d97b else 0)) else (if j < 426 then (if j = 425 then 0xc594988bff58ed62acf56426a7bf833c19f else 0) else (if j = 426 then 0xc714f873ff52af92b0f3642c46c37b3d985 else 0))) else (if j < 443 then (if j < 430 then (if j = 428 then 0xc913d877ff5af1214d1068ac267b8543965 else 0) else (if j = 430 then 0xc6565857ff53aee28d085fa8b74f8e4158d else 0)) else (if j < 444 then (if j = 443 then 0xc9dacffdf96128a5cc7a7bd989039380caa else 0) else (if j = 444 then 0xc69a3ffe1463a875646f7e5ab89b767fcc7 else 0)))) else (if j < 673 then (if j < 503 then (if j < 447 then (if j = 445 then 0xc81aaffe0c6126c54ca3805a48e773830aa else 0) else (if j = 447 then 0xc95beffe0f5ce875e86e7a9a29177f800b8 else 0)) else (if j < 672 then (if j = 503 then 0xc85adffddb5be865f0a9875938c78d7c4a7 else 0) else (if j = 672 then 0x4f723ffce34b59dbf563ec15c2b1b5cad61 else 0))) else (if j < 675 then (if j < 674 then (if j = 673 then 0x4eb05f34cf59d97bf176ffd651e5aab8192 else 0) else (if j = 674 then 0x4772afe4f84fd80c3151ffd51185b9c6178 else 0)) else (if j < 676 then (if j = 675 then 0x4870fffcc6535a0bf95df456f1f998c7d85 else 0) else (if j < 677 then (if j = 676 then 0x4cf16ffcfe431a4bd968e8985239c9ca154 else 0) else (if j = 677 then 0x4cf0dfc8ef4759abf578ffd7d171caba96d else 0)))))) else (if j < 686 then (if j < 682 then (if j < 680 then (if j < 679 then (if j = 678 then 0x512eefd49854dbeb958bffd9e175b4b018a else 0) else (if j = 679 then 0x4eaf6ffcb84a9bdbb582f319a1e9b0bc577 else 0)) else (if j < 681 then (if j = 680 then 0x516e9ffcda401c0b8194fa5b2165d0b0572 else 0) else (if j = 681 then 0x4a2ecf60e3515a7bc175ffd9911db5b4992 else 0))) else (if j < 684 then (if j < 683 then (if j = 682 then 0x46301ffce54a5a7bdd60f019718dabc7577 else 0) else (if j = 683 then 0x4530dfc10c45593c295effd910bdcbc0d6c else 0)) else (if j < 685 then (if j = 684 then 0x592c2ffcaf451f3acda4e89d922dcca8184 else 0) else (if j = 685 then 0x4b6edffcde3f1bebcd82f21b8171bebd16b else 0)))) else (if j < 715 then (if j < 713 then (if j < 687 then (if j = 686 then 0x41ee5fa8e44cdafc055cffdbc061a8bb591 else 0) else (if j = 687 then 0x41701ffd00411a5c3556f3dbd0a1bec9d61 else 0)) else (if j < 714 then (if j = 713 then 0x4eacfffcd5431d1b458cfe9d00d9c7a918c else 0) else (if j = 714 then 0x5b6a8ffcc83da14a6da1e41eb23dd3a1d91 else 0))) else (if j < 717 then (if j < 716 then (if j = 715 then 0x47ee9ffcf6355bac297eff9d803dd2b7d61 else 0) else (if j = 716 then 0x4b6cfffcd23e1d5b998af61cd115bdb517d else 0)) else (if j < 718 then (if j = 717 then 0x456cdfe4d342dd4be16affde4039afb298e else 0) else (if j < 723 then (if j = 718 then 0x506beffcf0305ecb7194f11f112dccabd7c else 0) else (if j = 723 then 0x4aebaffce1355febbd6afba05049beaad88 else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 416 then (if j < 321 then (if j < 217 then (if j < 205 then (if j < 200 then (if j < 194 then (if j = 193 then 0x803b33deec9058f9edceffd851d9ef56ab4 else 0) else (if j = 194 then 0x803b9553047d198a9575ffd6b1f1e9572cd else 0)) else (if j < 201 then (if j = 200 then 0x800019e95f6129966e6edcd9718e7165a84 else 0) else (if j < 204 then (if j = 201 then 0x800019edb85565670262d55922725c65684 else 0) else (if j = 204 then 0x80001a1962532587b28cd6da71d2676727e else 0)))) else (if j < 210 then (if j < 208 then (if j = 205 then 0x80001a718762a3f7164eda9932225668e78 else 0) else (if j = 208 then 0x80001b61fc5223958a4abf2ab1be1b50a8b else 0)) else (if j < 212 then (if j = 210 then 0x80001bee1460dfe5461fc42c81560751685 else 0) else (if j < 215 then (if j = 212 then 0x80001c41f15822759e10c72b7162134ea85 else 0) else (if j = 215 then 0x8000184e594da58a257faf25033e3f93998 else 0))))) else (if j < 226 then (if j < 222 then (if j < 220 then (if j = 217 then 0x800018261d4267ead9a0ac2573265194d8f else 0) else (if j = 220 then 0x8000186a944ca6599556b56572e64090998 else 0)) else (if j < 223 then (if j = 222 then 0x800017ba86306b5ad962b92801d65e92183 else 0) else (if j < 224 then (if j = 223 then 0x800018826d2ce82b0180b5e6c26a4e9697b else 0) else (if j = 224 then 0x8000187a4b44a35a79b5ade4b3863d9518c else 0)))) else (if j < 238 then (if j < 228 then (if j = 226 then 0x8000181ab83a277a3158bae6f2464692d84 else 0) else (if j = 228 then 0x8000184a6741275a058fb0a5931e4e9098e else 0)) else (if j < 241 then (if j = 238 then 0x80001a17127614c611c1606d7a417799d3b else 0) else (if j < 320 then (if j = 241 then 0x800017d69b545e98ddfb75aa792d9699142 else 0) else (if j = 320 then 0x8000167638862e4521e24d6789c1ed93dad else 0)))))) else (if j < 345 then (if j < 339 then (if j < 326 then (if j < 322 then (if j = 321 then 0x8000171a0387f0843df9506609b9f9919b9 else 0) else (if j = 322 then 0x800016860391eb83f25a4be719f1dd939c0 else 0)) else (if j < 327 then (if j = 326 then 0x800016fe0791e7030ebc482749e5de925d3 else 0) else (if j < 337 then (if j = 327 then 0x8000161dea9a61245afd45678a35c0961d5 else 0) else (if j = 337 then 0x8000183dcd8bf0064d5d5d9b9b161f71e28 else 0)))) else (if j < 342 then (if j < 340 then (if j = 339 then 0x803249fab65513788e12de2d6005a870e3f else 0) else (if j = 340 then 0x80325a52f1555158b5d6e16d1005ad6da40 else 0)) else (if j < 343 then (if j = 342 then 0x803479fabe36d6197a1be36db005896fe47 else 0) else (if j < 344 then (if j = 343 then 0x8033695aec4dd258fa17e5ec7005a16f63c else 0) else (if j = 344 then 0x8032da8aa74dd26955f9dcee5005a66de44 else 0))))) else (if j < 403 then (if j < 360 then (if j < 346 then (if j = 345 then 0x8032aa1ef45310b941d0e3ace005ab6ba42 else 0) else (if j = 346 then 0x80341a32cc4790993a24e12dd005a26ea3a else 0)) else (if j < 378 then (if j = 360 then 0x80001651a690a0093e34841e53ca638ee79 else 0) else (if j < 397 then (if j = 378 then 0x8000156d1b962708fa8385dbc3b6708f292 else 0) else (if j = 397 then 0x80393891c9369cbffd6f62cb5be9aadc1ac else 0)))) else (if j < 409 then (if j < 404 then (if j = 403 then 0x803f471db043a78ffcf347ecd57564fb96b else 0) else (if j = 404 then 0x803f0791c74526dffcc3472e05116ef717b else 0)) else (if j < 410 then (if j = 409 then 0x803d28559548218ffd124ded35097bf0d7b else 0) else (if j < 414 then (if j = 410 then 0x803cb88dab48a12ffcef4bee34dd86ebd88 else 0) else (if j = 414 then 0x803d27bd725fa07ffd134d6c752d74f3d7c else 0))))))) else (if j < 537 then (if j < 523 then (if j < 495 then (if j < 489 then (if j < 417 then (if j = 416 then 0x800016360c94df73ab3142a8ca05c6955d5 else 0) else (if j = 417 then 0x800015e6249d5764ab503ee88a65b8989d2 else 0)) else (if j < 491 then (if j = 489 then 0x800016d206ca138811e98318eb6d616ee6a else 0) else (if j < 494 then (if j = 491 then 0x8000161a2cc0595741ed85197b455e6fa64 else 0) else (if j = 494 then 0x800015de00c55707663084d97b295a6ea74 else 0)))) else (if j < 510 then (if j < 499 then (if j = 495 then 0x800014be2fd2d7c71a1986597b754e6ce6d else 0) else (if j = 499 then 0x80001571cec89488e23a84da9aad5a70a76 else 0)) else (if j < 521 then (if j = 510 then 0x803ff6656668d4cb53461c28b999a17b71a else 0) else (if j < 522 then (if j = 521 then 0x8000120fcb9262f988e1647a9522576e968 else 0) else (if j = 522 then 0x800012dbf29661e96891607d44e65a6b966 else 0))))) else (if j < 531 then (if j < 525 then (if j < 524 then (if j = 523 then 0x80001203c791a33970ec623c24fa5d6d561 else 0) else (if j = 524 then 0x800011ebfaa1e328b0b061feb4ca6066d5c else 0)) else (if j < 526 then (if j = 525 then 0x80001277c198e0292cfc62fbf50a546d168 else 0) else (if j < 529 then (if j = 526 then 0x800013af879c23b854d5627c15025c6a56d else 0) else (if j = 529 then 0x8000138b5a98e5f860ee647965565e6c572 else 0)))) else (if j < 533 then (if j < 532 then (if j = 531 then 0x80001403f5809f8920cdc15537d671649a4 else 0) else (if j = 532 then 0x8000147b588723287124bb9587de6a679b1 else 0)) else (if j < 534 then (if j = 533 then 0x8000139f857de1496932b556d7fe6a6b59d else 0) else (if j < 535 then (if j = 534 then 0x800014c7a67c9dc92117be9547d66367db0 else 0) else (if j = 535 then 0x8000158bad91dc47c8f7cc13b7965c605c8 else 0)))))) else (if j < 741 then (if j < 546 then (if j < 539 then (if j < 538 then (if j = 537 then 0x80001df90f86dde53a2cdecda822445161b else 0) else (if j = 538 then 0x80001cad157e62358e42ce4fc8164b55226 else 0)) else (if j < 540 then (if j = 539 then 0x80001d1d018b61a56a17d48f882a4a52a17 else 0) else (if j < 541 then (if j = 540 then 0x80001cc9438ca095020fd20f68364656615 else 0) else (if j = 541 then 0x80001bfce883a3e63a3fc551782e4c55228 else 0)))) else (if j < 600 then (if j < 566 then (if j = 546 then 0x800015a76e85e16898d9be94b7e268651bc else 0) else (if j = 566 then 0x80001a59827c238759eb85aee5666a5bdca else 0)) else (if j < 670 then (if j = 600 then 0x8000135f6aa122f81d0b653a3556536b572 else 0) else (if j < 671 then (if j = 670 then 0x8039bc427b7de0121df3ffc8d841e555625 else 0) else (if j = 671 then 0x803d1b968f5feb9249c0ffc6095dd051a2c else 0))))) else (if j < 754 then (if j < 743 then (if j < 742 then (if j = 741 then 0x803ff7c949befed1e56407135e8b578c188 else 0) else (if j = 742 then 0x803ff8050eabfdd275c70d94bdcf7785d80 else 0)) else (if j < 744 then (if j = 743 then 0x803f385d5cc0be12f0f000543ed34b8b993 else 0) else (if j < 753 then (if j = 744 then 0x803ff8b926b23e7045ea04533eaf618cd7d else 0) else (if j = 753 then 0x803ff6b9c1bc3e65a4560d952dd75d84d99 else 0)))) else (if j < 760 then (if j < 756 then (if j = 754 then 0x803ff4c604b8fd05f0a014d42db7678518b else 0) else (if j < 758 then (if j = 756 then 0x803ff54de6a8bd45210b18145d5f8282d7d else 0) else (if j = 758 then 0x803ff7b53db7fd31a9b903128ef7648cd7a else 0))) else (if j < 773 then (if j = 760 then 0x803ff5b5f0a63d477c5d1b168cbf7c7d593 else 0) else (if j < 774 then (if j = 773 then 0x800015b63a9e974bbd8778e667899bab596 else 0) else (if j = 774 then 0x80001489ffb2998c0d8579e7b7559daa98c else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 173 oHint uHint (173+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 173 oHint uHint (173+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 173 oHint uHint (173+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 173 oHint uHint (173+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 173 oHint uHint (173+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 173 oHint uHint (173+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 173 oHint uHint (173+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 173 oHint uHint (173+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 173 oHint uHint (173+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 173 oHint uHint (173+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 173 oHint uHint (173+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 173 oHint uHint (173+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 173 oHint uHint (173+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 173 oHint uHint (173+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 173 oHint uHint (173+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 173 oHint uHint (173+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 173 oHint uHint (173+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 173 oHint uHint (173+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 173 oHint uHint (173+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 173 oHint uHint (173+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 173 oHint uHint (173+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 173 oHint uHint (173+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 173 oHint uHint (173+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 173 oHint uHint (173+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 173 oHint uHint (173+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 173 oHint uHint (173+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 173 oHint uHint (173+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 173 oHint uHint (173+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 173 oHint uHint (173+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 173 oHint uHint (173+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 173 oHint uHint (173+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 173 oHint uHint (173+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 173 oHint uHint (173+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 173 oHint uHint (173+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 173 oHint uHint (173+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 173 oHint uHint (173+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 173 oHint uHint (173+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 173 oHint uHint (173+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 173 oHint uHint (173+k)) 608 2 := by
  decide +kernel


theorem checked : Rows 173 174 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 (append_segment pass192 pass208))) (append_segment (append_segment pass224 pass240) (append_segment pass256 (append_segment pass272 pass288))))) (append_segment (append_segment (append_segment (append_segment pass304 pass320) (append_segment pass336 (append_segment pass352 pass368))) (append_segment (append_segment pass384 pass400) (append_segment pass416 (append_segment pass432 pass448)))) (append_segment (append_segment (append_segment pass464 pass480) (append_segment pass496 (append_segment pass512 pass528))) (append_segment (append_segment pass544 pass560) (append_segment pass576 (append_segment pass592 pass608))))))

end Row173

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
