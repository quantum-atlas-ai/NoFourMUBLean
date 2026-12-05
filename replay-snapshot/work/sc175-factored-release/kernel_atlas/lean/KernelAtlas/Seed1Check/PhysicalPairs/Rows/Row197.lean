import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row197

private def oHint (j : Nat) : Nat := (if j < 767 then (if j < 519 then (if j < 515 then (if j = 514 then 0xc6d9e8cb7b28d46692ce5aa9736610ffd29 else 0) else (if j = 515 then 0xc81ba963701d5b65aaab5b29e3c20cffd0e else 0)) else (if j < 598 then (if j = 519 then 0xc51ab8d78a1d58b67aab59e8137e18ffd36 else 0) else (if j < 766 then (if j = 598 then 0xc5db79036c1e5686eec05ba813ca0fffd24 else 0) else (if j = 766 then 0x6d4b36c3ff300e199655c1616340e961fcd else 0)))) else (if j < 780 then (if j < 778 then (if j = 767 then 0x78892703ff2ad07a85f7d0a1332cbd6b3a0 else 0) else (if j < 779 then (if j = 778 then 0x7149770bff31ccc99a4ecaa17344e45bbc2 else 0) else (if j = 779 then 0x7cca5693ff320efa7614cd60e2f8d56f796 else 0))) else (if j < 781 then (if j = 780 then 0x800766fbff328d4a5619db6142fccc62f90 else 0) else (if j < 782 then (if j = 781 then 0x754a874fff380ec8ce39c35f831cfe66fc2 else 0) else (if j = 782 then 0x84c8c743ff378fb98600d45ef2d4e86f78f else 0)))))

private def uHint (j : Nat) : Nat := (if j < 627 then (if j < 354 then (if j < 213 then (if j < 210 then (if j < 208 then (if j = 207 then 0x803ff462c0ba1a88bd6b64a1553e7b63703 else 0) else (if j < 209 then (if j = 208 then 0x803ff4f2faa3ddf7c16d5b61b54e6b6bf10 else 0) else (if j = 209 then 0x803ff45ac5d01519354965e2350a7a60b05 else 0))) else (if j < 211 then (if j = 210 then 0x803ff4dafbb85948394c5d22b5166c68b11 else 0) else (if j < 212 then (if j = 211 then 0x803ff49e99bd19da01316322d4e64868b24 else 0) else (if j = 212 then 0x803ff57af8a35db8991c58a295264d6cf30 else 0)))) else (if j < 270 then (if j < 214 then (if j = 213 then 0x803ff51adfcbd37979175f6404d6596631b else 0) else (if j < 264 then (if j = 214 then 0x803ff646c7add7193d315d23c52e4f65b21 else 0) else (if j = 264 then 0x803b1ffceb751ae3f68e46a899798ca89c0 else 0))) else (if j < 351 then (if j < 337 then (if j = 270 then 0x80363ffd8e721d266142d2a22899974b998 else 0) else (if j = 337 then 0x80001501f2a76407b20b5e2218d5bfbbd79 else 0)) else (if j < 353 then (if j = 351 then 0x800e14b26b9361aff801686098820ca159f else 0) else (if j = 353 then 0x800aa4725d94a73ef401672158c60ea3183 else 0))))) else (if j < 397 then (if j < 357 then (if j < 355 then (if j = 354 then 0x800cc4c66391e83e7401682148b20fa158d else 0) else (if j < 356 then (if j = 355 then 0x8008d4ce4e976b2db001662249120ea296c else 0) else (if j = 356 then 0x8004651a4f982acd6c016262790e15a4d67 else 0))) else (if j < 358 then (if j = 357 then 0x8000150a539caa2c185061e4a97a0ea193b else 0) else (if j < 359 then (if j = 358 then 0x8002640a7093ebae04016363a91a08a894b else 0) else (if j = 359 then 0x8000141a479a6d4dac0a5e61f92a1fae54a else 0)))) else (if j < 619 then (if j < 439 then (if j = 397 then 0x80001496b1236afa4a603da8b506849a644 else 0) else (if j < 510 then (if j = 439 then 0x803a85a9149f58268fdf4cd5573e9e41fff else 0) else (if j = 510 then 0x803ff65d548468587e5754610a7ee020a91 else 0))) else (if j < 621 then (if j < 620 then (if j = 619 then 0x80001992816aa107759390e5d8d9b18355b else 0) else (if j = 620 then 0x8000191e7187db07a99b8da2f939b781187 else 0)) else (if j < 624 then (if j = 621 then 0x800019ee5f80df0799599263d911a780d7e else 0) else (if j = 624 then 0x800019026d799c7879928e6418f5b086974 else 0)))))) else (if j < 727 then (if j < 666 then (if j < 662 then (if j < 659 then (if j = 627 then 0x80001952428fda48d1598fe22931a783d98 else 0) else (if j < 660 then (if j = 659 then 0x800018de3a74a168cd7572e2699ddf8b196 else 0) else (if j = 660 then 0x800018c281652527f16d71e2e965cd89db7 else 0))) else (if j < 664 then (if j = 662 then 0x8000195a367b9e58518d7922f9b9d284996 else 0) else (if j < 665 then (if j = 664 then 0x8000193659702157f58876e30989ca86da7 else 0) else (if j = 665 then 0x800019325e7c21a8792d75a1e9d5df841a2 else 0)))) else (if j < 710 then (if j < 667 then (if j = 666 then 0x80001926737addd7b58f772469b5c480da5 else 0) else (if j < 668 then (if j = 667 then 0x8000193e967261471d767823d97db981dbf else 0) else (if j = 668 then 0x80001876827723d809467222a991cb87db7 else 0))) else (if j < 721 then (if j < 719 then (if j = 710 then 0x803ff8bcf3961e898e3a73db893a46d4094 else 0) else (if j = 719 then 0x8038b7e401ddee65963f53de9b138d5d502 else 0)) else (if j < 725 then (if j = 721 then 0x80377901a057f9c64d8c4718f8d7ff6a16d else 0) else (if j = 725 then 0x803786b1c172b8d6e17e49590897ff66982 else 0))))) else (if j < 763 then (if j < 734 then (if j < 730 then (if j = 727 then 0x8037b83df74cf8b6d57f485908ebff63d78 else 0) else (if j < 731 then (if j = 730 then 0x80376a5e182cbb05f16f46589917ff65973 else 0) else (if j = 731 then 0x80378a4e40123a27057c4699593bff5fd71 else 0))) else (if j < 740 then (if j < 739 then (if j = 734 then 0x8037460a16617817757d4a5948cbff60188 else 0) else (if j = 739 then 0x8037771629573867814946d968dfff5fd8d else 0)) else (if j < 762 then (if j = 740 then 0x803756f26a45f8577d58485938ffff5b993 else 0) else (if j = 762 then 0x8000191df69ad66ab943ae5a8ac1d65fd8d else 0)))) else (if j < 768 then (if j < 764 then (if j = 763 then 0x803dfaf3ae0064085940b0d8392d9f68e29 else 0) else (if j < 765 then (if j = 764 then 0x80334b8f54006268219c9cd968edde6f61c else 0) else (if j = 765 then 0x802f1c03360064b7819f969b18c1e272a11 else 0))) else (if j < 773 then (if j < 772 then (if j = 768 then 0x803ff863443621b9bd42bb5988b1846862e else 0) else (if j = 772 then 0x803ca99b7a0062b9699ab6d97901ab65e0c else 0)) else (if j < 777 then (if j = 773 then 0x803ff86b4628de0ac170c118d87d9e65225 else 0) else (if j = 777 then 0x803ffb4fb1006348f10dbcd678b5926ea2e else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 197 oHint uHint (197+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 197 oHint uHint (197+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 197 oHint uHint (197+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 197 oHint uHint (197+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 197 oHint uHint (197+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 197 oHint uHint (197+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 197 oHint uHint (197+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 197 oHint uHint (197+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 197 oHint uHint (197+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 197 oHint uHint (197+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 197 oHint uHint (197+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 197 oHint uHint (197+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 197 oHint uHint (197+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 197 oHint uHint (197+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 197 oHint uHint (197+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 197 oHint uHint (197+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 197 oHint uHint (197+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 197 oHint uHint (197+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 197 oHint uHint (197+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 197 oHint uHint (197+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 197 oHint uHint (197+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 197 oHint uHint (197+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 197 oHint uHint (197+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 197 oHint uHint (197+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 197 oHint uHint (197+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 197 oHint uHint (197+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 197 oHint uHint (197+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 197 oHint uHint (197+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 197 oHint uHint (197+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 197 oHint uHint (197+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 197 oHint uHint (197+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 197 oHint uHint (197+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 197 oHint uHint (197+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 197 oHint uHint (197+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 197 oHint uHint (197+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 197 oHint uHint (197+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 197 oHint uHint (197+k)) 576 10 := by
  decide +kernel


theorem checked : Rows 197 198 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192)) (append_segment (append_segment pass208 pass224) (append_segment pass240 (append_segment pass256 pass272))))) (append_segment (append_segment (append_segment (append_segment pass288 pass304) (append_segment pass320 pass336)) (append_segment (append_segment pass352 pass368) (append_segment pass384 (append_segment pass400 pass416)))) (append_segment (append_segment (append_segment pass432 pass448) (append_segment pass464 (append_segment pass480 pass496))) (append_segment (append_segment pass512 pass528) (append_segment pass544 (append_segment pass560 pass576))))))

end Row197

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
