import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row082

private def oHint (j : Nat) : Nat := (if j < 443 then (if j < 268 then (if j < 203 then (if j < 202 then (if j = 195 then 0xd11340073b5aa294efed35b5bb21ed0f2ec else 0) else (if j = 202 then 0xbb524006dd7165458b9d4a6e9bfe1e19a79 else 0)) else (if j < 266 then (if j = 203 then 0xafd57006cb80e3d697475e6acb2e1d29a57 else 0) else (if j < 267 then (if j = 266 then 0xd29481af185022943bff2bf87a89ed16aee else 0) else (if j = 267 then 0xdbd4c28f2c49e0f3dbff2578ca25ef15321 else 0)))) else (if j < 286 then (if j < 269 then (if j = 268 then 0xd49351371958e333fbff32362af20c102dd else 0) else (if j < 271 then (if j = 269 then 0xd012813b0c4f244477ff2af54bc6110d2dc else 0) else (if j = 271 then 0xdc55312b4a4de0c48bff2b76fac9f70bf1d else 0))) else (if j < 287 then (if j = 286 then 0xc0d43006e876a3d53fab502f9b2e281ba73 else 0) else (if j < 288 then (if j = 287 then 0xd2121007175f64049bfc3632cc1a29062c6 else 0) else (if j = 288 then 0xc3153006fc6d230577ba4931bb060f1a694 else 0))))) else (if j < 448 then (if j < 445 then (if j < 444 then (if j = 443 then 0x9cfd367866eca14ffc55798bc923f98b0ff else 0) else (if j = 444 then 0x957b870883e69eaffc53870b6887b293d1b else 0)) else (if j < 446 then (if j = 445 then 0x9e7d372c48f29d8ffc6a794bf8c3f093100 else 0) else (if j < 447 then (if j = 446 then 0x9f7c37940ef85e3fdc71754cb8dfff908f9 else 0) else (if j = 447 then 0x973d461481fd201f644b7a8908e3ff92d13 else 0)))) else (if j < 503 then (if j < 456 then (if j = 448 then 0x963d070c4dffdd8fec3c7b495923f195501 else 0) else (if j < 457 then (if j = 456 then 0x98fb47345fffdbeec48173cb48bfe597919 else 0) else (if j = 457 then 0x95bcc6dc81ed5d7ffc5b7a4ae987d3928fa else 0))) else (if j < 504 then (if j = 503 then 0xa379770033f0e12eb0aa67cfe94fff86107 else 0) else (if j < 505 then (if j = 504 then 0x9d79d6bc4efe9fbe309d688d792fff8d116 else 0) else (if j = 505 then 0x9b7c06b054f2e06f906a6e0c69efff8a0ef else 0))))))

private def uHint (j : Nat) : Nat := (if j < 537 then (if j < 181 then (if j < 101 then (if j < 94 then (if j < 90 then (if j < 84 then (if j = 83 then 0x800016864169a4e88e0667a0f95e0d71e2a else 0) else (if j < 89 then (if j = 84 then 0x8000162e266ea588d208629fb9462476230 else 0) else (if j = 89 then 0x803547a9cfded3a6021c53630ffd6a5ed9a else 0))) else (if j < 91 then (if j = 90 then 0x803527bdb9e15475ba2950a36ffd6a5f99c else 0) else (if j < 93 then (if j = 91 then 0x803577d9c8de9476020d50e3affd645dda4 else 0) else (if j = 93 then 0x8035078dc2e1d3a5c23553a2cffd7160191 else 0)))) else (if j < 97 then (if j < 95 then (if j = 94 then 0x80352839bde215b572024c23effd6760da4 else 0) else (if j < 96 then (if j = 95 then 0x80355831dee1543611d64da38ffd635e5b1 else 0) else (if j = 96 then 0x8034c80dc7e512e5da0b4ea32ffd70601a1 else 0))) else (if j < 99 then (if j < 98 then (if j = 97 then 0x80359869d6e093f5c9e84ba39ffd6a605aa else 0) else (if j = 98 then 0x8035a7f5cedfd196321d51234ffd6d5e1a0 else 0)) else (if j < 100 then (if j = 99 then 0x8035f851b9de54558a204be40ffd6b609a0 else 0) else (if j = 100 then 0x8035b875d7e2118649e74ca38ffd6a5ddaf else 0))))) else (if j < 132 then (if j < 104 then (if j < 102 then (if j = 101 then 0x80359821cbe15285c61a4f631ffd7260d9a else 0) else (if j < 103 then (if j = 102 then 0x8035d811bbe21245b2354f235ffd7360997 else 0) else (if j = 103 then 0x80359889c3e45215c2064aa3bffd72605a4 else 0))) else (if j < 108 then (if j = 104 then 0x8039c7adb7e756657a0855e2bffd5e60999 else 0) else (if j < 131 then (if j = 108 then 0x800015160188e8593dc34ddaca5a6a8a9f3 else 0) else (if j = 131 then 0x800019e5264ea4e896ae4a2cc72e137724f else 0)))) else (if j < 176 then (if j < 172 then (if j = 132 then 0x800017ed5a57e6a96a8545aad75e2183634 else 0) else (if j < 173 then (if j = 172 then 0x80001a25d82ca8c73e8c5469b5a65478e6d else 0) else (if j = 173 then 0x80001b15173866785abe456d274e2874e46 else 0))) else (if j < 178 then (if j < 177 then (if j = 176 then 0x80001c9d0733a45772da516df672226ce66 else 0) else (if j = 177 then 0x8000188d734f6668fe82416b07aa2a80a32 else 0)) else (if j < 180 then (if j = 178 then 0x800018895e50a659228b426b3792277f239 else 0) else (if j = 180 then 0x800019d93b4da51866a948ac874e1778e44 else 0)))))) else (if j < 254 then (if j < 187 then (if j < 184 then (if j < 182 then (if j = 181 then 0x800017ed6a50e7697e7d40aab7762d85a2f else 0) else (if j < 183 then (if j = 182 then 0x800019fd1548e6d8cea243ac57722978243 else 0) else (if j = 183 then 0x80001b54fd41a607fec24b6d96ea1c72a54 else 0))) else (if j < 185 then (if j = 184 then 0x8000186d3f58a6f92e85462b37662081632 else 0) else (if j < 186 then (if j = 185 then 0x800018156053a7596a78402a879e368262d else 0) else (if j = 186 then 0x800018115259a6b952804a2a272e2d81235 else 0)))) else (if j < 238 then (if j < 199 then (if j = 187 then 0x8000191524536689169958ea5622297ea4b else 0) else (if j < 204 then (if j = 199 then 0x8039d59950521f2ffe1246199a1d93e7998 else 0) else (if j = 204 then 0x803875dd654d1f2ffdff441a1a61a2de19d else 0))) else (if j < 242 then (if j < 241 then (if j = 238 then 0x803ffb8aac3516889611b1e8e451a771a28 else 0) else (if j = 241 then 0x803ffb2685251b092624af6974e1866d639 else 0)) else (if j < 252 then (if j = 242 then 0x80323ffc6389dfc59e11a5da19b22a74565 else 0) else (if j = 252 then 0x80373ffc1e9422a695c1a4975a0e2e7816f else 0))))) else (if j < 355 then (if j < 351 then (if j < 306 then (if j = 254 then 0x80327ffc2c8ce08665ffa05ad9ee1f73171 else 0) else (if j < 336 then (if j = 306 then 0x8002e6a2319a401f11ff7e656825d28dd96 else 0) else (if j = 336 then 0x800167061294401e3e5372264859b8919b7 else 0))) else (if j < 353 then (if j = 351 then 0x8031d59e308c4eaffd4ea09c1842734ce06 else 0) else (if j < 354 then (if j = 353 then 0x8033e53a1b8b52bffd40a0db58666a4f60a else 0) else (if j = 354 then 0x803204f65290d5effcce949e5922614d9ed else 0)))) else (if j < 520 then (if j < 358 then (if j = 355 then 0x803465022b91d90ffcbd951cf90e5e539f4 else 0) else (if j < 428 then (if j = 358 then 0x8036b4c24b8a557ffd05935bc93e714f1ff else 0) else (if j = 428 then 0x800018ce659a2815253881aa79e65450545 else 0))) else (if j < 531 then (if j < 521 then (if j = 520 then 0x803e708bff9721d8f52e31701c6a043d22a else 0) else (if j = 521 then 0x803ff023dc9965d8654529ef9cf9f93f22e else 0)) else (if j < 532 then (if j = 531 then 0x803ff3d9f6891c18e2f78f173ad9b45728a else 0) else (if j = 532 then 0x803ff4d9a188de47ff207e173af9a261aae else 0))))))) else (if j < 649 then (if j < 577 then (if j < 549 then (if j < 545 then (if j < 543 then (if j = 537 then 0x8000194a8a94919a352a8169fad92992d2d else 0) else (if j < 544 then (if j = 543 then 0x803ff5a57a7d1ee7eb407417bac5a562ad3 else 0) else (if j = 544 then 0x803ff441978760886f18941759a9ac5e6ac else 0))) else (if j < 547 then (if j = 545 then 0x803ff5ed3986e0e73f516e17fac9926aad9 else 0) else (if j < 548 then (if j = 547 then 0x803ff6a191839bb6db4769179addaa68edf else 0) else (if j = 548 then 0x803ff77944831d96376b5c583aada070301 else 0)))) else (if j < 552 then (if j < 550 then (if j = 549 then 0x803ff5657b8e9f17233673189aada4662c6 else 0) else (if j < 551 then (if j = 550 then 0x803ff549b484dc67c73074988a91ba5eecd else 0) else (if j = 551 then 0x803ff6b9d07f5807174169d86a6dc7626e7 else 0))) else (if j < 575 then (if j < 553 then (if j = 552 then 0x803ff75d6a775bd6df6c5ed80aa1ae69f06 else 0) else (if j = 553 then 0x803ff799747eda26776b5fd8aa05bc6af10 else 0)) else (if j < 576 then (if j = 575 then 0x803e2813416aef100620327c19713168e3f else 0) else (if j = 576 then 0x803ff7137c6f3380f9913cbfe9c5175ea09 else 0))))) else (if j < 583 then (if j < 580 then (if j < 578 then (if j = 577 then 0x803ff84b55576e604a4626bf89512964a59 else 0) else (if j < 579 then (if j = 578 then 0x803c787b2766ea0006802cfab8d94c6d267 else 0) else (if j = 579 then 0x803ff7bb63676f20161e307f494d2e63637 else 0))) else (if j < 581 then (if j = 580 then 0x803fa8e73a5367c006c51e3e58a14869686 else 0) else (if j < 582 then (if j = 581 then 0x803e67976d67b1f0cdc032fff9b51c60e25 else 0) else (if j = 582 then 0x803d28c72f59685006b71e7d08d9436be88 else 0)))) else (if j < 617 then (if j < 613 then (if j = 583 then 0x803e883752612bc0066326ff19213665e58 else 0) else (if j < 614 then (if j = 613 then 0x800016c6404fa416bae65a6df849d75ce53 else 0) else (if j = 614 then 0x8000175e3a43a2f71af05dae2805d55ae5f else 0))) else (if j < 647 then (if j < 646 then (if j = 617 then 0x8000178e6e40666556f576ebf6a60950e68 else 0) else (if j = 646 then 0x803d08235865b12005f92d7dc9b11e67a41 else 0)) else (if j < 648 then (if j = 647 then 0x803e47277a60b211f1a13cfff971215d617 else 0) else (if j = 648 then 0x803f07db64596e50e6252efff9293161a40 else 0)))))) else (if j < 743 then (if j < 656 then (if j < 653 then (if j < 651 then (if j = 649 then 0x803c96f77a6431527d8840fff949295c210 else 0) else (if j < 652 then (if j = 651 then 0x803a587b2b67a93006872cfa78b94b6ee6c else 0) else (if j = 652 then 0x803c88e3245fe4d006d825fb08215b6fe92 else 0))) else (if j < 654 then (if j = 653 then 0x803e58f3395523e006f919bea8754c6a297 else 0) else (if j < 655 then (if j = 654 then 0x803d77bb7969306005f12efff9791f63a36 else 0) else (if j = 655 then 0x803cb7976660ad41820131fff939335fe34 else 0)))) else (if j < 670 then (if j < 667 then (if j = 656 then 0x803db883466123e006d7237e88694d69279 else 0) else (if j < 668 then (if j = 667 then 0x803ff939419827ea190a25e9fe3dfd44e24 else 0) else (if j = 668 then 0x803ff91d45a425ea18fe2e29ee95e243211 else 0))) else (if j < 741 then (if j < 671 then (if j = 670 then 0x803ff9091ea7e618b9713f290c7dfa4aa2d else 0) else (if j = 671 then 0x803ff8ed43a527b8e13a49680c49fe4ae1c else 0)) else (if j < 742 then (if j = 741 then 0x803ff829c8306167cb6464a28f02057889e else 0) else (if j = 742 then 0x803ff869b31ee1c8478a66a20f220877c95 else 0))))) else (if j < 757 then (if j < 753 then (if j < 744 then (if j = 743 then 0x803ff8b5da2f1fb7df4963a0ff2a087a0a6 else 0) else (if j < 752 then (if j = 744 then 0x803ff825fd235f3857645fe24f49ec81098 else 0) else (if j = 752 then 0x803ff8c5932ae45747796c220efe226b89f else 0))) else (if j < 755 then (if j < 754 then (if j = 753 then 0x803ff8dda43224674f4268214f1a226bcb3 else 0) else (if j = 754 then 0x803ff94d8d3566e613576fa1df163a604a5 else 0)) else (if j < 756 then (if j = 755 then 0x803ff9b56b26e367238e71a0af1a3f66890 else 0) else (if j = 756 then 0x803ff9b19120a636378f7321cf56345f492 else 0)))) else (if j < 760 then (if j < 758 then (if j = 757 then 0x803ff959ac38a2b6535c7260eeb62e6b0a1 else 0) else (if j < 759 then (if j = 758 then 0x803ff905ac2d2087179173216e922273489 else 0) else (if j = 759 then 0x803ff999b72722168f82801fbe2a306dc94 else 0))) else (if j < 762 then (if j < 761 then (if j = 760 then 0x803ff9558524e6672f5f6aa12f7231630aa else 0) else (if j = 761 then 0x803ff975bb35a54667236da03f1e2b664bb else 0)) else (if j < 765 then (if j = 762 then 0x803ff9e1992f2666a3247cde6e7e50624af else 0) else (if j = 765 then 0x800018818cc655e5fe5744a67fc53e5b1e9 else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 82 oHint uHint (82+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 82 oHint uHint (82+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 82 oHint uHint (82+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 82 oHint uHint (82+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 82 oHint uHint (82+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 82 oHint uHint (82+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 82 oHint uHint (82+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 82 oHint uHint (82+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 82 oHint uHint (82+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 82 oHint uHint (82+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 82 oHint uHint (82+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 82 oHint uHint (82+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 82 oHint uHint (82+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 82 oHint uHint (82+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 82 oHint uHint (82+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 82 oHint uHint (82+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 82 oHint uHint (82+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 82 oHint uHint (82+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 82 oHint uHint (82+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 82 oHint uHint (82+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 82 oHint uHint (82+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 82 oHint uHint (82+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 82 oHint uHint (82+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 82 oHint uHint (82+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 82 oHint uHint (82+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 82 oHint uHint (82+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 82 oHint uHint (82+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 82 oHint uHint (82+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 82 oHint uHint (82+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 82 oHint uHint (82+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 82 oHint uHint (82+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 82 oHint uHint (82+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 82 oHint uHint (82+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 82 oHint uHint (82+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 82 oHint uHint (82+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 82 oHint uHint (82+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 82 oHint uHint (82+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 82 oHint uHint (82+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 82 oHint uHint (82+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 82 oHint uHint (82+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 82 oHint uHint (82+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 82 oHint uHint (82+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 82 oHint uHint (82+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 82 oHint uHint (82+k)) 688 13 := by
  decide +kernel


theorem checked : Rows 82 83 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 pass192) (append_segment pass208 (append_segment pass224 pass240))) (append_segment (append_segment pass256 (append_segment pass272 pass288)) (append_segment pass304 (append_segment pass320 pass336))))) (append_segment (append_segment (append_segment (append_segment pass352 pass368) (append_segment pass384 (append_segment pass400 pass416))) (append_segment (append_segment pass432 (append_segment pass448 pass464)) (append_segment pass480 (append_segment pass496 pass512)))) (append_segment (append_segment (append_segment pass528 pass544) (append_segment pass560 (append_segment pass576 pass592))) (append_segment (append_segment pass608 (append_segment pass624 pass640)) (append_segment pass656 (append_segment pass672 pass688))))))

end Row082

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
