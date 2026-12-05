import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row121

private def oHint (j : Nat) : Nat := (if j < 440 then (if j < 409 then (if j < 406 then (if j < 404 then (if j = 403 then 0x522b380dd9d4ab1584ce36d8f93bff579dd else 0) else (if j < 405 then (if j = 404 then 0x52ac381decd9ab5544b23199e8fbff591eb else 0) else (if j = 405 then 0x4e2b4845d1d82935d0c93218c963ff549f3 else 0))) else (if j < 407 then (if j = 406 then 0x4e2c1881d8dd2ab53cad2a1a1953ff55dfb else 0) else (if j < 408 then (if j = 407 then 0x4eeb287dc4d7eb955cbf30197997ff54de2 else 0) else (if j = 408 then 0x4d2a4891b1d629c5a4df331869c7ff539e1 else 0)))) else (if j < 412 then (if j < 410 then (if j = 409 then 0x516b181dccdce8a590de32dac91bff535e7 else 0) else (if j < 411 then (if j = 410 then 0x51ec5825e5e1a90548bb2b9c28dbff541f9 else 0) else (if j = 411 then 0x4caa888db3e0a7a59cdc2d1a6973ff50df4 else 0))) else (if j < 414 then (if j < 413 then (if j = 412 then 0x4c69a869b0dca6361cee3498f983ff509ed else 0) else (if j = 413 then 0x47a968fd91dee6c5fce12d583a0bff501f3 else 0)) else (if j < 415 then (if j = 414 then 0x4d29f855b0dae87608d933d9998bff501e5 else 0) else (if j = 415 then 0x4e6b8851d0deab556ca42c1bc953ff501ef else 0))))) else (if j < 665 then (if j < 661 then (if j < 659 then (if j = 440 then 0x30e44988903736c4b79e8c4af2b7ff23bd7 else 0) else (if j < 660 then (if j = 659 then 0x54d1b7a76f774ce592922b66666e29457ff else 0) else (if j = 660 then 0x5b90d84770684e65a68928a9262222437ff else 0))) else (if j < 663 then (if j < 662 then (if j = 661 then 0x5f10a7ff4775cd051ec52ce7b5ca184d3ff else 0) else (if j = 662 then 0x4d5227af8e7ccc04ba9f2264c71236473ff else 0)) else (if j < 664 then (if j = 663 then 0x5391b7976e7e8af4f6c12b25368a1d4bbff else 0) else (if j = 664 then 0x5411b7ff7a734d84fa9d2526f6ae28457ff else 0)))) else (if j < 668 then (if j < 666 then (if j = 665 then 0x5010a7e79775cc954a751e2686d64c423ff else 0) else (if j < 667 then (if j = 666 then 0x4f90b7fb94760ac5229a1ea706f63a423ff else 0) else (if j = 667 then 0x5310784b996c0d74e68f1be8a6ea363ffff else 0))) else (if j < 670 then (if j < 669 then (if j = 668 then 0x5a0fb7fb76704d35b28324e8c62e3542fff else 0) else (if j = 669 then 0x5b1077cf527e4b847ae429e6261a1a50fff else 0)) else (if j < 671 then (if j = 670 then 0x4dd0a78b59910e22370c18a6c76e32447ff else 0) else (if j = 671 then 0x624f573331779233e70526eae5822348bff else 0))))))

private def uHint (j : Nat) : Nat := (if j < 191 then (if j < 146 then (if j < 137 then (if j < 134 then (if j < 129 then (if j = 128 then 0x800018027f78dc3b25137c1f065687871ea else 0) else (if j < 133 then (if j = 129 then 0x800017b26e8d5dda49067cded676828add6 else 0) else (if j = 133 then 0x800017e62b8b9807864c87621919a06fe20 else 0))) else (if j < 135 then (if j = 134 then 0x800018da5498d7865203892238c9bb70e10 else 0) else (if j < 136 then (if j = 135 then 0x8000179e7b925238122d84e2d971996da1b else 0) else (if j = 136 then 0x8000166a4e81d5f98a518462c9a57d6f222 else 0)))) else (if j < 140 then (if j < 138 then (if j = 137 then 0x8000171a1e9ad9180e1c862199859072a19 else 0) else (if j < 139 then (if j = 138 then 0x8000179a79a3d5d709ee84224959a273a0f else 0) else (if j = 139 then 0x800013fa834565ea866b44a4f406bab121e else 0))) else (if j < 144 then (if j < 141 then (if j = 140 then 0x800014d6ac536519e20a4624c476a7ac227 else 0) else (if j = 141 then 0x8000135a8e5ce7d9e23447a46416adada32 else 0)) else (if j < 145 then (if j = 144 then 0x800015a66b49e1899e8a4a24248a9db0614 else 0) else (if j = 145 then 0x80001642444263689ecc4be414929bb120a else 0))))) else (if j < 155 then (if j < 149 then (if j < 147 then (if j = 146 then 0x8000152a785ee3390a524ce3b49a93ac626 else 0) else (if j < 148 then (if j = 147 then 0x8000150e325425b97e864c23a46aa4aee1a else 0) else (if j = 148 then 0x800014827a512828e66a48248436acae225 else 0))) else (if j < 153 then (if j < 152 then (if j = 149 then 0x800016725a5be2a88a544fe3a50687a9218 else 0) else (if j = 152 then 0x8000184a5c875d09bd39811f96a679831d6 else 0)) else (if j < 154 then (if j = 153 then 0x800018066e961a18857c7f6156fe5d7bde1 else 0) else (if j = 154 then 0x800018ea6b8b1827f5b38362471a4d741ec else 0)))) else (if j < 161 then (if j < 156 then (if j = 155 then 0x8000187238971d37f9848420c706637e1c5 else 0) else (if j < 160 then (if j = 156 then 0x8000198a2a8957c6165286a407823b6a9e1 else 0) else (if j = 160 then 0x8000182e7e8419a9118b7e61e6ca5b7a9f3 else 0))) else (if j < 189 then (if j < 162 then (if j = 161 then 0x800018b643885df84583852106d2627edcb else 0) else (if j = 162 then 0x8000187a498eda3725f581e327364b739df else 0)) else (if j < 190 then (if j = 189 then 0x800017da578315d8be1b87a2a9459c6ea13 else 0) else (if j = 190 then 0x800017ba8b97d2b86de08562b9859c6fe0b else 0)))))) else (if j < 586 then (if j < 273 then (if j < 194 then (if j < 192 then (if j = 191 then 0x8000165a259219c95e0a8561f9c17d73616 else 0) else (if j < 193 then (if j = 192 then 0x800017e66a9018074a0986a2e8f5a572613 else 0) else (if j = 193 then 0x80001622709a55e8ce0c84a409bd746fe12 else 0))) else (if j < 207 then (if j = 194 then 0x8000176a7c8d1708c5d486a399559171608 else 0) else (if j < 272 then (if j = 207 then 0x80364901594eba36fdcf5f58558fff90157 else 0) else (if j = 272 then 0x800018716c9dc50c8a949c55e9f91d82691 else 0)))) else (if j < 277 then (if j < 274 then (if j = 273 then 0x8003b791b698001e4e779696b9a13f7fe98 else 0) else (if j < 276 then (if j = 274 then 0x800019a17b9392190e6d9c9649994289e5e else 0) else (if j = 276 then 0x800018297b9d836d72769b55e9e11f83694 else 0))) else (if j < 397 then (if j < 291 then (if j = 277 then 0x8000197d8c910c4ada5a9e1599853688e78 else 0) else (if j = 291 then 0x80001a3973921b07fe0d9d56b93d539223b else 0)) else (if j < 510 then (if j = 397 then 0x803ff5b1539ae8da01c93a01dc5a99aa295 else 0) else (if j = 510 then 0x803ffb3101aa4d3ada06a45b251afd5f5fa else 0))))) else (if j < 703 then (if j < 618 then (if j < 587 then (if j = 586 then 0x800017ca5d661c4f80749c62666aa589d05 else 0) else (if j < 588 then (if j = 587 then 0x800c76f62b80514ffd028f2127167282d72 else 0) else (if j = 588 then 0x800257866364d9affc8e99a2968aa786d0f else 0))) else (if j < 674 then (if j < 672 then (if j = 618 then 0x80001871e6afe13751538fe02a59f05d9c5 else 0) else (if j = 672 then 0x800018156691a4084a0b60ccd95a62ac23f else 0)) else (if j < 676 then (if j = 674 then 0x800018bd44aba3e6b202640ad99e73ace2c else 0) else (if j = 676 then 0x800018612e9b62a80a30608b194e6ab223e else 0)))) else (if j < 745 then (if j < 705 then (if j = 703 then 0x803714ea586f17eda9c9830f961e07ffd72 else 0) else (if j < 706 then (if j = 705 then 0x8037a8020a50d89cf1ed878f563df7ffd6c else 0) else (if j = 706 then 0x80376c591e4c9c9b75f18b8ff629ddffd6d else 0))) else (if j < 747 then (if j < 746 then (if j = 745 then 0x8036a83d7d7198bcd1ef85100611faffd70 else 0) else (if j = 746 then 0x8035d7d55480d8cd09e681d0b5e9faffd7b else 0)) else (if j < 748 then (if j = 747 then 0x80379e1c3f5a5b2b6a418a90a629dfffd65 else 0) else (if j = 748 then 0x8036dc9c94669b2baa0c85d0c5f5e5ffd7c else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 121 oHint uHint (121+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 121 oHint uHint (121+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 121 oHint uHint (121+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 121 oHint uHint (121+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 121 oHint uHint (121+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 121 oHint uHint (121+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 121 oHint uHint (121+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 121 oHint uHint (121+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 121 oHint uHint (121+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 121 oHint uHint (121+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 121 oHint uHint (121+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 121 oHint uHint (121+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 121 oHint uHint (121+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 121 oHint uHint (121+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 121 oHint uHint (121+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 121 oHint uHint (121+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 121 oHint uHint (121+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 121 oHint uHint (121+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 121 oHint uHint (121+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 121 oHint uHint (121+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 121 oHint uHint (121+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 121 oHint uHint (121+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 121 oHint uHint (121+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 121 oHint uHint (121+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 121 oHint uHint (121+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 121 oHint uHint (121+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 121 oHint uHint (121+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 121 oHint uHint (121+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 121 oHint uHint (121+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 121 oHint uHint (121+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 121 oHint uHint (121+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 121 oHint uHint (121+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 121 oHint uHint (121+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 121 oHint uHint (121+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 121 oHint uHint (121+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 121 oHint uHint (121+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 121 oHint uHint (121+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 121 oHint uHint (121+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 121 oHint uHint (121+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 121 oHint uHint (121+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 121 oHint uHint (121+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 121 oHint uHint (121+k)) 656 6 := by
  decide +kernel


theorem checked : Rows 121 122 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 (append_segment pass256 pass272)) (append_segment pass288 (append_segment pass304 pass320))))) (append_segment (append_segment (append_segment (append_segment pass336 pass352) (append_segment pass368 (append_segment pass384 pass400))) (append_segment (append_segment pass416 pass432) (append_segment pass448 (append_segment pass464 pass480)))) (append_segment (append_segment (append_segment pass496 pass512) (append_segment pass528 (append_segment pass544 pass560))) (append_segment (append_segment pass576 (append_segment pass592 pass608)) (append_segment pass624 (append_segment pass640 pass656))))))

end Row121

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
