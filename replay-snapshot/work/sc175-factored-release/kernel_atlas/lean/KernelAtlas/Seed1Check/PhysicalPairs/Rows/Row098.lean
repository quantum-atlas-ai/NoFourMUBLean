import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row098

private def oHint (j : Nat) : Nat := (if j < 636 then (if j < 391 then (if j < 382 then (if j < 380 then (if j = 379 then 0x4e0d93e9aeffe2e28a7e2539277b11345f6 else 0) else (if j < 381 then (if j = 380 then 0x4c0e03fdd5ffe3029a4d25f8773f223a1e6 else 0) else (if j = 381 then 0x510ce44de8ffe5211263237b2722f73d5e9 else 0))) else (if j < 389 then (if j < 383 then (if j = 382 then 0x554a9399edffdfe23298247d8746e02f605 else 0) else (if j = 383 then 0x500cd4060dffe331da4226fa26fb0f3d9dc else 0)) else (if j < 390 then (if j = 389 then 0x49d01391a1ffe163d26b2cb477bb50325dc else 0) else (if j = 390 then 0x4ace6375baffe123ea582df5679b55331c9 else 0)))) else (if j < 394 then (if j < 392 then (if j = 391 then 0x4b8f33b9e5ffe472464f29f697633e3a1d1 else 0) else (if j < 393 then (if j = 392 then 0x4ad03321bcffe393766331f2e7db6e349b3 else 0) else (if j = 393 then 0x4a0fb3e5c3ffe5f2a6362d73f79f6c3c9a5 else 0))) else (if j < 396 then (if j < 395 then (if j = 394 then 0x4fcbd3a99affe1e3169126f9a7bb202dde1 else 0) else (if j = 395 then 0x514d438db1ffe3923e9c2a7867bb2330dda else 0)) else (if j < 397 then (if j = 396 then 0x4f8cd319deffdef39a832b78a783272c9ed else 0) else (if j = 397 then 0x478b33a21affe452222c217aa71767329b8 else 0))))) else (if j < 643 then (if j < 639 then (if j < 637 then (if j = 636 then 0x512e3d52946342ea45eb6f3080062c85ad5 else 0) else (if j < 638 then (if j = 637 then 0x4e6b3c8e8f750019d22467aeb09e3b7fef3 else 0) else (if j = 638 then 0x61716e46994ec99ba93887ee0005f197e8c else 0))) else (if j < 641 then (if j < 640 then (if j = 639 then 0x56effdc6b24e485ac18c76304006148beba else 0) else (if j = 640 then 0x506d5d5ab367801af1be6f2e50222c866ea else 0)) else (if j < 642 then (if j = 641 then 0x486acc429871c0195e525eefe07a4a7b710 else 0) else (if j = 642 then 0x4b6a3bf29275c019526262aec0ea4b7aafc else 0)))) else (if j < 707 then (if j < 645 then (if j < 644 then (if j = 643 then 0x4ae7cb468e800018de835dad017a4f77f10 else 0) else (if j = 644 then 0x4d26faf692838018ae915eec21f24f76703 else 0)) else (if j < 654 then (if j = 645 then 0x566f6d8aa35cc36ae9b979eef00621896bd else 0) else (if j = 654 then 0x3c94a2f5c3e3a6057a3818953a61a3817ff else 0))) else (if j < 709 then (if j < 708 then (if j = 707 then 0x4e6abc526a75c019a25c67ef209e4283ad8 else 0) else (if j = 708 then 0x50654a827c874018c2ac61aae24e4f7aae7 else 0)) else (if j < 710 then (if j = 709 then 0x4ba76afe68814018c2b85eed7172537bef6 else 0) else (if j = 710 then 0x432467eaaf8d801623aa502e91be6c6c338 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 249 then (if j < 162 then (if j < 127 then (if j < 119 then (if j < 117 then (if j < 114 then (if j = 113 then 0x803ff2bb141ca689ced945f2a27224b1a16 else 0) else (if j = 114 then 0x803ff2333b246f69664148f1124e13b522e else 0)) else (if j < 118 then (if j = 117 then 0x803ff3af5a399ea8f29940f3a1f23caf22e else 0) else (if j = 118 then 0x803ff4ef6519604822d93ff3a26a3daca1e else 0))) else (if j < 124 then (if j < 122 then (if j = 119 then 0x803ff3bb9634a4a7d6564432521633ad63e else 0) else (if j = 122 then 0x803eb43aed006b1a6aa0473132e620b1a10 else 0)) else (if j < 125 then (if j = 124 then 0x803ff2eb4b2729ba62164671622e26b2a33 else 0) else (if j = 125 then 0x803ff5cf510a64396a5f3cf2f25a3db1228 else 0)))) else (if j < 146 then (if j < 142 then (if j < 140 then (if j = 127 then 0x803ff3c3781569f8de594731228629aee2b else 0) else (if j = 140 then 0x8000185e6c8d5a59056085e3f6f605831da else 0)) else (if j < 143 then (if j = 142 then 0x800016c24c9e15f7da327fa56ac8f46ea54 else 0) else (if j = 143 then 0x800015de349296291a637e25ab0cde6ba64 else 0))) else (if j < 157 then (if j < 151 then (if j = 146 then 0x800018325995593815ad86a4d756007b5d5 else 0) else (if j = 151 then 0x8000172e159756387e4281a4dad4fb6ba55 else 0)) else (if j < 158 then (if j = 157 then 0x80001662364860385ef959e4d53e20bb5f0 else 0) else (if j = 158 then 0x80001562395aa288e6a75b24c50a31b75f7 else 0))))) else (if j < 201 then (if j < 196 then (if j < 165 then (if j < 163 then (if j = 162 then 0x800015b6525a21283ebd5b25251623b79fb else 0) else (if j = 163 then 0x800015f6195a222812df5e24652224b75f9 else 0)) else (if j < 168 then (if j = 165 then 0x800019ca793edd67da486ce5f50603a4614 else 0) else (if j = 168 then 0x8000196ed323df17b65e7264f47e01a9e1b else 0))) else (if j < 199 then (if j < 197 then (if j = 196 then 0x8000162a79a211e90e0c7de5ab38e16fe4b else 0) else (if j = 197 then 0x8000152e45a5d988b60e7c256b1cd874256 else 0)) else (if j < 200 then (if j = 199 then 0x8000147a4598979a5a2c7be5db6cc27125c else 0) else (if j = 200 then 0x8000158e06991b5932337de51b00df7025f else 0)))) else (if j < 222 then (if j < 205 then (if j < 204 then (if j = 201 then 0x8000164e71885329d2337fa66af4e26c650 else 0) else (if j = 204 then 0x800015921a86d58ab6687e657b50d269a66 else 0)) else (if j < 221 then (if j = 205 then 0x80001736669311f9061e81a5cadcf86ba47 else 0) else (if j = 221 then 0x8000194eb55520b8717976dda4ea01c49fa else 0))) else (if j < 243 then (if j < 227 then (if j = 222 then 0x800019aec7452328cd51745df4ce0ac81ef else 0) else (if j = 227 then 0x80001b8acd5b97c89d3c801dd49e06c59db else 0)) else (if j < 244 then (if j = 243 then 0x800019eab0411e672e1b6ea584f9f8a521e else 0) else (if j < 247 then (if j = 244 then 0x8000195a9447a046f6306ee5851205a2a15 else 0) else (if j = 247 then 0x80001aaaa33322465a24706534f5fba6616 else 0))))))) else (if j < 535 then (if j < 518 then (if j < 264 then (if j < 254 then (if j < 252 then (if j = 249 then 0x80001a4ef52c9de6963c73a5a479eea722a else 0) else (if j = 252 then 0x80001a5e2c472207aa0f6a64f56e0ba5a07 else 0)) else (if j < 259 then (if j = 254 then 0x80001b2e1835a187664f6ba5f53e05a5a04 else 0) else (if j = 259 then 0x80001be66434e145a24d70a714f6049fa0b else 0))) else (if j < 511 then (if j < 292 then (if j = 264 then 0x80001c1a68356005027473a8148e0f9ea00 else 0) else (if j = 292 then 0x803ffc8d9a8323fa04782a28a8163e5f30b else 0)) else (if j < 512 then (if j = 511 then 0x800018ddec5a6b88d1878d9f26369d97152 else 0) else (if j = 512 then 0x800017de2158ef9abcdb8e20164e9b94949 else 0)))) else (if j < 524 then (if j < 522 then (if j < 520 then (if j = 518 then 0x80001925d15c3227517f8ade4602b49815b else 0) else (if j = 520 then 0x8031a3d7ff831a594d158b2f08f57c71975 else 0)) else (if j < 523 then (if j = 522 then 0x8033549bff839cb8ecd48bf0293d5f7156a else 0) else (if j = 523 then 0x803413cfff7f5ce8f1158cb1794d5d71552 else 0))) else (if j < 526 then (if j < 525 then (if j = 524 then 0x803493bbff8f5e1848ee8c31691d5771962 else 0) else (if j = 525 then 0x803373d7ff861a28e5278cf069416c71556 else 0)) else (if j < 534 then (if j = 526 then 0x8036d49bff895f17f8d38cf2997d4074542 else 0) else (if j = 534 then 0x803ffcc5dd870b66ae733260c8f6dd971b1 else 0))))) else (if j < 588 then (if j < 550 then (if j < 547 then (if j < 544 then (if j = 535 then 0x803ffdb9fc98ca255e3634a0a8d6d69ed99 else 0) else (if j = 544 then 0x803ffc495a93959772103621586acf9d5ae else 0)) else (if j < 549 then (if j = 547 then 0x803ffe8dc3878d753256332248a6c2a2198 else 0) else (if j = 549 then 0x803ffd41b395cfa63a1b38a26826c1ab97c else 0))) else (if j < 574 then (if j < 569 then (if j = 550 then 0x803ffd7da48b09c7126f35622846dea1192 else 0) else (if j = 569 then 0x80001612fd9a1598e97e4a1a987dc094ef3 else 0)) else (if j < 586 then (if j = 574 then 0x800015eafd9e9a37e16e48dc18a1ce8a6f2 else 0) else (if j = 586 then 0x80001831f559eb4be4e990dfa62e9d97d3e else 0)))) else (if j < 678 then (if j < 594 then (if j < 591 then (if j = 588 then 0x8000174a3058ed9d4c6d916056469c95937 else 0) else (if j = 591 then 0x800018d1c957f2d9c1068ddea5eab999946 else 0)) else (if j < 600 then (if j = 594 then 0x80001919874fea18424189de15e6c29d147 else 0) else (if j = 600 then 0x803613afff931e47d0fe8d72c959477014e else 0))) else (if j < 682 then (if j < 681 then (if j = 678 then 0x8037f7fb36005f6d6d7887d3a6cd44fc1cb else 0) else (if j = 681 then 0x8037350f093b1afe198d8453569965ffdb9 else 0)) else (if j < 685 then (if j = 682 then 0x8038132f0653d89e65b68113768d7effdae else 0) else (if j < 714 then (if j = 685 then 0x8037e43ed34dd87e49c78053968978ffdb5 else 0) else (if j = 714 then 0x8038fc860602e18c91978494168939ffddd else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 98 oHint uHint (98+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 98 oHint uHint (98+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 98 oHint uHint (98+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 98 oHint uHint (98+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 98 oHint uHint (98+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 98 oHint uHint (98+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 98 oHint uHint (98+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 98 oHint uHint (98+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 98 oHint uHint (98+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 98 oHint uHint (98+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 98 oHint uHint (98+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 98 oHint uHint (98+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 98 oHint uHint (98+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 98 oHint uHint (98+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 98 oHint uHint (98+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 98 oHint uHint (98+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 98 oHint uHint (98+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 98 oHint uHint (98+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 98 oHint uHint (98+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 98 oHint uHint (98+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 98 oHint uHint (98+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 98 oHint uHint (98+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 98 oHint uHint (98+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 98 oHint uHint (98+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 98 oHint uHint (98+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 98 oHint uHint (98+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 98 oHint uHint (98+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 98 oHint uHint (98+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 98 oHint uHint (98+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 98 oHint uHint (98+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 98 oHint uHint (98+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 98 oHint uHint (98+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 98 oHint uHint (98+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 98 oHint uHint (98+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 98 oHint uHint (98+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 98 oHint uHint (98+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 98 oHint uHint (98+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 98 oHint uHint (98+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 98 oHint uHint (98+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 98 oHint uHint (98+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 98 oHint uHint (98+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 98 oHint uHint (98+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 98 oHint uHint (98+k)) 672 13 := by
  decide +kernel


theorem checked : Rows 98 99 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 (append_segment pass256 pass272)) (append_segment pass288 (append_segment pass304 pass320))))) (append_segment (append_segment (append_segment (append_segment pass336 pass352) (append_segment pass368 (append_segment pass384 pass400))) (append_segment (append_segment pass416 (append_segment pass432 pass448)) (append_segment pass464 (append_segment pass480 pass496)))) (append_segment (append_segment (append_segment pass512 pass528) (append_segment pass544 (append_segment pass560 pass576))) (append_segment (append_segment pass592 (append_segment pass608 pass624)) (append_segment pass640 (append_segment pass656 pass672))))))

end Row098

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
