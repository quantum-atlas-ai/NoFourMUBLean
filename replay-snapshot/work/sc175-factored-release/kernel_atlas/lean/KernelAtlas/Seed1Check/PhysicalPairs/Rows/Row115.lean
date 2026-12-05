import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row115

private def oHint (j : Nat) : Nat := (if j < 436 then (if j < 410 then (if j < 406 then (if j < 404 then (if j = 403 then 0x4beb4801c0e1e9f570cb441be9f3ff415a5 else 0) else (if j < 405 then (if j = 404 then 0x4beca7f5d2e82a752cae3ddd59bbff401b8 else 0) else (if j = 405 then 0x46ab583db5e5e805c0c3401bca37ff3b9b9 else 0))) else (if j < 408 then (if j < 407 then (if j = 406 then 0x462c5865baeba9e52ca5379d5a33ff3b1c4 else 0) else (if j = 407 then 0x47eb2875a8e46ac548bc3d9c6a5fff3d9a8 else 0)) else (if j < 409 then (if j = 408 then 0x45e9f8ad93e2688594d9421ada9fff3d5a0 else 0) else (if j = 409 then 0x4a2b4805b1ec27a570d7409df9e7ff3a1ae else 0)))) else (if j < 413 then (if j < 411 then (if j = 410 then 0x4a2cd7f1c8f2a8552cb3389fd9afff381c6 else 0) else (if j < 412 then (if j = 411 then 0x446a988194efa6b584d33c1d9a5fff365b6 else 0) else (if j = 412 then 0x44a9986993eb24f600e943dbfa63ff375ac else 0))) else (if j < 415 then (if j < 414 then (if j = 413 then 0x3f69191170eba5c5f0d93d5b0b07ff365ae else 0) else (if j = 414 then 0x4669f84195e82785ecd941dcda53ff381a9 else 0)) else (if j < 428 then (if j = 415 then 0x47ebb81db1ebea9560a938df5a07ff375bb else 0) else (if j = 428 then 0x2aa53b88a5143b941373a48fd383e3007a1 else 0))))) else (if j < 664 then (if j < 660 then (if j < 440 then (if j = 436 then 0x28e3eb845227b8b4279fa4cf13a3e1007a7 else 0) else (if j < 659 then (if j = 440 then 0x2a20daf07d2bf7445b92a0d00373eb007a9 else 0) else (if j = 659 then 0x550f67879c6ccc3586a4372bf73de2283ff else 0))) else (if j < 662 then (if j < 661 then (if j = 660 then 0x5c8e884b9c5c8de59e9636ef4705cb243ff else 0) else (if j = 661 then 0x604e98036f6b4cb50ed039ad569dc8313ff else 0)) else (if j < 663 then (if j = 662 then 0x4d8f878bbf718ae4b2b92d2a67c9f62a7ff else 0) else (if j = 663 then 0x538f97639b740a84ded734ea5755df307ff else 0)))) else (if j < 667 then (if j < 665 then (if j = 664 then 0x54cf47efa8680ca4f2b131acc771de27fff else 0) else (if j < 666 then (if j = 665 then 0x518da7dfc7698b25568d2aed07860222fff else 0) else (if j = 666 then 0x4f4e07c3c769c9d516b9296d07d1f622bff else 0))) else (if j < 669 then (if j < 668 then (if j = 667 then 0x540da83fc75ecc34f2a928ef27a9e9203ff else 0) else (if j = 668 then 0x5b8d27f3a2644c75ba95322f26f9e423bff else 0)) else (if j < 670 then (if j = 669 then 0x5c8e47bb7a744af46af8342b76d9d636bff else 0) else (if j = 670 then 0x50cdb7477f7f0d52af2d21ec87b9ff2c7ff else 0))))))

private def uHint (j : Nat) : Nat := (if j < 278 then (if j < 157 then (if j < 139 then (if j < 135 then (if j < 133 then (if j < 129 then (if j = 128 then 0x8000188a7a7e59d9a1638b64d7e1fb63a09 else 0) else (if j = 129 then 0x8000183673919b68e54c8ba4d7f9f7669f9 else 0)) else (if j < 134 then (if j = 133 then 0x80001792248a16883a5899a4bb310c5be0d else 0) else (if j = 134 then 0x800018aa5297d5b6fe069aa4fad52c5d9fb else 0))) else (if j < 137 then (if j < 136 then (if j = 135 then 0x800017567b905018da3798259b890459e04 else 0) else (if j = 136 then 0x800016064a7ed43a5a6298656bb8e55b60d else 0)) else (if j < 138 then (if j = 137 then 0x800016ba149a5798ce2698241b90ff60603 else 0) else (if j = 138 then 0x8000175277a313d7c9f59624db6912619f7 else 0)))) else (if j < 152 then (if j < 141 then (if j < 140 then (if j = 139 then 0x80001492724f652a0e545ea735be4591a1a else 0) else (if j = 140 then 0x8000155e955c247975fd60a7262a308ca22 else 0)) else (if j < 148 then (if j = 141 then 0x8000140e7b64a6e97a2061e6d5de358d62b else 0) else (if j = 148 then 0x800015126b5a676872556126c5ee398ea22 else 0))) else (if j < 154 then (if j < 153 then (if j = 152 then 0x800018e6558b1a68399190a5882ded5f1f4 else 0) else (if j = 153 then 0x800018b26e9957670dc790a7888dcc56dff else 0)) else (if j < 155 then (if j = 154 then 0x80001996638f1566620c956888b1bb4f204 else 0) else (if j < 156 then (if j = 155 then 0x8000191237991a5695d79466d88dd7599e3 else 0) else (if j = 156 then 0x80001a3a228ad4d4b6a999a9f911aa46df5 else 0)))))) else (if j < 193 then (if j < 164 then (if j < 161 then (if j < 160 then (if j = 157 then 0x800019b230819785de6c95a8b8b9be4edfc else 0) else (if j = 160 then 0x800018d67888d7776ddc8f67e855cb56e0e else 0)) else (if j < 162 then (if j = 161 then 0x8000194a3f8adb46bddf94a6d851d95b9e9 else 0) else (if j = 162 then 0x800019364490d7b5a64793e918c1ba4f9f9 else 0))) else (if j < 190 then (if j < 189 then (if j = 164 then 0x800019ba329459356e2096a88871cc54de5 else 0) else (if j = 189 then 0x8000179e567fd3e982269b257b55065a9fd else 0)) else (if j < 191 then (if j = 190 then 0x800017828b95d06931e899257b95085cdf0 else 0) else (if j < 192 then (if j = 191 then 0x800015fa1b90583a261998647bc0ea619fe else 0) else (if j = 192 then 0x800017a2698d9648061198e5ab01125f1fe else 0))))) else (if j < 273 then (if j < 229 then (if j < 194 then (if j = 193 then 0x800015ca6c98d3f9961a9265db68fb639ff else 0) else (if j = 194 then 0x800017327b8a150985dd97e60b3108611f2 else 0)) else (if j < 272 then (if j = 229 then 0x80001c8677539c48a1328adb164e40ac59e else 0) else (if j = 272 then 0x8001385d59a5001d12bdb0571b38af76281 else 0))) else (if j < 275 then (if j < 274 then (if j = 273 then 0x80084795b29bc01dda88a3191a690775a72 else 0) else (if j = 274 then 0x800019b5659a0dd96a95b096cad0d07fe56 else 0)) else (if j < 276 then (if j = 275 then 0x80001899809988ab8e8cac973ad0d37ba6c else 0) else (if j < 277 then (if j = 276 then 0x8002a8196fa3401d969dacd79af8c377e7b else 0) else (if j = 277 then 0x800019957798079b2a85b1d64abcc77ee6b else 0))))))) else (if j < 512 then (if j < 291 then (if j < 282 then (if j < 280 then (if j < 279 then (if j = 278 then 0x80001949669352c95a7eabd7aa84e181e53 else 0) else (if j = 279 then 0x800019a5739bd7283a3bab97ea94ef85632 else 0)) else (if j < 281 then (if j = 280 then 0x800019317c9cce9a7a43ad175accda80a4f else 0) else (if j = 281 then 0x8000191d2fa1c8ab9696ab584a38cb82e70 else 0))) else (if j < 284 then (if j < 283 then (if j = 282 then 0x80001a1562981847466aad97aa78ef86e30 else 0) else (if j = 283 then 0x800019e59490d648523eacd74a4cff86235 else 0)) else (if j < 285 then (if j = 284 then 0x800019c9829cde773deaa898ba450a8ba13 else 0) else (if j = 285 then 0x80001a4987a02175e5dea898a9f12290dfc else 0)))) else (if j < 312 then (if j < 309 then (if j < 308 then (if j = 291 then 0x80001a595d971828222daf571a50e78a636 else 0) else (if j = 308 then 0x8002772d9c9e801e7287a757eabcdc77286 else 0)) else (if j < 310 then (if j = 309 then 0x800018c1a5904f8ade40a9179a70f47fe59 else 0) else (if j = 310 then 0x8000194db891594905e1a8183a311586a29 else 0))) else (if j < 387 then (if j < 385 then (if j = 312 then 0x800019818a9b98690de6a9584a58fb87e2f else 0) else (if j = 385 then 0x8000168d4d8ee7f81a4d5ecffbaa0c8b265 else 0)) else (if j < 397 then (if j = 387 then 0x800015dd729a6598f2175e8f7ba2198ca5c else 0) else (if j < 510 then (if j = 397 then 0x803ff5352d9e2af9ede251861e46388a65b else 0) else (if j = 510 then 0x803ffc7cda9d51ead1c3bc1f8672834c1c8 else 0)))))) else (if j < 588 then (if j < 519 then (if j < 516 then (if j < 515 then (if j = 512 then 0x800018567c5a222d708cad25b7ae287a4fc else 0) else (if j = 515 then 0x80001a364b5662c7c5b4abe317e9eb8652a else 0)) else (if j < 517 then (if j = 516 then 0x8000193e604f259a9d18ad6457be1881cff else 0) else (if j = 517 then 0x800019d2425965b99926aea397aa0983115 else 0))) else (if j < 558 then (if j < 555 then (if j = 519 then 0x80001a82465b1ed64230a921a825c78a151 else 0) else (if j = 555 then 0x800016b7489854d8314c5f584a39a67e6c8 else 0)) else (if j < 586 then (if j = 558 then 0x800015e30b9f5a079d735e995a45a67d6bd else 0) else (if j < 587 then (if j = 586 then 0x800017ee7563ddaf2c5cada4f786377d0f6 else 0) else (if j = 587 then 0x800ce6f6407f925ffcdf9b2347d62778967 else 0))))) else (if j < 617 then (if j < 609 then (if j < 591 then (if j = 588 then 0x8002678e7e62db7ffc5fab65479a3f794fb else 0) else (if j = 591 then 0x800018c2605f239cd887ae64c7822b7dd00 else 0)) else (if j < 611 then (if j = 609 then 0x80001849c98fe5c85d6aa1dfcbddc051585 else 0) else (if j = 611 then 0x800017ae2a956097e98a9f9ffbe1b555d87 else 0))) else (if j < 658 then (if j < 618 then (if j = 617 then 0x800018c1fb91a67665889a9f5b2de5561a0 else 0) else (if j = 618 then 0x800018a1d0b46167ad2f95a11b29d9565a1 else 0)) else (if j < 674 then (if j = 658 then 0x800017617f4a655c8a06936155fafd7f928 else 0) else (if j < 676 then (if j = 674 then 0x8000192943a7a4266602774f7a8a2893e0d else 0) else (if j = 676 then 0x800018d12f986307a62b74d02a4e199721d else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 115 oHint uHint (115+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 115 oHint uHint (115+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 115 oHint uHint (115+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 115 oHint uHint (115+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 115 oHint uHint (115+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 115 oHint uHint (115+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 115 oHint uHint (115+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 115 oHint uHint (115+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 115 oHint uHint (115+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 115 oHint uHint (115+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 115 oHint uHint (115+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 115 oHint uHint (115+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 115 oHint uHint (115+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 115 oHint uHint (115+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 115 oHint uHint (115+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 115 oHint uHint (115+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 115 oHint uHint (115+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 115 oHint uHint (115+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 115 oHint uHint (115+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 115 oHint uHint (115+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 115 oHint uHint (115+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 115 oHint uHint (115+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 115 oHint uHint (115+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 115 oHint uHint (115+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 115 oHint uHint (115+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 115 oHint uHint (115+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 115 oHint uHint (115+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 115 oHint uHint (115+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 115 oHint uHint (115+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 115 oHint uHint (115+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 115 oHint uHint (115+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 115 oHint uHint (115+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 115 oHint uHint (115+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 115 oHint uHint (115+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 115 oHint uHint (115+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 115 oHint uHint (115+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 115 oHint uHint (115+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 115 oHint uHint (115+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 115 oHint uHint (115+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 115 oHint uHint (115+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 115 oHint uHint (115+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 115 oHint uHint (115+k)) 656 12 := by
  decide +kernel


theorem checked : Rows 115 116 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 (append_segment pass256 pass272)) (append_segment pass288 (append_segment pass304 pass320))))) (append_segment (append_segment (append_segment (append_segment pass336 pass352) (append_segment pass368 (append_segment pass384 pass400))) (append_segment (append_segment pass416 pass432) (append_segment pass448 (append_segment pass464 pass480)))) (append_segment (append_segment (append_segment pass496 pass512) (append_segment pass528 (append_segment pass544 pass560))) (append_segment (append_segment pass576 (append_segment pass592 pass608)) (append_segment pass624 (append_segment pass640 pass656))))))

end Row115

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
