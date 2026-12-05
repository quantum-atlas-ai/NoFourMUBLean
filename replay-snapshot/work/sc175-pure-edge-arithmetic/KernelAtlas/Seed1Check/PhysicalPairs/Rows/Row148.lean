import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row148

private def oHint (j : Nat) : Nat := (if j < 451 then (if j < 358 then (if j < 193 then (if j < 191 then (if j < 190 then (if j = 189 then 0xa32e8a39a720920ffe37da5f57815f9d103 else 0) else (if j = 190 then 0xa5b00ac1a02fcdaffe26e15f17415da6cd6 else 0)) else (if j < 192 then (if j = 191 then 0x9eb019b16f29d3fffe4ed821073d52a54ef else 0) else (if j = 192 then 0xa2aefa2da029913ffe29dca0777559a08e2 else 0))) else (if j < 356 then (if j < 194 then (if j = 193 then 0xa2f14a017833504ffe47dfa1074d53a9cb8 else 0) else (if j = 194 then 0x9f309ac1a42250bffe28de5fb73d46a9ce4 else 0)) else (if j < 357 then (if j = 356 then 0x3699e7f38e2d2a38a4ef402d031e48ffd17 else 0) else (if j = 357 then 0x31d62747a73263a7d9883caca21a60ffd4e else 0)))) else (if j < 375 then (if j < 373 then (if j < 372 then (if j = 358 then 0x3597e6d7ab2b695a60bf402e530242ffd11 else 0) else (if j = 372 then 0x37d8988b822668a6699840ec02da57ffd20 else 0)) else (if j < 374 then (if j = 373 then 0x36d657c3992f61b6b9e940ea722a67ffd53 else 0) else (if j = 374 then 0x34d4d77faf2169d791653aad028271ffd28 else 0))) else (if j < 442 then (if j < 441 then (if j = 375 then 0x33d3e7e3af1e2a768d8e32ebe22a8effd4f else 0) else (if j = 441 then 0x385717db7329611811d741e9d2d64fffd48 else 0)) else (if j < 449 then (if j = 442 then 0x3414470ba136d9477a4942ea81ba5affd71 else 0) else (if j < 450 then (if j = 449 then 0x3810a78fdb1de66641ca31a8a17ebeffd82 else 0) else (if j = 450 then 0x3612f7ab9d1e639735f23769a2367fffd6c else 0)))))) else (if j < 744 then (if j < 455 then (if j < 453 then (if j < 452 then (if j = 451 then 0x38d3275fb62a9f86de123ee8d1c681ffd72 else 0) else (if j = 452 then 0x3955a85b891ba7c6c5be396982aa7cffd4c else 0)) else (if j < 454 then (if j = 453 then 0x38d3b813b9212695bddf3b2a920a90ffd47 else 0) else (if j = 454 then 0x338e773beb1a26e5f9e92cea9132c2ffd83 else 0))) else (if j < 742 then (if j < 741 then (if j = 455 then 0x394d4703f218e3a6c1f53067a12acaffd9e else 0) else (if j = 741 then 0xf4e1c3d59afd3ff52c3c7a44af1bdf1d5cf else 0)) else (if j < 743 then (if j = 742 then 0xf561b48964fffe55704282035e4ff01a5f2 else 0) else (if j = 743 then 0xeea43459c4edbff5b80b74c57effbf215ec else 0)))) else (if j < 757 then (if j < 753 then (if j < 752 then (if j = 744 then 0xf3a344b570fffde494677ac55ea3e229da6 else 0) else (if j = 752 then 0xe920d405caef3c96e00184440dcbb41fa26 else 0)) else (if j < 755 then (if j = 753 then 0xd76144ae03d53987bc017ec85d0b652ee34 else 0) else (if j = 755 then 0xe6e19475cce67be724018a42dd8f951f652 else 0))) else (if j < 759 then (if j < 758 then (if j = 757 then 0xec62e391f4edbea6440182031ecb9b20a14 else 0) else (if j = 758 then 0xf862b3f57fffff549c7285024f3bd21b1d9 else 0)) else (if j < 761 then (if j = 759 then 0xf4e443f1c8f93e95e00188401eb7c71da10 else 0) else (if j < 762 then (if j = 761 then 0xcb61a5162bc7f5e8680184492c43243f240 else 0) else (if j = 762 then 0xc9e0350e35c1731964018f06fbaf134066b else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 444 then (if j < 310 then (if j < 284 then (if j < 279 then (if j < 251 then (if j < 241 then (if j = 220 then 0x8035a7dfff6adb25615468b866898295563 else 0) else (if j = 241 then 0x803ff57985d662b30ad5875e4249d9bfe91 else 0)) else (if j < 277 then (if j = 251 then 0x803ff177ecb8db05f9aa8e100d01a7452d3 else 0) else (if j = 277 then 0x8000192296994bc891d589e6d94a7060d28 else 0))) else (if j < 282 then (if j < 280 then (if j = 279 then 0x8000195a709a9cc585a08d66e8e2615ed47 else 0) else (if j = 280 then 0x8000189e84a052b8299987e6b962725cd38 else 0)) else (if j < 283 then (if j = 282 then 0x800019f66493deb431d6912718765662d49 else 0) else (if j = 283 then 0x80001a0e928e1bf53da290e818ba5d5dd39 else 0)))) else (if j < 302 then (if j < 291 then (if j < 285 then (if j = 284 then 0x800019c271986594714b91e7187e595c15d else 0) else (if j = 285 then 0x80001aa67b992a12853899e7a80a485c15f else 0)) else (if j < 300 then (if j = 291 then 0x80001a3e6e912054f17c93e7189e575d54a else 0) else (if j = 300 then 0x800016895b95d6f77b607997094e7c3c6f5 else 0))) else (if j < 307 then (if j < 306 then (if j = 302 then 0x8000170d7e895a56b34a7a97291e7a3e6f4 else 0) else (if j = 306 then 0x800016314e9b8cb8c7c079169932813ab09 else 0)) else (if j < 309 then (if j = 307 then 0x800fd4e60c9e4e8ffd5a765b589e575ee7e else 0) else (if j = 309 then 0x8000185297931308a5ab8667493a755e138 else 0))))) else (if j < 432 then (if j < 385 then (if j < 312 then (if j < 311 then (if j = 310 then 0x8000196ea2905eb6613d8da828ea6559944 else 0) else (if j = 311 then 0x80001966b893562a04bb85e6d9fe6665904 else 0)) else (if j < 384 then (if j = 312 then 0x80001946839a1f2665378d66f90a615b94a else 0) else (if j = 384 then 0x80001a15784d29c7ea339497d69a867822c else 0))) else (if j < 397 then (if j < 388 then (if j = 385 then 0x80001a199b5226b786459717b68a707aa35 else 0) else (if j = 388 then 0x800019c56d52e818ca2192d876ba817a61c else 0)) else (if j < 420 then (if j = 397 then 0x803ffba1a1609e06ae6ac42037d61c6d12a else 0) else (if j = 420 then 0x803ffa1d3f94ca47a76e961e42ad30ae724 else 0)))) else (if j < 436 then (if j < 434 then (if j < 433 then (if j = 432 then 0x80001932b6686616a95d8f98679ab436ad5 else 0) else (if j = 433 then 0x800018aec45ae875a9bf8b57b80ac032ad9 else 0)) else (if j < 435 then (if j = 434 then 0x80001992ac66e6f54d9d8e1737d6c5346d6 else 0) else (if j = 435 then 0x800018ee6469676679b28bd807dab8396c9 else 0))) else (if j < 438 then (if j < 437 then (if j = 436 then 0x800018aeb381e6a3c1c78b960816cb332df else 0) else (if j = 437 then 0x80001892987be445dda28d17a7d6b437ad4 else 0)) else (if j < 439 then (if j = 438 then 0x800019124b82645589c78c9727e2b63bac8 else 0) else (if j < 443 then (if j = 439 then 0x800018866d7466b535f089d6f826bc37ecf else 0) else (if j = 443 then 0x803ff66aa4b76286e1087ddae4c6c05172a else 0))))))) else (if j < 662 then (if j < 503 then (if j < 448 then (if j < 446 then (if j < 445 then (if j = 444 then 0x803ff68288d45ce7d8ca82dc246eba4eb2d else 0) else (if j = 445 then 0x803ff7029cc45c76c91d7f1c34a2c54ef1f else 0)) else (if j < 447 then (if j = 446 then 0x803ff67a2fd01d28790c875c146ab84df24 else 0) else (if j = 447 then 0x803ff7068fc2a02798c5835ab4eacd46331 else 0))) else (if j < 457 then (if j < 456 then (if j = 448 then 0x803ff63231e3dc08acd68d1b9462c448722 else 0) else (if j = 456 then 0x803ff77a5ad359a7e4f1891bd4b6cf43720 else 0)) else (if j < 467 then (if j = 457 then 0x803ff60e84d51d26d923865b847ad24d710 else 0) else (if j = 467 then 0x800019a97f56e547ea6c9697a676637ba43 else 0)))) else (if j < 516 then (if j < 505 then (if j < 504 then (if j = 503 then 0x803ff66647b0a3a79544829a94cebd5131f else 0) else (if j = 504 then 0x803ff6fa3cbbe0b83108881a94eecb45327 else 0)) else (if j < 506 then (if j = 505 then 0x803ff56e47c9e2479d3488da7492cb4ef15 else 0) else (if j = 506 then 0x803ff5faa0b96325d956819a14dad750f0b else 0))) else (if j < 592 then (if j < 589 then (if j = 516 then 0x800013ea2c94a97e106c529f07e639c6d7d else 0) else (if j = 589 then 0x800014320aa7240d94a851dfe8422bc496f else 0)) else (if j < 594 then (if j = 592 then 0x8000f329f5af632ffc514fde680e23d256f else 0) else (if j < 659 then (if j = 594 then 0x80001332189c68ee7c7f515ee7f233ccd6f else 0) else (if j = 659 then 0x80001762499bd686ae5d5d237981aa87e27 else 0)))))) else (if j < 675 then (if j < 666 then (if j < 664 then (if j < 663 then (if j = 662 then 0x8000186649ab91460e565ae3299d9f89e31 else 0) else (if j = 663 then 0x8000173245ac90f63e9f55e2d9b5ac8ae32 else 0)) else (if j < 665 then (if j = 664 then 0x8000184a65971795ea3a6323c9519a84636 else 0) else (if j = 665 then 0x800018a270a4d4b5fa0a5f23f981958922a else 0))) else (if j < 668 then (if j < 667 then (if j = 666 then 0x8000184a7fa85075ee4b5aa439859988e32 else 0) else (if j = 667 then 0x800018baa196d7454a0f64e4b9318685638 else 0)) else (if j < 669 then (if j = 668 then 0x8000177e83999906062560a459659487a2a else 0) else (if j = 669 then 0x800017264facd4a5429a5962a9a59d8a63b else 0)))) else (if j < 764 then (if j < 711 then (if j < 710 then (if j = 675 then 0x803c05ee5f4d3cc7bd3753dc884bff5517d else 0) else (if j = 710 then 0x803ff6f9a3e058a58e397b15bd75e344673 else 0)) else (if j < 763 then (if j = 711 then 0x80001b11734e684652729e5cc58a8757680 else 0) else (if j = 763 then 0x80001d49dc1ba97616419e1ba5c2905ae71 else 0))) else (if j < 769 then (if j < 765 then (if j = 764 then 0x80061e1e1e0068760a4b991c862e776165c else 0) else (if j = 765 then 0x80099e32330069060e27941c46866d6864a else 0)) else (if j < 772 then (if j = 769 then 0x80001cb1a32ca745fa869f1ce58a8955e82 else 0) else (if j < 775 then (if j = 772 then 0x80001bb9d62d2736ba619adbc5de865ae7b else 0) else (if j = 775 then 0x80001b65c044a7c5ae679adce58e855ba7c else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 148 oHint uHint (148+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 148 oHint uHint (148+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 148 oHint uHint (148+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 148 oHint uHint (148+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 148 oHint uHint (148+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 148 oHint uHint (148+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 148 oHint uHint (148+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 148 oHint uHint (148+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 148 oHint uHint (148+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 148 oHint uHint (148+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 148 oHint uHint (148+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 148 oHint uHint (148+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 148 oHint uHint (148+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 148 oHint uHint (148+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 148 oHint uHint (148+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 148 oHint uHint (148+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 148 oHint uHint (148+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 148 oHint uHint (148+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 148 oHint uHint (148+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 148 oHint uHint (148+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 148 oHint uHint (148+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 148 oHint uHint (148+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 148 oHint uHint (148+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 148 oHint uHint (148+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 148 oHint uHint (148+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 148 oHint uHint (148+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 148 oHint uHint (148+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 148 oHint uHint (148+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 148 oHint uHint (148+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 148 oHint uHint (148+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 148 oHint uHint (148+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 148 oHint uHint (148+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 148 oHint uHint (148+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 148 oHint uHint (148+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 148 oHint uHint (148+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 148 oHint uHint (148+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 148 oHint uHint (148+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 148 oHint uHint (148+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 148 oHint uHint (148+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 148 oHint uHint (148+k)) 624 11 := by
  decide +kernel


theorem checked : Rows 148 149 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 pass256) (append_segment pass272 (append_segment pass288 pass304))))) (append_segment (append_segment (append_segment (append_segment pass320 pass336) (append_segment pass352 (append_segment pass368 pass384))) (append_segment (append_segment pass400 pass416) (append_segment pass432 (append_segment pass448 pass464)))) (append_segment (append_segment (append_segment pass480 pass496) (append_segment pass512 (append_segment pass528 pass544))) (append_segment (append_segment pass560 pass576) (append_segment pass592 (append_segment pass608 pass624))))))

end Row148

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
