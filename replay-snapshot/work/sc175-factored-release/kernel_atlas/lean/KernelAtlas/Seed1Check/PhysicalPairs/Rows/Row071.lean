import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row071

private def oHint (j : Nat) : Nat := (if j < 491 then (if j < 213 then (if j < 210 then (if j < 208 then (if j = 207 then 0x7084c3dbc064c2b83f893e7b621188507ff else 0) else (if j < 209 then (if j = 208 then 0x72c4a427b26045a7a38e337cd28570547ff else 0) else (if j = 209 then 0x7284d3abc56f401833924afbe151a24ebe1 else 0))) else (if j < 211 then (if j = 210 then 0x7502c3b7d366823767b53c3f5165864dbff else 0) else (if j < 212 then (if j = 211 then 0x7842f417aa5f4477fb9c3d3c2219a0483ff else 0) else (if j = 212 then 0x7e8213bbb15f46272bc42dfff271804bffb else 0)))) else (if j < 487 then (if j < 214 then (if j = 213 then 0x7c8203e7c86ac01753c8443f80e5b347fe8 else 0) else (if j < 292 then (if j = 214 then 0x85c1f493a65b827737e12dbeb23db2467ff else 0) else (if j = 292 then 0x85c01457c557c5478b9a427f0199d1337fd else 0))) else (if j < 489 then (if j < 488 then (if j = 487 then 0xb99b686977ffe2660cd620d9ba273479a39 else 0) else (if j = 488 then 0xb6daf81d7fffe1c65cd927982a1b3b7e620 else 0)) else (if j < 490 then (if j = 489 then 0xb91c483965ffe1865cee2219f9c33c7aa3d else 0) else (if j = 490 then 0xbb1c18414fffe4c698bf2318ba3f4078e32 else 0))))) else (if j < 497 then (if j < 494 then (if j < 492 then (if j = 491 then 0xb89c579170ffe326a0e22718b9c35179a2c else 0) else (if j < 493 then (if j = 492 then 0xb95c37e167ffe0565d1525d8e9bb4e7ee1e else 0) else (if j = 493 then 0xbb9cc82d4affe2d674f121d89a1f467da27 else 0))) else (if j < 495 then (if j = 494 then 0xbd5ce7f14dffe2a65909209989ef577922a else 0) else (if j < 496 then (if j = 495 then 0xbc5c37cd59ffe4667ce124583a4f527921c else 0) else (if j = 496 then 0xbe9bc8754affe32628ef1f988a93477be1a else 0)))) else (if j < 500 then (if j < 498 then (if j = 497 then 0xba9bf79d5affe306b8f229572a2f587e608 else 0) else (if j < 499 then (if j = 498 then 0xbc9e17c12effe476c8f7231979c35577238 else 0) else (if j = 499 then 0xc01d78451fffe4a67cf71dd98a2f5077e32 else 0))) else (if j < 502 then (if j < 501 then (if j = 500 then 0xbe1da74d3dffe506d4fd255849f36e76e1c else 0) else (if j = 501 then 0xbe5d77b12affe5f6dce32457ba475e78e1d else 0)) else (if j < 510 then (if j = 502 then 0xbfdd87f123ffe3369d1a22587a23627c60f else 0) else (if j = 510 then 0xcaaba41a8e27b91c2d2f006ed2b38dc7dbb else 0))))))

private def uHint (j : Nat) : Nat := (if j < 325 then (if j < 249 then (if j < 168 then (if j < 135 then (if j < 95 then (if j < 91 then (if j = 89 then 0x800015ba745aed39a97750e59c954b9a984 else 0) else (if j < 92 then (if j = 91 then 0x8000163a3c5aed4a99545124bc8d599d57a else 0) else (if j = 92 then 0x8000169e6948ee59a58153648c9d5b9bd73 else 0))) else (if j < 133 then (if j < 108 then (if j = 95 then 0x800016427150f01a25344f24eccd559d173 else 0) else (if j = 108 then 0x8000156a3f71a86905d75a1e0852288f644 else 0)) else (if j < 134 then (if j = 133 then 0x8037661d635660cffdb03cd9a9e187e85d7 else 0) else (if j = 134 then 0x803786cd6b5bdf4ffd7c3b5939e580ec5da else 0)))) else (if j < 138 then (if j < 136 then (if j = 135 then 0x8036d6399e589c5ffdac3cd959b18ee71e4 else 0) else (if j < 137 then (if j = 136 then 0x8036b5d1904ddeeffdd94199b9a18ee19e6 else 0) else (if j = 137 then 0x803825e93f61e12ffdac3f59b99183eb1d9 else 0))) else (if j < 166 then (if j < 165 then (if j = 138 then 0x8037b62d77649d7ffd933e19396982ee5e3 else 0) else (if j = 165 then 0x800018f8e96ba2e942a93868a5c601a4695 else 0)) else (if j < 167 then (if j = 166 then 0x8000174d7858e519a6933327c61613a5e8b else 0) else (if j = 167 then 0x800015a1a569657a865538e6f5fa23a926d else 0))))) else (if j < 242 then (if j < 191 then (if j < 189 then (if j = 168 then 0x800014861f4fa76aaa603526362637aa262 else 0) else (if j < 190 then (if j = 189 then 0x8036d6c5934cde7ffda33f9959d988e31e5 else 0) else (if j = 190 then 0x803766c99c5b5bcffd893e99199986e85eb else 0))) else (if j < 193 then (if j < 192 then (if j = 191 then 0x803836095158e0fffdbb42d9897981e7de3 else 0) else (if j = 192 then 0x8037267989529eeffda03f18d9b584e9de1 else 0)) else (if j < 194 then (if j = 193 then 0x8037d5bd825d9dfffdba4598e92590e89e3 else 0) else (if j = 194 then 0x803796dd96501dcffd984358a98585e71ea else 0)))) else (if j < 245 then (if j < 243 then (if j = 242 then 0x80001b108571a267d6d0396945c1f69fea5 else 0) else (if j < 244 then (if j = 243 then 0x800017a1706e234956633aa7c62a0ba3a79 else 0) else (if j = 244 then 0x8000176d437064d93e833867b60e11a2e86 else 0))) else (if j < 247 then (if j < 246 then (if j = 245 then 0x80001991265c22c8aaaa34a8a625ffa3293 else 0) else (if j = 246 then 0x8000166dfb482669b67333a6e66222a6272 else 0)) else (if j < 248 then (if j = 247 then 0x800016b19f6226798a5f35e7264622a4675 else 0) else (if j = 248 then 0x800014c9fe64a66a723b3b26362e36a7257 else 0)))))) else (if j < 281 then (if j < 259 then (if j < 254 then (if j < 250 then (if j = 249 then 0x8000160a055d64b9c6473ba6a66224a4a5c else 0) else (if j < 252 then (if j = 250 then 0x800016b5b853a67a1e5b33a7363223a8a70 else 0) else (if j = 252 then 0x800018b0d46e65e9928137a855d611a4a89 else 0))) else (if j < 256 then (if j < 255 then (if j = 254 then 0x80001a606a66a5790ec533e905ba07a36a1 else 0) else (if j = 255 then 0x80001940ec5d26796e8832a8760611a5a89 else 0)) else (if j < 258 then (if j = 256 then 0x80001cb4515de1b7b2fb3529f5c1f0a0eac else 0) else (if j = 258 then 0x80001b0c8253a608eecb2f2915f209a42a1 else 0)))) else (if j < 263 then (if j < 261 then (if j = 259 then 0x800019a11b636487fea53ee835c21899a94 else 0) else (if j < 262 then (if j = 261 then 0x800018bd874c6558fe7e3267f6660ea4680 else 0) else (if j = 262 then 0x80001669f8482849d2523d26260a4ba025e else 0))) else (if j < 278 then (if j < 264 then (if j = 263 then 0x80001c6ca344e517fed631a9660a00a0e9e else 0) else (if j = 264 then 0x800017021e45a6a88a7c42a7859a3394e92 else 0)) else (if j < 279 then (if j = 278 then 0x8000172e42860f2be9f85d2969911baf1b5 else 0) else (if j = 279 then 0x800017963b92111b05ce5b29b9f118abdb2 else 0))))) else (if j < 312 then (if j < 284 then (if j < 282 then (if j = 281 then 0x80001969c49319c911bc7127f95544a2d97 else 0) else (if j < 283 then (if j = 282 then 0x8000182e368a1419cdea5fa8c9e526aa1ac else 0) else (if j = 283 then 0x800018966c7c4deb65ce5fea19b504ad1b7 else 0))) else (if j < 310 then (if j < 291 then (if j = 284 then 0x800017e6288c17aa49a861e939c11fa65bc else 0) else (if j = 291 then 0x800018ee378112bb21a0632929b903ac1bf else 0)) else (if j < 311 then (if j = 310 then 0x800017fa727cce2c81a25e2b0988f9ac1c8 else 0) else (if j = 311 then 0x80001a1e717a870dd14370aa08dd1ea81a5 else 0)))) else (if j < 320 then (if j < 317 then (if j < 314 then (if j = 312 then 0x800017ca408e117c1d7f5faa39ad08aa1c1 else 0) else (if j = 314 then 0x8033a56a5a83929ffd1b8f59d7a24c6ae45 else 0)) else (if j < 319 then (if j = 317 then 0x8039e4861a91955ffd2c945847ba5e65e45 else 0) else (if j = 319 then 0x803204fe748351dffd278b59d7de556de30 else 0))) else (if j < 323 then (if j < 322 then (if j = 320 then 0x803ff3ea5381545fdd76925568666c63a4b else 0) else (if j = 322 then 0x803ff411ec97979e799995d678326f63e34 else 0)) else (if j < 324 then (if j = 323 then 0x803f155e2f9492affcff8f5767e28261e47 else 0) else (if j = 324 then 0x8039c3762694d57ffd539257b8126a6762b else 0))))))) else (if j < 591 then (if j < 513 then (if j < 389 then (if j < 330 then (if j < 327 then (if j = 325 then 0x803ff4c26389506f0d7f8b55587a8b67236 else 0) else (if j < 328 then (if j = 327 then 0x803ff3e9d2a5d5ee49aa93d6883a8b65615 else 0) else (if j = 328 then 0x803cc4da359ccfbffd268d9717ee9167a2a else 0))) else (if j < 369 then (if j < 368 then (if j = 330 then 0x8032a4324d9293effd1f8d59c7de626d61c else 0) else (if j = 368 then 0x800018d58e5b9f19f6637518c9017fa0660 else 0)) else (if j < 370 then (if j = 369 then 0x800019d1575a5da99695751979515f9ca70 else 0) else (if j = 370 then 0x800019d925659e793aa3731a995d529aa79 else 0)))) else (if j < 418 then (if j < 395 then (if j = 389 then 0x803ff349de901697b7b8a0a717222c86500 else 0) else (if j < 417 then (if j = 395 then 0x803ff34de6a7da05c393a365b6f24085906 else 0) else (if j = 417 then 0x803ff3864e98cf1f31b08d54988a9b6a218 else 0))) else (if j < 511 then (if j < 419 then (if j = 418 then 0x803c839a6d8e903ffd709395f84aa460618 else 0) else (if j = 419 then 0x803fb33214a512dffd5c9056386ea46220e else 0)) else (if j < 512 then (if j = 511 then 0x803b98ab3f61a1e006f02b7c66854685295 else 0) else (if j = 512 then 0x803e16f7a05d2e2211c7347ff6213b7ee7a else 0))))) else (if j < 536 then (if j < 516 then (if j < 514 then (if j = 513 then 0x803b69ab095f92b007dd23bad68d52876b4 else 0) else (if j < 515 then (if j = 514 then 0x8038d992f76b0de057ff2b76d6796d88ab6 else 0) else (if j = 515 then 0x8037999eec5f1ba0077230f636b16d882a3 else 0))) else (if j < 518 then (if j < 517 then (if j = 516 then 0x803c39172d4f256006f829bc667947852a0 else 0) else (if j = 517 then 0x8038a94afe5a2380070c2df8e69558872a6 else 0)) else (if j < 519 then (if j = 518 then 0x80399873336529a0067f35ba0665548568d else 0) else (if j = 519 then 0x803849d6f860d42007c92b356691738a2be else 0)))) else (if j < 585 then (if j < 576 then (if j = 536 then 0x803ff40af1c7a13495b813e76df96e80e4b else 0) else (if j < 584 then (if j = 576 then 0x803d0617ea602a5720a52c3ff931267560c else 0) else (if j = 584 then 0x803d16ab8072155582552cbff659377fa87 else 0))) else (if j < 588 then (if j < 586 then (if j = 585 then 0x803eb83b366b4ac2c3ac1fbff6553283aad else 0) else (if j = 586 then 0x803d48136a5722722e8125bff6893181697 else 0)) else (if j < 589 then (if j = 588 then 0x803c7663b356acb4b96039fff631407a26d else 0) else (if j = 589 then 0x803858b2e177075273ff2f78666d6585aa4 else 0)))))) else (if j < 678 then (if j < 631 then (if j < 596 then (if j < 594 then (if j = 591 then 0x803d983774552c50b23828bff63131826a0 else 0) else (if j < 595 then (if j = 594 then 0x803e89272557989007a5207ee6353984aba else 0) else (if j = 595 then 0x8039294ada650f910bff26f9166d5b876c0 else 0))) else (if j < 598 then (if j < 597 then (if j = 596 then 0x80372916f26a9ab007703376e6856787aa0 else 0) else (if j = 597 then 0x8038c8eeff6260a0072f347896515f85e9e else 0)) else (if j < 630 then (if j = 598 then 0x803b09e2ef5d915027ff2378a6556289acb else 0) else (if j = 630 then 0x8000184e4f5721851aea81ab2565fa5ee7a else 0)))) else (if j < 674 then (if j < 672 then (if j = 631 then 0x8000192a5242e505ea9586aae576025aa6f else 0) else (if j < 673 then (if j = 672 then 0x80001872dc48d5880e89381fbdb1039b64d else 0) else (if j = 673 then 0x80001aead6379ab6824e3de10dd4fb94a37 else 0))) else (if j < 676 then (if j < 675 then (if j = 674 then 0x800018a2e85295d74e7936a07dd0fa9aa4a else 0) else (if j = 675 then 0x800018a6a8571917b65a3d206d491298243 else 0)) else (if j < 677 then (if j = 676 then 0x8000173ed75c526882a1319f5db1039f25f else 0) else (if j = 677 then 0x80001966f242d517528734606e14f299a4e else 0))))) else (if j < 685 then (if j < 681 then (if j < 679 then (if j = 678 then 0x80001c56b6285c962e4a40213dc4ff92235 else 0) else (if j < 680 then (if j = 679 then 0x80001972b0469857aa6d3aa05d890997e48 else 0) else (if j = 680 then 0x80001aaacd3697070a8235e0ce04f796e4c else 0))) else (if j < 683 then (if j < 682 then (if j = 681 then 0x80001986c74f98d6de5c39212db10196a44 else 0) else (if j = 682 then 0x800017769d6856482a7837600d3d139be54 else 0)) else (if j < 684 then (if j = 683 then 0x800017a6d4631367da8c30a05dc4fe9ca5c else 0) else (if j = 684 then 0x80001d0279225c766e643f612d95089223c else 0)))) else (if j < 714 then (if j < 710 then (if j < 687 then (if j = 685 then 0x8000180ea55d15582e8634602d790b9b659 else 0) else (if j = 687 then 0x8000169e8878d3d88a8f321fdd25179ea65 else 0)) else (if j < 713 then (if j = 710 then 0x803ff91d31b3614781bf2967dd71a169240 else 0) else (if j = 713 then 0x80001b6e9740da661e663961cdc0ff93a42 else 0))) else (if j < 716 then (if j < 715 then (if j = 714 then 0x80001f663a0fe0158a5745e18d5d188d22c else 0) else (if j = 715 then 0x800017e69c6713a816922f60bd91079b663 else 0)) else (if j < 718 then (if j = 716 then 0x8000192685581717ce7336a0bd6d1298e4d else 0) else (if j = 718 then 0x800019be5d5757e77a8236a15d511196e53 else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 71 oHint uHint (71+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 71 oHint uHint (71+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 71 oHint uHint (71+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 71 oHint uHint (71+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 71 oHint uHint (71+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 71 oHint uHint (71+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 71 oHint uHint (71+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 71 oHint uHint (71+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 71 oHint uHint (71+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 71 oHint uHint (71+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 71 oHint uHint (71+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 71 oHint uHint (71+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 71 oHint uHint (71+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 71 oHint uHint (71+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 71 oHint uHint (71+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 71 oHint uHint (71+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 71 oHint uHint (71+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 71 oHint uHint (71+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 71 oHint uHint (71+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 71 oHint uHint (71+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 71 oHint uHint (71+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 71 oHint uHint (71+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 71 oHint uHint (71+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 71 oHint uHint (71+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 71 oHint uHint (71+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 71 oHint uHint (71+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 71 oHint uHint (71+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 71 oHint uHint (71+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 71 oHint uHint (71+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 71 oHint uHint (71+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 71 oHint uHint (71+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 71 oHint uHint (71+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 71 oHint uHint (71+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 71 oHint uHint (71+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 71 oHint uHint (71+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 71 oHint uHint (71+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 71 oHint uHint (71+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 71 oHint uHint (71+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 71 oHint uHint (71+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 71 oHint uHint (71+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 71 oHint uHint (71+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 71 oHint uHint (71+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 71 oHint uHint (71+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 71 oHint uHint (71+k)) 688 16 := by
  decide +kernel


private theorem pass704 :
    segment (fun k => checkPair 71 oHint uHint (71+k)) 704 8 := by
  decide +kernel


theorem checked : Rows 71 72 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 pass192) (append_segment pass208 (append_segment pass224 pass240))) (append_segment (append_segment pass256 (append_segment pass272 pass288)) (append_segment pass304 (append_segment pass320 pass336))))) (append_segment (append_segment (append_segment (append_segment pass352 pass368) (append_segment pass384 (append_segment pass400 pass416))) (append_segment (append_segment pass432 (append_segment pass448 pass464)) (append_segment pass480 (append_segment pass496 pass512)))) (append_segment (append_segment (append_segment pass528 (append_segment pass544 pass560)) (append_segment pass576 (append_segment pass592 pass608))) (append_segment (append_segment pass624 (append_segment pass640 pass656)) (append_segment pass672 (append_segment pass688 pass704))))))

end Row071

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
