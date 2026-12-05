import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row133

private def oHint (j : Nat) : Nat := (if j < 743 then (if j < 147 then (if j < 144 then (if j < 140 then (if j = 139 then 0x5e2dbd321676944ab4e09697932558ffe19 else 0) else (if j < 141 then (if j = 140 then 0x5e2f5daa2779133a74cb9599c2ad4affe27 else 0) else (if j = 141 then 0x61ee9db21c7513c9dcff90db32d140ffe23 else 0))) else (if j < 145 then (if j = 144 then 0x5a6dcd2a087e533af0d99e56e2c155ffe22 else 0) else (if j < 146 then (if j = 145 then 0x566ced4dec7fd5fa20f1a21692b940ffe2e else 0) else (if j = 146 then 0x5cae3da60c7d92fa1cf29859d27d43ffe2d else 0)))) else (if j < 150 then (if j < 148 then (if j = 147 then 0x5b6ced75f07b151a0d049b1922d93affe1f else 0) else (if j < 149 then (if j = 148 then 0x5beddda20b7796795d049699d2d130ffe32 else 0) else (if j = 149 then 0x57ee2dcdf781d419e8eb9fd9c24530ffe32 else 0))) else (if j < 741 then (if j = 150 then 0x57eccdadda819439ad1d9f19827532ffe2b else 0) else (if j < 742 then (if j = 741 then 0x5a93e78f468a5892a6826424d2dd468cbff else 0) else (if j = 742 then 0x6152b7b71b8958a246be59e58311578c3ff else 0))))) else (if j < 756 then (if j < 753 then (if j < 744 then (if j = 743 then 0x5d52c797468e58d28a7360a4f2b14b90fff else 0) else (if j < 752 then (if j = 744 then 0x5d52b7f73188d831d6bc5e24e2fd568bbff else 0) else (if j = 752 then 0x60531703408ed9d2fe705e2632e1438dbff else 0))) else (if j < 754 then (if j = 753 then 0x605306cb5e92db2366235e2602d13f913ff else 0) else (if j < 755 then (if j = 754 then 0x6312b60364969a23b23d5ea782ad3c8dfff else 0) else (if j = 755 then 0x6791c707249498a2d292562762c5538e7ff else 0)))) else (if j < 759 then (if j < 757 then (if j = 756 then 0x66d1d66742949a13027b5a2842b1418d3ff else 0) else (if j < 758 then (if j = 757 then 0x5e92e6db5c92d843225f63e672793e8f3ff else 0) else (if j = 758 then 0x5ed2e79b2e8b96727ebf6125f2b5508a7ff else 0))) else (if j < 761 then (if j < 760 then (if j = 759 then 0x6191e7433b8e17728ea95f676281428dbff else 0) else (if j = 760 then 0x67d1d65352961ba37e3055a792e146903ff else 0)) else (if j < 762 then (if j = 761 then 0x6491f6337a9a1bd3adf25ba742a13f91fff else 0) else (if j = 762 then 0x6c51059b729959b4422152a942a949903ff else 0))))))

private def uHint (j : Nat) : Nat := (if j < 415 then (if j < 267 then (if j < 195 then (if j < 178 then (if j < 168 then (if j < 166 then (if j = 165 then 0x80001d5cc159a1e73694a85325765d74a9f else 0) else (if j < 167 then (if j = 166 then 0x80001d14f45262b71e8ba41275966b74ea6 else 0) else (if j = 167 then 0x80001af93663e2e83243a45375d25577a91 else 0))) else (if j < 172 then (if j = 168 then 0x80001ab9605b63981648a012f5e26178698 else 0) else (if j < 176 then (if j = 172 then 0x803ebffd515761e3066b4d6ab89551a9a02 else 0) else (if j = 176 then 0x803cbffd73389be436da596b073966a0e34 else 0)))) else (if j < 182 then (if j < 180 then (if j = 178 then 0x803ffe55a9435c35329f5469d78155a823e else 0) else (if j < 181 then (if j = 180 then 0x803ffec1b63d5ac4b2c650eb77116aa0658 else 0) else (if j = 181 then 0x803ffe05af355ee6227f512a77a56f9ce4b else 0))) else (if j < 185 then (if j < 184 then (if j = 182 then 0x803fff3931452134de9c59ebb7613ea1244 else 0) else (if j = 184 then 0x803ffce56958a135aa7a56acd6f55f94a6c else 0)) else (if j < 186 then (if j = 185 then 0x803ffe658949a245064d56a9c7b147a1255 else 0) else (if j = 186 then 0x803ffc6d5a6d1ff546835b6bc72d3ba4243 else 0))))) else (if j < 247 then (if j < 242 then (if j < 202 then (if j = 195 then 0x803ff3dac3c35809cd4271e201f9b78efb0 else 0) else (if j < 203 then (if j = 202 then 0x803ff4029fe3108ab11d7522b1b5b88cfae else 0) else (if j = 203 then 0x803ff21a81ef15ab2915796111a9c18f3a7 else 0))) else (if j < 243 then (if j = 242 then 0x80001eb8835e2325a6b6a793e5366a726a1 else 0) else (if j < 244 then (if j = 243 then 0x80001c69315f6237224ba65325ce5978289 else 0) else (if j = 244 then 0x80001c2cf867e3e69e78a3542576687429b else 0)))) else (if j < 254 then (if j < 250 then (if j = 247 then 0x80001c61176064e6ce4fa21305b66f76a92 else 0) else (if j < 252 then (if j = 250 then 0x80001d09124da3f7da40a55135ee667a28f else 0) else (if j = 252 then 0x80001da8935b25a75a64a89285826775a97 else 0))) else (if j < 264 then (if j < 259 then (if j = 254 then 0x80001f7022526556aab4a792853676722ad else 0) else (if j = 259 then 0x80001e7ce05364f54e8fa393e58a7c74e82 else 0)) else (if j < 266 then (if j = 264 then 0x80001c25e439a7b5be3fa25325e6887626a else 0) else (if j = 266 then 0x803ff592edac5a1994f46b22b235a78cfc8 else 0)))))) else (if j < 291 then (if j < 284 then (if j < 271 then (if j < 268 then (if j = 267 then 0x803ff55ed6a75999913569e401e58f953c5 else 0) else (if j < 269 then (if j = 268 then 0x803ff4c6c5ca945a55046de4119d98933c3 else 0) else (if j = 269 then 0x803ff5daa1b7d51a851471634201998b7c6 else 0))) else (if j < 281 then (if j = 271 then 0x803ff4368bb759aa9148716301b98d967bd else 0) else (if j < 283 then (if j = 281 then 0x8000154538a5dde92eb2595d57de0cca59f else 0) else (if j = 283 then 0x800016d5c18c9eb616e1681ad7aa0bb81e2 else 0)))) else (if j < 287 then (if j < 285 then (if j = 284 then 0x800015b5a2a32915b266659c87ddf9b89d3 else 0) else (if j < 286 then (if j = 285 then 0x800016e5b39b29d4b65e679bf7ee05b2dda else 0) else (if j = 286 then 0x803ff34ab6f0523b4cc171e32171a6937bc else 0))) else (if j < 289 then (if j < 288 then (if j = 287 then 0x803ff45a62d6928b71277463d1758f943b9 else 0) else (if j = 288 then 0x803ff3d6b6d717aaacd17361b1e9b08cbc0 else 0)) else (if j < 290 then (if j = 289 then 0x803ff4c685f30e2b88b976a2d1b1ab8abbb else 0) else (if j = 290 then 0x803ff5f687cb525b6cce70e491997f90bd1 else 0))))) else (if j < 315 then (if j < 310 then (if j < 292 then (if j = 291 then 0x8000171d8b8fa2562eba659ac7be11b6de7 else 0) else (if j < 306 then (if j = 292 then 0x80393ffd9a6ed6a82137e89d68497e3d5fe else 0) else (if j = 306 then 0x802d469a037c801e66cf8c2175415ba1292 else 0))) else (if j < 312 then (if j = 310 then 0x800015e1ea972496de40695cf7e1f9b61c4 else 0) else (if j < 313 then (if j = 312 then 0x80001585bda3e5f6f23864dd6809f5b9dbc else 0) else (if j = 313 then 0x800994a66f8ee32ff80167de37da0db59a3 else 0)))) else (if j < 399 then (if j < 318 then (if j = 315 then 0x800e4492838a206ffc336c5ef7d608abdb0 else 0) else (if j < 398 then (if j = 318 then 0x800534726290e87edc0166df184e10b3982 else 0) else (if j = 398 then 0x803575d9709d58d65f8267d505a614657ff else 0))) else (if j < 401 then (if j < 400 then (if j = 399 then 0x803565e19889da66b37a67d3f5de21633ff else 0) else (if j = 400 then 0x8035a5e57c829de6cf746913f5da15653ff else 0)) else (if j < 402 then (if j = 401 then 0x803555f994715d778f756a1316121f61bff else 0) else (if j = 402 then 0x8035f52189921a56ff876ad475be1961fff else 0))))))) else (if j < 592 then (if j < 484 then (if j < 477 then (if j < 425 then (if j < 423 then (if j = 415 then 0x8000160e5b53e6a9620e53a5f4f6659a649 else 0) else (if j < 424 then (if j = 423 then 0x803ffa1ddcbe17d2d674a3d771959cd5aa7 else 0) else (if j = 424 then 0x803ff8f9b5b35c933eaba0d8319188d72b7 else 0))) else (if j < 429 then (if j = 425 then 0x803ffab584aedca42e449e1721e5b0d2aa7 else 0) else (if j < 440 then (if j = 429 then 0x803ff8ed6fb7dba4ca8d9cd911bda6cfaaf else 0) else (if j = 440 then 0x803ff659c1d45b04728b906031f9c7cfe3c else 0)))) else (if j < 480 then (if j < 478 then (if j = 477 then 0x80358669548f99e6ff7c67d475da1364fff else 0) else (if j < 479 then (if j = 478 then 0x80361605638f9ba6bb7a685465d61464bff else 0) else (if j = 479 then 0x8035657d6c8ed907938a6bd485ca1461bff else 0))) else (if j < 482 then (if j < 481 then (if j = 480 then 0x803535e949859d47737d6b1475c60a653ff else 0) else (if j = 481 then 0x803685d9499f9976b383691515b60e64bff else 0)) else (if j < 483 then (if j = 482 then 0x80364651138f1c676f826a14b5d20665bff else 0) else (if j = 483 then 0x803645b57f779cb7d37d6b53660e1c607ff else 0))))) else (if j < 516 then (if j < 507 then (if j < 485 then (if j = 484 then 0x8035f6054d821a9803886b5405fa14617ff else 0) else (if j < 486 then (if j = 485 then 0x8036653d41931ba78f8c6cd4d5be0a62fff else 0) else (if j = 486 then 0x8036e5cd449757f78f8f6a94c5d211623ff else 0))) else (if j < 511 then (if j = 507 then 0x800018e2cc679e46b5c46921a51e5ebb5b5 else 0) else (if j < 512 then (if j = 511 then 0x800017a5799319a5eb3d7e52d7ba1058b7a else 0) else (if j = 512 then 0x80001759a58f63962a85819458121b5733b else 0)))) else (if j < 584 then (if j < 518 then (if j = 516 then 0x800017ed5b85de15236b7d92e77a1557f8d else 0) else (if j < 581 then (if j = 518 then 0x800017ed7e90a264ceed80d3d7fa1357753 else 0) else (if j = 581 then 0x800016bd98a0e35aa95985d5e869fb56f18 else 0))) else (if j < 587 then (if j < 586 then (if j = 584 then 0x8000155d68b247ed569f7b5257aa155a386 else 0) else (if j = 586 then 0x800017315998d79856e77f5357b21255f7a else 0)) else (if j < 591 then (if j = 587 then 0x800015559eae53bdc9a27f5488021557f44 else 0) else (if j = 591 then 0x800017c9569221d656bd81d467fe1453b53 else 0)))))) else (if j < 645 then (if j < 616 then (if j < 611 then (if j < 609 then (if j = 592 then 0x800016591ea7d1d85b767852e7ca105978a else 0) else (if j < 610 then (if j = 609 then 0x800019b9fd7ddeb8998f9c1c78998b80215 else 0) else (if j = 610 then 0x800018fe4a935727c9c4975ab8e9937be37 else 0))) else (if j < 612 then (if j = 611 then 0x800019663886599841ac99dba8b1917ee23 else 0) else (if j < 615 then (if j = 612 then 0x800018d61c9a96a91196961a08ed8d80a3b else 0) else (if j = 615 then 0x80001a12659116c7299b9b9b28a9887ba3b else 0)))) else (if j < 638 then (if j < 636 then (if j = 616 then 0x800019d6288b9bf849639adc489d7d7fe2a else 0) else (if j < 637 then (if j = 636 then 0x800018aa8d7665a6757c7aa2484d9c8ae1b else 0) else (if j = 637 then 0x8000191e7181a256f1637ce1f8a5a786e06 else 0))) else (if j < 640 then (if j < 639 then (if j = 638 then 0x800018faa56a69e7390c76e0b84dc78c215 else 0) else (if j = 639 then 0x8000186e8b656b1781357520a835c591e0c else 0)) else (if j < 642 then (if j = 640 then 0x8000195e6073a4c8352478e098a1d58b9ed else 0) else (if j = 642 then 0x8000190a5d7920b6a1cd7e6348559389608 else 0))))) else (if j < 654 then (if j < 649 then (if j < 646 then (if j = 645 then 0x8000197a8b6f636685877ca2f84da288a0c else 0) else (if j < 647 then (if j = 646 then 0x8000171147a9e7c945828b95e8a5f04ef1d else 0) else (if j = 647 then 0x800015bda69c244b8956835558260958727 else 0))) else (if j < 650 then (if j = 649 then 0x8000155db0a01e6d0d508154c822095a332 else 0) else (if j < 651 then (if j = 650 then 0x800016bd59a6e47a398889d5d879f74fb26 else 0) else (if j = 651 then 0x800017654fa864a8adc08cd608e5f04cf0d else 0)))) else (if j < 707 then (if j < 655 then (if j = 654 then 0x8000164578a8612b2d798714e895f953b26 else 0) else (if j < 657 then (if j = 655 then 0x80001581aaa4588d7d7c8254e83a0858b2d else 0) else (if j = 657 then 0x8000162169b096cd259486551869fd52f31 else 0))) else (if j < 751 then (if j < 711 then (if j = 707 then 0x800018368683e2560db77c239869868761c else 0) else (if j = 711 then 0x803816716782bb265da65cd417d7ff625c9 else 0)) else (if j < 775 then (if j = 751 then 0x8033bdb40179b2056a2c63d7f96b63601ab else 0) else (if j = 775 then 0x8037e66dce737a56199b5cd38807ff5f9d3 else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 133 oHint uHint (133+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 133 oHint uHint (133+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 133 oHint uHint (133+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 133 oHint uHint (133+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 133 oHint uHint (133+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 133 oHint uHint (133+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 133 oHint uHint (133+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 133 oHint uHint (133+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 133 oHint uHint (133+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 133 oHint uHint (133+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 133 oHint uHint (133+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 133 oHint uHint (133+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 133 oHint uHint (133+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 133 oHint uHint (133+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 133 oHint uHint (133+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 133 oHint uHint (133+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 133 oHint uHint (133+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 133 oHint uHint (133+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 133 oHint uHint (133+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 133 oHint uHint (133+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 133 oHint uHint (133+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 133 oHint uHint (133+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 133 oHint uHint (133+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 133 oHint uHint (133+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 133 oHint uHint (133+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 133 oHint uHint (133+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 133 oHint uHint (133+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 133 oHint uHint (133+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 133 oHint uHint (133+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 133 oHint uHint (133+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 133 oHint uHint (133+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 133 oHint uHint (133+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 133 oHint uHint (133+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 133 oHint uHint (133+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 133 oHint uHint (133+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 133 oHint uHint (133+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 133 oHint uHint (133+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 133 oHint uHint (133+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 133 oHint uHint (133+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 133 oHint uHint (133+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 133 oHint uHint (133+k)) 640 10 := by
  decide +kernel


theorem checked : Rows 133 134 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 pass256) (append_segment pass272 (append_segment pass288 pass304))))) (append_segment (append_segment (append_segment (append_segment pass320 pass336) (append_segment pass352 (append_segment pass368 pass384))) (append_segment (append_segment pass400 pass416) (append_segment pass432 (append_segment pass448 pass464)))) (append_segment (append_segment (append_segment pass480 pass496) (append_segment pass512 (append_segment pass528 pass544))) (append_segment (append_segment pass560 (append_segment pass576 pass592)) (append_segment pass608 (append_segment pass624 pass640))))))

end Row133

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
