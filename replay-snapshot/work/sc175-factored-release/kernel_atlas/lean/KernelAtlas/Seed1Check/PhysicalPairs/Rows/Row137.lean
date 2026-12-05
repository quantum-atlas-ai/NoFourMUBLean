import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row137

private def oHint (j : Nat) : Nat := (if j < 743 then (if j < 147 then (if j < 144 then (if j < 140 then (if j = 139 then 0x60ef3d4e1e7053ab44d1969613a94cffe1c else 0) else (if j < 141 then (if j = 140 then 0x6030edca2e7312bb20b394d7c33d44ffe2c else 0) else (if j = 141 then 0x63f00dd2226f933a74ea9059635d38ffe27 else 0))) else (if j < 145 then (if j = 144 then 0x5cef6d421178528b90c59f15334d49ffe24 else 0) else (if j < 146 then (if j = 145 then 0x586ead65f579955ac0dda3d503492effe2f else 0) else (if j = 146 then 0x5e6fcdc21378926ac0d898d7e30d39ffe32 else 0)))) else (if j < 150 then (if j < 148 then (if j = 147 then 0x5dae9d95f875147a9cf29c57d35d29ffe21 else 0) else (if j < 149 then (if j = 148 then 0x5daf6dc21271d5f9f8ed9718235d23ffe37 else 0) else (if j = 149 then 0x592fedf5fe7c539a94cda117e2d523ffe35 else 0))) else (if j < 741 then (if j = 150 then 0x592e9dd5e07c53aa4906a197e2ed1effe31 else 0) else (if j < 742 then (if j = 741 then 0x559477cb518698827e82612313c13b8b3ff else 0) else (if j = 742 then 0x5c9337f3258518922ebc5723b3f14e8a3ff else 0))))) else (if j < 756 then (if j < 753 then (if j < 744 then (if j = 743 then 0x589327d3518ad8f252735d2323a1408fbff else 0) else (if j < 752 then (if j = 744 then 0x581368333b83d821cabb5c62e3dd4c8a3ff else 0) else (if j = 752 then 0x5b9377434b8b99d2ca6f5a2493c9388c3ff else 0))) else (if j < 754 then (if j = 753 then 0x5b5347036b8fdb23262159e463c1318ffff else 0) else (if j < 755 then (if j = 754 then 0x5e52c63f7194da435e3c58e623a1318cbff else 0) else (if j = 755 then 0x62d1e7432d9258b296915165d3b54a8cbff else 0)))) else (if j < 759 then (if j < 757 then (if j = 756 then 0x6251d6a74b92da32aa7b5426e3a1388bfff else 0) else (if j < 758 then (if j = 757 then 0x5a53070f66911892ca5f5e24f36d348dfff else 0) else (if j = 758 then 0x5a9347d7358896a242bf5ce4439d4988bff else 0))) else (if j < 761 then (if j < 760 then (if j = 759 then 0x5dd2177b418c57d246a85a25d3753a8c3ff else 0) else (if j = 760 then 0x6291f6935e939b933e2f512613d53a8efff else 0)) else (if j < 762 then (if j = 761 then 0x5f91e66788985c0355f155e5d39d31917ff else 0) else (if j = 762 then 0x6790e5d77b9859f3ea204c6803a13e8ebff else 0))))))

private def uHint (j : Nat) : Nat := (if j < 398 then (if j < 268 then (if j < 195 then (if j < 181 then (if j < 176 then (if j < 166 then (if j = 165 then 0x80001d58df5761674a82a291f6e25d7b651 else 0) else (if j < 172 then (if j = 166 then 0x80001d4d02506237267c9ed126f26b7c259 else 0) else (if j = 172 then 0x803f2ffd5e4de2c2f27b45abb91575a0dee else 0))) else (if j < 178 then (if j = 176 then 0x803ceffd8d2b1ca43ae84e2ba86192999fb else 0) else (if j < 180 then (if j = 178 then 0x803ffe61c7335d253eae47ea78d18aa05fb else 0) else (if j = 180 then 0x803ffebdd52e1b94c2d4436bf871a098e13 else 0)))) else (if j < 185 then (if j < 182 then (if j = 181 then 0x803ffe15cd249fc62a9043eb08f9a995a04 else 0) else (if j < 184 then (if j = 182 then 0x803fff2d50362214e6aa4d2c58c174995fb else 0) else (if j = 184 then 0x803ffcd5844b21e5c28848ed8861968ce22 else 0))) else (if j < 186 then (if j = 185 then 0x803ffe81a738e325025d49aa59057f9960e else 0) else (if j < 187 then (if j = 186 then 0x803ffc51755fa0b55a934feca8616b9b207 else 0) else (if j = 187 then 0x803ffbe0f46ce125f2cf527077e568959f8 else 0))))) else (if j < 252 then (if j < 244 then (if j < 202 then (if j = 195 then 0x803ff3ced0bf1839a95165e103c9ce8eb64 else 0) else (if j < 242 then (if j = 202 then 0x803ff3eaace0505a992b6961c389d08bb62 else 0) else (if j = 242 then 0x80001ea0a45ba2b5caa1a19296ba6b79250 else 0))) else (if j < 247 then (if j = 244 then 0x80001c4110656366b2679e1306ce667aa54 else 0) else (if j < 250 then (if j = 247 then 0x80001c91265e2466d6419d11d6fa6d7d64f else 0) else (if j = 250 then 0x80001d35214be367d635a08ff72e658124a else 0)))) else (if j < 264 then (if j < 254 then (if j = 252 then 0x80001da4b558a5076254a2d156e2667ca4d else 0) else (if j < 259 then (if j = 254 then 0x80001f6c464fa4c6b6a2a19126ba777965a else 0) else (if j = 259 then 0x80001ea4ed51a4756680a05286a6777aa4a else 0))) else (if j < 266 then (if j = 264 then 0x80001c75d53ca6d5da35a1d1d69a7c7ba4b else 0) else (if j < 267 then (if j = 266 then 0x803ff596faa75a3975025ee1d3f5bd8cf81 else 0) else (if j = 267 then 0x803ff562e3a219c969445da313c9a495377 else 0)))))) else (if j < 291 then (if j < 285 then (if j < 281 then (if j < 269 then (if j = 268 then 0x803ff4bad2c6946a351261a3337dae92777 else 0) else (if j < 271 then (if j = 269 then 0x803ff5daadb2d52a692265a283d9ae8ab79 else 0) else (if j = 271 then 0x803ff42e97b259ea6d576621f3a5a195b6e else 0))) else (if j < 283 then (if j = 281 then 0x8000154139a81f59029c595d9831facad95 else 0) else (if j < 284 then (if j = 283 then 0x800016adc48fdef636d0631ab8b209bcda6 else 0) else (if j = 284 then 0x80001585a6a76975d651605cb8e9f4bd592 else 0)))) else (if j < 288 then (if j < 286 then (if j = 285 then 0x800016bdb59f6a34ca4b631c38cdfeb79a4 else 0) else (if j < 287 then (if j = 286 then 0x803ff322c3eed20b38cc65e22341bd91f75 else 0) else (if j = 287 then 0x803ff44a6dd2d27b5d356962f35da39276c else 0))) else (if j < 289 then (if j = 288 then 0x803ff3bac4d417aa98dc67e0b3a1c68bf7c else 0) else (if j < 290 then (if j = 289 then 0x803ff4aa91f18dbb80c36b220371c188b76 else 0) else (if j = 290 then 0x803ff5f293c7923b58da6563e371918f388 else 0))))) else (if j < 315 then (if j < 312 then (if j < 292 then (if j = 291 then 0x800016f98c9362864ea95fdaa8c20fbbdab else 0) else (if j < 310 then (if j = 292 then 0x803a1ffd8c6d96386540ee5e18c57b3ddbb else 0) else (if j = 310 then 0x800015a9ef9b24e70a2a649d18e1f6bb184 else 0))) else (if j < 313 then (if j = 312 then 0x80001551c1a7e6771620601da8f5f0be180 else 0) else (if j < 314 then (if j = 313 then 0x8009d4966c90e34ff401671da85a0cb618e else 0) else (if j = 314 then 0x800324fa6790672ea80164ded8ba0cb596d else 0)))) else (if j < 324 then (if j < 317 then (if j = 315 then 0x800e7482828ba09ffc2f6b9e884608ac19d else 0) else (if j < 318 then (if j = 317 then 0x8000151234996a2cc84e631e59121bb5d58 else 0) else (if j = 318 then 0x8005c45a6193a87edc0165deb8d210b4d65 else 0))) else (if j < 329 then (if j = 324 then 0x800014ae3299696c0ca5655ed9321db254c else 0) else (if j < 330 then (if j = 329 then 0x800864da718fa6cec401681f38b60caf176 else 0) else (if j = 330 then 0x800014465199e89d844e63dfa92e13b6140 else 0))))))) else (if j < 615 then (if j < 518 then (if j < 482 then (if j < 478 then (if j < 402 then (if j = 398 then 0x803675d9709b18a6239f5a92868a2e67fff else 0) else (if j < 477 then (if j = 402 then 0x8036e5118b8f1a46cba35dd1e69a3464bff else 0) else (if j = 477 then 0x80368671508c99a6d3995a91e6be2c67bff else 0))) else (if j < 479 then (if j = 478 then 0x80372605628c5ba67f975b11c6ba2e67fff else 0) else (if j < 481 then (if j = 479 then 0x803665756a8bd8b777a85f11f6ae2e63bff else 0) else (if j = 481 then 0x803785d9449dd9367fa15bd2969627677ff else 0)))) else (if j < 485 then (if j < 483 then (if j = 482 then 0x803746550b8c1c6747a05d5226b61d68bff else 0) else (if j < 484 then (if j = 483 then 0x803745b17f725cc7b39a5e90b6f236637ff else 0) else (if j = 484 then 0x8036f605477e1a67eba65ed166de2d63fff else 0))) else (if j < 511 then (if j = 485 then 0x8037552d3d905b9767aa6012469e22657ff else 0) else (if j < 516 then (if j = 511 then 0x800017898995db165af679d378ca205cf1d else 0) else (if j = 516 then 0x800017d16e88df2583297913788e245c72f else 0))))) else (if j < 594 then (if j < 587 then (if j < 584 then (if j = 518 then 0x800017e18c93e3352eaf7d5488f2215b6fa else 0) else (if j < 586 then (if j = 584 then 0x800015597cb30abd6a5975d2e8e2285d322 else 0) else (if j = 586 then 0x80001709709bd928c69a7a5408ce225a318 else 0))) else (if j < 591 then (if j = 587 then 0x8000155dacaf94ddc97a7a953912255b2e7 else 0) else (if j < 592 then (if j = 591 then 0x800017b16a95e2a6c2797e1528f22157ef9 else 0) else (if j = 592 then 0x8000165932a993c887317593989e1c5b341 else 0)))) else (if j < 610 then (if j < 608 then (if j = 594 then 0x800016f1299914b70ba77312485a235cb67 else 0) else (if j < 609 then (if j = 608 then 0x800018c619889c787dac921bc991a1819ef else 0) else (if j = 609 then 0x80001995fc7ddeb89d9696dc295d9e82de1 else 0))) else (if j < 611 then (if j = 610 then 0x800018d24993d717d5cc911a29b5a87f203 else 0) else (if j < 612 then (if j = 611 then 0x8000193a378699884db593db3979a781dee else 0) else (if j = 612 then 0x800018aa1b9b5679199f901979b1a184209 else 0)))))) else (if j < 646 then (if j < 640 then (if j < 637 then (if j < 616 then (if j = 615 then 0x800019e2619156d735a594da897da17e605 else 0) else (if j < 636 then (if j = 616 then 0x800019aa258bdbf8516c951bd96991825f6 else 0) else (if j = 636 then 0x800018aa8177a5c6cd6772a0791dc0909e9 else 0))) else (if j < 638 then (if j = 637 then 0x8000191e6582e297514e7520496dcb8d1d2 else 0) else (if j < 639 then (if j = 638 then 0x800018f2986bea1794f86dde991df0925e3 else 0) else (if j = 639 then 0x8000187280672b37d51f6c9e98f9ea981df else 0)))) else (if j < 643 then (if j < 641 then (if j = 640 then 0x80001962547524f89110709eb961fb921bb else 0) else (if j < 642 then (if j = 641 then 0x80001882447a6538056070df893ddb951c9 else 0) else (if j = 642 then 0x8000190e507a60c6f5bb7721b91db48edd5 else 0))) else (if j < 644 then (if j = 643 then 0x8000191e26832078117c75a0396dd5901b9 else 0) else (if j < 645 then (if j = 644 then 0x800019863d845c46edd47ba26949ae89dc6 else 0) else (if j = 645 then 0x8000197a7e70a386e57475612905c58e1de else 0))))) else (if j < 707 then (if j < 650 then (if j < 647 then (if j = 646 then 0x8000172d4fab27c8e1878796b965fd516d7 else 0) else (if j < 649 then (if j = 647 then 0x800015e5ad9d648b19587e9618f2175b2e2 else 0) else (if j = 649 then 0x80001585b7a11f0c91507d1578f2165c6ed else 0))) else (if j < 654 then (if j = 650 then 0x800016dd60a7e469d18f85d6a94204526de else 0) else (if j < 657 then (if j = 654 then 0x800016697ea9a17ab57e8355b95e0655ae1 else 0) else (if j = 657 then 0x800016496fb1575c9d9a8295d93e0b54ee7 else 0)))) else (if j < 751 then (if j < 711 then (if j = 707 then 0x800018367b85627661a27461f939a68cde9 else 0) else (if j < 712 then (if j = 711 then 0x8036a6fd7c79b92665af5553486fff6cda4 else 0) else (if j = 712 then 0x8036d58155913b56c99d55d3881bff6cdb1 else 0))) else (if j < 763 then (if j = 751 then 0x80328dcc017ab0657e375f57d9bb5d69989 else 0) else (if j < 775 then (if j = 763 then 0x8036483a04507836758a52d358cfff689a8 else 0) else (if j = 775 then 0x8036870dd96b788625a45552e893ff6a5ae else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 137 oHint uHint (137+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 137 oHint uHint (137+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 137 oHint uHint (137+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 137 oHint uHint (137+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 137 oHint uHint (137+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 137 oHint uHint (137+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 137 oHint uHint (137+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 137 oHint uHint (137+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 137 oHint uHint (137+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 137 oHint uHint (137+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 137 oHint uHint (137+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 137 oHint uHint (137+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 137 oHint uHint (137+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 137 oHint uHint (137+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 137 oHint uHint (137+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 137 oHint uHint (137+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 137 oHint uHint (137+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 137 oHint uHint (137+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 137 oHint uHint (137+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 137 oHint uHint (137+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 137 oHint uHint (137+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 137 oHint uHint (137+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 137 oHint uHint (137+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 137 oHint uHint (137+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 137 oHint uHint (137+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 137 oHint uHint (137+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 137 oHint uHint (137+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 137 oHint uHint (137+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 137 oHint uHint (137+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 137 oHint uHint (137+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 137 oHint uHint (137+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 137 oHint uHint (137+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 137 oHint uHint (137+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 137 oHint uHint (137+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 137 oHint uHint (137+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 137 oHint uHint (137+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 137 oHint uHint (137+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 137 oHint uHint (137+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 137 oHint uHint (137+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 137 oHint uHint (137+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 137 oHint uHint (137+k)) 640 6 := by
  decide +kernel


theorem checked : Rows 137 138 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 pass256) (append_segment pass272 (append_segment pass288 pass304))))) (append_segment (append_segment (append_segment (append_segment pass320 pass336) (append_segment pass352 (append_segment pass368 pass384))) (append_segment (append_segment pass400 pass416) (append_segment pass432 (append_segment pass448 pass464)))) (append_segment (append_segment (append_segment pass480 pass496) (append_segment pass512 (append_segment pass528 pass544))) (append_segment (append_segment pass560 (append_segment pass576 pass592)) (append_segment pass608 (append_segment pass624 pass640))))))

end Row137

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
