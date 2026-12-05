import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row191

private def oHint (j : Nat) : Nat := (if j < 755 then (if j < 744 then (if j < 742 then (if j = 741 then 0x5655f7e7478818c2d666616103cd66873ff else 0) else (if j < 743 then (if j = 742 then 0x5c54a803208658d28e9d586193fd78867ff else 0) else (if j = 743 then 0x58d4c7eb468bd932ba565e2103b16b8b7ff else 0))) else (if j < 753 then (if j < 752 then (if j = 744 then 0x5814e8473385d8722a995d20e3f57485bff else 0) else (if j = 752 then 0x5c14d763408c9a131a575a2253cd68893ff else 0)) else (if j < 754 then (if j = 753 then 0x5b94c72f5d8fdb3376105a6213bd638cbff else 0) else (if j = 754 then 0x5f1426775f955a83962a57e3a39d668a7ff else 0)))) else (if j < 759 then (if j < 757 then (if j < 756 then (if j = 755 then 0x6293575f2591d902ee7852a353b57989fff else 0) else (if j = 756 then 0x62d326cf3d945a92e664532463a16e89fff else 0)) else (if j < 758 then (if j = 757 then 0x5b14873b5791d8e31e475de2a379658abff else 0) else (if j = 758 then 0x5ad4b7eb2d8a17129e9e5d2223b174853ff else 0))) else (if j < 761 then (if j < 760 then (if j = 759 then 0x5e938797358e98629a885963738d6b88bff else 0) else (if j = 760 then 0x629356c350935bb37e21516383c56e8cbff else 0)) else (if j < 762 then (if j = 761 then 0x5f9376a37497dc039de656234391668ebff else 0) else (if j = 762 then 0x6792461b65989a5406144ca52399758c7ff else 0)))))

private def uHint (j : Nat) : Nat := (if j < 481 then (if j < 287 then (if j < 259 then (if j < 247 then (if j < 242 then (if j < 202 then (if j = 195 then 0x803ff3d6c6c518893158621f83161e96f4a else 0) else (if j = 202 then 0x803ff3eaa3e590ea253465a052ce1e94b47 else 0)) else (if j < 245 then (if j = 242 then 0x80001e88a75d2325aea19a94d6227384e3b else 0) else (if j < 246 then (if j = 245 then 0x80001f50e04421b6428d9b52668a7189633 else 0) else (if j = 246 then 0x80001cbd564e22c70257969296a27288a42 else 0)))) else (if j < 252 then (if j < 250 then (if j = 247 then 0x80001c752e5ea4c6ba419793b676728663f else 0) else (if j = 250 then 0x80001d15284c63c7c2349b11e6b66a89a39 else 0)) else (if j < 254 then (if j = 252 then 0x80001d8cb95965674e539d13565e6e86639 else 0) else (if j < 255 then (if j = 254 then 0x80001f544a50e5269aa09a53562a7f85243 else 0) else (if j = 255 then 0x80001f888c43a5f7065f9cd186827989e34 else 0))))) else (if j < 268 then (if j < 264 then (if j < 261 then (if j = 259 then 0x80001e80f15324d54a7f9bd476427780e3e else 0) else (if j = 261 then 0x80001f98f43ba386725f9b10e6be798c22f else 0)) else (if j < 266 then (if j = 264 then 0x80001c51d53f6725be35a0536672757ba49 else 0) else (if j < 267 then (if j = 266 then 0x803ff58af1ae1a78fd0d5ae0134e0d9476a else 0) else (if j = 267 then 0x803ff54edca959e8f14e59616301f69df60 else 0)))) else (if j < 281 then (if j < 269 then (if j = 268 then 0x803ff4aacacc54a9c51e5d61a2b5fe9bb5f else 0) else (if j < 271 then (if j = 269 then 0x803ff5c6a5ba1579f52c6160c31e0193760 else 0) else (if j = 271 then 0x803ff42691b99a09f55f61e052d9f49e757 else 0))) else (if j < 285 then (if j = 281 then 0x8000150d1fa8dfb952a4555c9795f0d79b5 else 0) else (if j < 286 then (if j = 285 then 0x80001695a99e6a54e658599c17ea00ce1ab else 0) else (if j = 286 then 0x803ff31ebbf2d26accda6260c27e0a9af5c else 0)))))) else (if j < 317 then (if j < 311 then (if j < 289 then (if j < 288 then (if j = 287 then 0x803ff43a68d912cae93e6561628df59bb54 else 0) else (if j = 288 then 0x803ff3b6bad997fa28e7645f22f61493764 else 0)) else (if j < 290 then (if j = 289 then 0x803ff49288f74e2b18ce67a072ba0e9135d else 0) else (if j < 310 then (if j = 290 then 0x803ff5ca8cce527aece7612222a9e498372 else 0) else (if j = 310 then 0x80001571e69a24973a3b5a5d07e1fad5184 else 0)))) else (if j < 314 then (if j < 312 then (if j = 311 then 0x8000157dee95587bf1d75addd7bdf0d418d else 0) else (if j < 313 then (if j = 312 then 0x80001515b3a766174e34569d7801f3d6986 else 0) else (if j = 313 then 0x800be4a6638ea2affc15655d67d20abe59c else 0))) else (if j < 315 then (if j = 314 then 0x800584ea5f8de6af1801619e781a0bc2977 else 0) else (if j < 316 then (if j = 315 then 0x801024927a89e03ffc3e6a1e77d607b31a7 else 0) else (if j = 316 then 0x8000158e279369fcc0565d5da8461fc656a else 0))))) else (if j < 329 then (if j < 319 then (if j < 318 then (if j = 317 then 0x800014c230982abdc0215c5dc8721bca555 else 0) else (if j = 318 then 0x8007f45a5990a84f2401631e783e0ec056f else 0)) else (if j < 320 then (if j = 319 then 0x8002f472708b287efc01609f88420bc415a else 0) else (if j < 324 then (if j = 320 then 0x800015223b8f295bc0b9619f48721bbed57 else 0) else (if j = 324 then 0x8000145e2f97ea9cec755e5e78961dc7144 else 0)))) else (if j < 415 then (if j < 330 then (if j = 329 then 0x800ab4e66b8ce6fee801651f182e0bb957e else 0) else (if j < 402 then (if j = 330 then 0x800013f650982a3e5c185d1f489a11ca139 else 0) else (if j = 402 then 0x8037750586929a2697ab5611a66e5a66bff else 0))) else (if j < 440 then (if j = 415 then 0x800015da5f4fa7697a1446e6150685a6226 else 0) else (if j < 478 then (if j = 440 then 0x803ff6c5a5d3196426bd9d1b51ed99d1e80 else 0) else (if j = 478 then 0x8037b6095b8fdb96439f5311868e546a3ff else 0))))))) else (if j < 639 then (if j < 597 then (if j < 516 then (if j < 483 then (if j < 482 then (if j = 481 then 0x8037e5d93ea1d92643a85412566a4c69bff else 0) else (if j = 482 then 0x8037a65d028f5c6717a655d1e68a426afff else 0)) else (if j < 484 then (if j = 483 then 0x8037d5a97974dcc787a3569056ce5d653ff else 0) else (if j < 485 then (if j = 484 then 0x8037560540809a67c3ae571116b65265fff else 0) else (if j = 485 then 0x8037c5293593db873bb25892066e4867bff else 0)))) else (if j < 584 then (if j < 517 then (if j = 516 then 0x800017d176871f358b25715448224368b0c else 0) else (if j = 517 then 0x80001829608e5fb592fe74d5284236682f6 else 0)) else (if j < 592 then (if j = 584 then 0x8000155189b04a8d8a536c5428624a6c2f9 else 0) else (if j < 594 then (if j = 592 then 0x8000165d3ba7535883396f13f85e3b62f28 else 0) else (if j = 594 then 0x800016fd3297149703a96b12d7f64867347 else 0))))) else (if j < 614 then (if j < 611 then (if j < 610 then (if j = 597 then 0x8000173544941c656b7f6d53481e4366b35 else 0) else (if j = 610 then 0x800018ba508c5837f9ce899d1935bd89dd4 else 0)) else (if j < 612 then (if j = 611 then 0x80001922417eda786db78c9e18f5b98c9c1 else 0) else (if j < 613 then (if j = 612 then 0x8000189a2693977935a0891c493db58dddc else 0) else (if j = 613 then 0x800018d251a5d1e885a0881a9971b58a5f8 else 0)))) else (if j < 636 then (if j < 615 then (if j = 614 then 0x8000197e5b98529859a08b9b8921b88b9e7 else 0) else (if j < 616 then (if j = 615 then 0x800019c66789d7e769a58d1d78fdb7895d5 else 0) else (if j = 616 then 0x800019922f849cb875718d9e98e5a68d1cb else 0))) else (if j < 637 then (if j = 636 then 0x8000189e7b7267073d596d9fb89de1a11c6 else 0) else (if j < 638 then (if j = 637 then 0x8000190e5c7e23b7c142701f98f5eb9d1ae else 0) else (if j = 638 then 0x800018e28f66ab6800ed695e08a20fa29be else 0)))))) else (if j < 720 then (if j < 644 then (if j < 641 then (if j < 640 then (if j = 639 then 0x8000186e7a61ec783d11685df88608a7dbb else 0) else (if j = 640 then 0x800019564a702648f5056c5e48f217a2194 else 0)) else (if j < 642 then (if j = 641 then 0x800018823c75e64869506c5ef8c9f8a51a6 else 0) else (if j < 643 then (if j = 642 then 0x8000190e487561d761ae7220f89dd59f5b3 else 0) else (if j = 643 then 0x8000191a1c7ee188797070dfb8fdf29fd95 else 0)))) else (if j < 708 then (if j < 645 then (if j = 644 then 0x8000197e327f5d475dcb76a1c8d1cf9a1a3 else 0) else (if j < 707 then (if j = 645 then 0x8000196e756aa4c7556a71605895e59d1bd else 0) else (if j = 707 then 0x8000182a7580e396cd946f2138b9c89d5c8 else 0))) else (if j < 711 then (if j = 708 then 0x800018fe39899c179dbd75223905d096da0 else 0) else (if j < 712 then (if j = 711 then 0x8037f6f95f7fba4649aa4f95683fff79d72 else 0) else (if j = 712 then 0x803815713b96fc86b1965015a7dfff7a580 else 0))))) else (if j < 763 then (if j < 726 then (if j < 724 then (if j = 720 then 0x803ff87ed44d5e297d9fb09058418b8aa78 else 0) else (if j = 724 then 0x803ff70ab868de39f58ab81187a5808d26e else 0)) else (if j < 737 then (if j = 726 then 0x803ff60700525e8ad99db85267fd7883a78 else 0) else (if j < 751 then (if j = 737 then 0x803ff70b434e5caafd3fbc11f7897c8b26d else 0) else (if j = 751 then 0x80325df40178f0656a395bda19834f7655e else 0)))) else (if j < 771 then (if j < 765 then (if j = 763 then 0x80377839e85639365d854d1568abff74d77 else 0) else (if j < 768 then (if j = 765 then 0x80370a3a581b3a85f5874c15690fff70574 else 0) else (if j = 768 then 0x80378665bb76b9b6f9764dd5a85bff74d82 else 0))) else (if j < 772 then (if j = 771 then 0x80378581a1817a76c1a150d57837ff75180 else 0) else (if j < 775 then (if j = 772 then 0x8037370a005538b6e9a34fd5b8bbff70177 else 0) else (if j = 775 then 0x8037b701c071398605a04f94f86bff7657c else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 191 oHint uHint (191+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 191 oHint uHint (191+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 191 oHint uHint (191+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 191 oHint uHint (191+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 191 oHint uHint (191+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 191 oHint uHint (191+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 191 oHint uHint (191+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 191 oHint uHint (191+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 191 oHint uHint (191+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 191 oHint uHint (191+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 191 oHint uHint (191+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 191 oHint uHint (191+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 191 oHint uHint (191+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 191 oHint uHint (191+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 191 oHint uHint (191+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 191 oHint uHint (191+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 191 oHint uHint (191+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 191 oHint uHint (191+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 191 oHint uHint (191+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 191 oHint uHint (191+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 191 oHint uHint (191+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 191 oHint uHint (191+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 191 oHint uHint (191+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 191 oHint uHint (191+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 191 oHint uHint (191+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 191 oHint uHint (191+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 191 oHint uHint (191+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 191 oHint uHint (191+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 191 oHint uHint (191+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 191 oHint uHint (191+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 191 oHint uHint (191+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 191 oHint uHint (191+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 191 oHint uHint (191+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 191 oHint uHint (191+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 191 oHint uHint (191+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 191 oHint uHint (191+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 191 oHint uHint (191+k)) 576 16 := by
  decide +kernel


theorem checked : Rows 191 192 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192)) (append_segment (append_segment pass208 pass224) (append_segment pass240 (append_segment pass256 pass272))))) (append_segment (append_segment (append_segment (append_segment pass288 pass304) (append_segment pass320 pass336)) (append_segment (append_segment pass352 pass368) (append_segment pass384 (append_segment pass400 pass416)))) (append_segment (append_segment (append_segment pass432 pass448) (append_segment pass464 (append_segment pass480 pass496))) (append_segment (append_segment pass512 pass528) (append_segment pass544 (append_segment pass560 pass576))))))

end Row191

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
