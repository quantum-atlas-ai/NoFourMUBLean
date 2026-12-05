import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row103

private def oHint (j : Nat) : Nat := (if j < 636 then (if j < 390 then (if j < 382 then (if j < 380 then (if j = 379 then 0x44d193e991ffe2f3ae4f3a3807f2ef1ae21 else 0) else (if j < 381 then (if j = 380 then 0x4311c3e5baffe303ae283a77b7aafb20615 else 0) else (if j = 381 then 0x47508429caffe552423b373a378ad323e1c else 0))) else (if j < 383 then (if j = 382 then 0x4a4e1369ceffe0635e7038fc97b2b714e3b else 0) else (if j < 389 then (if j = 383 then 0x469023c9f0ffe362ee233a39a75ae424214 else 0) else (if j = 389 then 0x41d403b58affe154ca3c4133983b2d1a201 else 0)))) else (if j < 393 then (if j < 391 then (if j = 390 then 0x4292237da6ffe104d6304234d7fb2c1adf7 else 0) else (if j < 392 then (if j = 391 then 0x4292c3adc7ffe4735a293cb5d7d718211fe else 0) else (if j = 392 then 0x4253b33da5ffe354623b4472884b481c5dc else 0))) else (if j < 395 then (if j < 394 then (if j = 393 then 0x41d343e5acffe5a3a213403387ff45249d3 else 0) else (if j = 394 then 0x45cfd3a583ffe1e42e613bf8981afb15210 else 0)) else (if j < 396 then (if j = 395 then 0x4711039593ffe3b3666a3d37682f0318206 else 0) else (if j = 396 then 0x4590630dc2ffdf449e5a3ef7e7f2fe13a1d else 0))))) else (if j < 642 then (if j < 639 then (if j < 637 then (if j = 636 then 0x4eafddf2bb5b412a01eb75b5d005df6772a else 0) else (if j < 638 then (if j = 637 then 0x4d6c2cbaa96f801992276f325109fa6572b else 0) else (if j = 638 then 0x5eb28eeacb45c7fb41398933a005a7782f2 else 0))) else (if j < 640 then (if j = 639 then 0x52f16e72e944c68a5d897a762005c569b20 else 0) else (if j < 641 then (if j = 640 then 0x4dad8d66df61c01a6dc9737290b9ea64b39 else 0) else (if j = 641 then 0x472bcc7aba6c4019164e6833a0ee035eb4c else 0)))) else (if j < 645 then (if j < 643 then (if j = 642 then 0x4aeb3c2aad7040190e626b3251520560b33 else 0) else (if j < 644 then (if j = 643 then 0x4968bb62aa7b0018ae8265f011de155fb40 else 0) else (if j = 644 then 0x4c681b1ea67e80188e92676f024a176172a else 0))) else (if j < 708 then (if j < 707 then (if j = 645 then 0x5370ee22cf54816a99c07df48005d56a31b else 0) else (if j = 707 then 0x4e6bbc9e7f7080196a597032a0f5ff6b30f else 0)) else (if j < 709 then (if j = 708 then 0x4ee62a9a8f82c018a2ae67ed7292206830d else 0) else (if j = 709 then 0x4ae86b327e7c801896b4677071c21765f23 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 300 then (if j < 219 then (if j < 151 then (if j < 130 then (if j < 122 then (if j < 114 then (if j = 113 then 0x803ff24b2e1b26f9aee362f722ede47fe43 else 0) else (if j = 114 then 0x803ff1bb5422af495653657592c9d582a5f else 0)) else (if j < 124 then (if j = 122 then 0x803e53d703006b1a4ead62b54365e68263c else 0) else (if j < 127 then (if j = 124 then 0x803ff27b622569ca522662f5b2a5ea80e65 else 0) else (if j = 127 then 0x803ff35b8b1469d8d269613572edee8065c else 0)))) else (if j < 143 then (if j < 140 then (if j = 130 then 0x8000148667586359ca7066a6d53e389d1fe else 0) else (if j < 142 then (if j = 140 then 0x800018ca718e1898558390e73781d365601 else 0) else (if j = 142 then 0x8000171a469a14880a3d92e6eb80dd55e3f else 0))) else (if j < 144 then (if j = 143 then 0x800016322d8e14c94e7292672bd8c351e4d else 0) else (if j < 146 then (if j = 144 then 0x800019165a8815e7c9ee926837d5d259209 else 0) else (if j = 146 then 0x800018ae5e9597476dcf922827e9ce5d1fa else 0))))) else (if j < 200 then (if j < 168 then (if j < 166 then (if j = 151 then 0x8000177a109394c8a65094e66b90e152a3f else 0) else (if j = 166 then 0x80001adac61a1e56e67783279519d288241 else 0)) else (if j < 188 then (if j = 168 then 0x80001992cd285ed75e648366250ddd8b63f else 0) else (if j < 197 then (if j = 188 then 0x803ff9fe973424a68a32b0d0fbf164436cb else 0) else (if j = 197 then 0x800015823da21838de1b8fe6abd0c15c23d else 0)))) else (if j < 215 then (if j < 204 then (if j = 200 then 0x800015d5fe951a195a4491665bb8c658a47 else 0) else (if j < 205 then (if j = 204 then 0x800015e21382540ae27b9326fc24b54fa4c else 0) else (if j = 205 then 0x8000178e628f10592e2c94e76b90e152a31 else 0))) else (if j < 217 then (if j = 215 then 0x80001b8a726ddac849338b1dc5b20bac9cd else 0) else (if j < 218 then (if j = 217 then 0x80001a5658631eb87d7a861d85de0aac5dd else 0) else (if j = 218 then 0x80001b3e2d6fdba7bd9a8b1d060e07ab9cc else 0)))))) else (if j < 255 then (if j < 226 then (if j < 222 then (if j < 220 then (if j = 219 then 0x80001b624e7c98f785758edd85e608a91c8 else 0) else (if j = 220 then 0x80001c3a916a5d5790fb8fde258a11ab5bc else 0)) else (if j < 223 then (if j = 222 then 0x800019ceb64f22e85555839e658e0fac5e5 else 0) else (if j < 224 then (if j = 223 then 0x80001b1ab64c1c58dd55855dd59dffb15e2 else 0) else (if j = 224 then 0x80001b368a5e5768a98d879d55cdf9af5e4 else 0)))) else (if j < 246 then (if j < 228 then (if j = 226 then 0x80001b1edd535cc8692486de754e0bafddd else 0) else (if j < 245 then (if j = 228 then 0x80001ae68c5b5f877575895dc5be09ab9d6 else 0) else (if j = 245 then 0x80001cb2b10d1e361e7e84684539bb85e49 else 0))) else (if j < 249 then (if j = 246 then 0x80001bfef7035f1602858767c4d9bf88250 else 0) else (if j < 250 then (if j = 249 then 0x80001a62ec2f9dc652488426c501cd89e4e else 0) else (if j = 250 then 0x80001b5ea01be0270e4e82a6754dce8ba3e else 0))))) else (if j < 294 then (if j < 262 then (if j < 256 then (if j = 255 then 0x80001c9e3c1ee2b6b6418066a5c1cd89630 else 0) else (if j < 258 then (if j = 256 then 0x80001d3a391d5eb63a83822865a9c08363a else 0) else (if j = 258 then 0x80001e661204a2264e8482e7f5adc485631 else 0))) else (if j < 292 then (if j = 262 then 0x80001c0ea9176375fe3781268501e08e239 else 0) else (if j < 293 then (if j = 292 then 0x803ffb399291a35a489241a85919f448318 else 0) else (if j = 293 then 0x80001a39219891591a93abd87a6cb97d286 else 0)))) else (if j < 297 then (if j < 295 then (if j = 294 then 0x80001a516a9a98e71a42aa18da3ce682258 else 0) else (if j < 296 then (if j = 295 then 0x80001a2d589c1d473a08a7d9b9fcea8724c else 0) else (if j = 296 then 0x800019b99aa121d5f5d6a4da79e51588e24 else 0))) else (if j < 298 then (if j = 297 then 0x800019c594a5df46c9baa599fa350186232 else 0) else (if j < 299 then (if j = 298 then 0x800019ad5aa156c86630a7198a84d97fa5d else 0) else (if j = 299 then 0x800019dd6797cf49527ba9987a78d57ba77 else 0))))))) else (if j < 545 then (if j < 336 then (if j < 305 then (if j < 302 then (if j < 301 then (if j = 300 then 0x800019552a9e439bc6dfab582ad8ab746a2 else 0) else (if j = 301 then 0x800019a16f975927aa4fa619ca34ed80259 else 0)) else (if j < 303 then (if j = 302 then 0x800019fd4d91cc19d6b8ab181a6cc578e94 else 0) else (if j < 304 then (if j = 303 then 0x80001a25658c97081e66a8d8f9fce68126b else 0) else (if j = 304 then 0x800019adab969be769f5a599a9f9108423d else 0)))) else (if j < 333 then (if j < 306 then (if j = 305 then 0x8000191164970fd9de88a5595a6cdc7a27c else 0) else (if j < 332 then (if j = 306 then 0x80091871639b801cfad89f59fa24fe73292 else 0) else (if j = 332 then 0x80001a057293d628be2aa858ea0ce982665 else 0))) else (if j < 334 then (if j = 333 then 0x800019753a9b0c6ab28ca818da78c37b28a else 0) else (if j < 335 then (if j = 334 then 0x80001959749156992e3ba459ba00ef8066a else 0) else (if j = 335 then 0x800019a15594c3dbbec5aa17ca6cc2776a4 else 0))))) else (if j < 523 then (if j < 512 then (if j < 511 then (if j = 336 then 0x800018d54a9e404cb2daa7584ab4c07569e else 0) else (if j = 511 then 0x80001901fe5929c98560a221f6ce777e939 else 0)) else (if j < 518 then (if j = 512 then 0x8000180a32582dab54bda0a296de777ed32 else 0) else (if j < 520 then (if j = 518 then 0x80001955e35a7097cd62a021069a8d7f942 else 0) else (if j = 520 then 0x8031c393ff849a29851796efd951715e57b else 0)))) else (if j < 534 then (if j < 524 then (if j = 523 then 0x8034237bff811ca939169a3259b1525bd59 else 0) else (if j < 527 then (if j = 524 then 0x8034936bff905dd898f099f239894a5c569 else 0) else (if j = 527 then 0x8034d3bbff851db8e8fa9bb369f9395655c else 0))) else (if j < 535 then (if j = 534 then 0x803ffc1218828b06f66c5563697ac175581 else 0) else (if j < 543 then (if j = 535 then 0x803ffd1a389549759e2d54631946c181169 else 0) else (if j = 543 then 0x803ffcfd9e7311673e71536538fea27dd86 else 0)))))) else (if j < 586 then (if j < 551 then (if j < 548 then (if j < 547 then (if j = 545 then 0x803ffcf5a77a13b6da415626788e8d8b163 else 0) else (if j = 547 then 0x803ffdde00840cf5764b5324b916a984169 else 0)) else (if j < 549 then (if j = 548 then 0x803ffe7ddd784c35f66254a7486e9a8d550 else 0) else (if j < 550 then (if j = 549 then 0x803ffc95ed928f36661757a5088aa98dd50 else 0) else (if j = 550 then 0x803ffcc1e486c937526955a4c8aec482565 else 0)))) else (if j < 567 then (if j < 552 then (if j = 551 then 0x803ffeb5f689440616704f23e912c77fd7c else 0) else (if j < 553 then (if j = 552 then 0x803fff25a26d0aa6669c4ee5d8dea781980 else 0) else (if j = 553 then 0x803fff95c57d4336a6844e66583ec68b561 else 0))) else (if j < 568 then (if j = 567 then 0x800016e7139415988964611b4929b57dacc else 0) else (if j < 569 then (if j = 568 then 0x800015e3239a98f8754a5cdc593db27c2d0 else 0) else (if j = 569 then 0x8000164ef0945698c58f619b4909b2812c7 else 0))))) else (if j < 678 then (if j < 594 then (if j < 588 then (if j = 586 then 0x8000183e0d5a68bcc4bea4e286ce757ed28 else 0) else (if j < 591 then (if j = 588 then 0x8000175e4559aafe084ba2e2e6da767fd23 else 0) else (if j = 591 then 0x800018f1df5770da58e4a1e156829181d30 else 0))) else (if j < 599 then (if j = 594 then 0x800019319e4f2838f2199ee116829883931 else 0) else (if j < 662 then (if j = 599 then 0x8035e433ff845cc8c8f69cf33a253958547 else 0) else (if j = 662 then 0x803ffeed1889c7a9ba1fee1277e896a0618 else 0)))) else (if j < 716 then (if j < 680 then (if j = 678 then 0x8035281f3d00602cc9858ed407015ee89d2 else 0) else (if j < 684 then (if j = 680 then 0x8038d687200f1aee61b78e5136b15effdb7 else 0) else (if j = 684 then 0x8036d9a2b5005fecf1a78d9376d950f11d5 else 0))) else (if j < 731 then (if j = 716 then 0x803825caa046d91e39af86d2465178ffdbe else 0) else (if j < 740 then (if j = 731 then 0x803ffb44c25d20dd25a39812c648b8fd63d else 0) else (if j = 740 then 0x803ee21db0c09b6ef55289d2a56ce7ffe73 else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 103 oHint uHint (103+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 103 oHint uHint (103+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 103 oHint uHint (103+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 103 oHint uHint (103+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 103 oHint uHint (103+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 103 oHint uHint (103+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 103 oHint uHint (103+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 103 oHint uHint (103+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 103 oHint uHint (103+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 103 oHint uHint (103+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 103 oHint uHint (103+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 103 oHint uHint (103+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 103 oHint uHint (103+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 103 oHint uHint (103+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 103 oHint uHint (103+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 103 oHint uHint (103+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 103 oHint uHint (103+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 103 oHint uHint (103+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 103 oHint uHint (103+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 103 oHint uHint (103+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 103 oHint uHint (103+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 103 oHint uHint (103+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 103 oHint uHint (103+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 103 oHint uHint (103+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 103 oHint uHint (103+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 103 oHint uHint (103+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 103 oHint uHint (103+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 103 oHint uHint (103+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 103 oHint uHint (103+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 103 oHint uHint (103+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 103 oHint uHint (103+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 103 oHint uHint (103+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 103 oHint uHint (103+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 103 oHint uHint (103+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 103 oHint uHint (103+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 103 oHint uHint (103+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 103 oHint uHint (103+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 103 oHint uHint (103+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 103 oHint uHint (103+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 103 oHint uHint (103+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 103 oHint uHint (103+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 103 oHint uHint (103+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 103 oHint uHint (103+k)) 672 8 := by
  decide +kernel


theorem checked : Rows 103 104 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 (append_segment pass256 pass272)) (append_segment pass288 (append_segment pass304 pass320))))) (append_segment (append_segment (append_segment (append_segment pass336 pass352) (append_segment pass368 (append_segment pass384 pass400))) (append_segment (append_segment pass416 (append_segment pass432 pass448)) (append_segment pass464 (append_segment pass480 pass496)))) (append_segment (append_segment (append_segment pass512 pass528) (append_segment pass544 (append_segment pass560 pass576))) (append_segment (append_segment pass592 (append_segment pass608 pass624)) (append_segment pass640 (append_segment pass656 pass672))))))

end Row103

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
