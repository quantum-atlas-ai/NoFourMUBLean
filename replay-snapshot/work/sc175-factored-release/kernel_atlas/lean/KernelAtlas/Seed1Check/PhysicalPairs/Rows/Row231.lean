import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row231

private def oHint (j : Nat) : Nat := (if j < 433 then (if j < 428 then (if j < 425 then (if j < 424 then (if j = 423 then 0x63b1fa3ca1692a2df920981e5beedc79401 else 0) else (if j = 424 then 0x5f30ba88a06367ae1d419f5d4b4ad183001 else 0)) else (if j < 426 then (if j = 425 then 0x58709b08955f686e4d29a79c9b42af87001 else 0) else (if j < 427 then (if j = 426 then 0x6671aa0c5076e9ad9d638ddfec82da74801 else 0) else (if j = 427 then 0x65f11a5c0a85690d697191a19c66cd6f801 else 0)))) else (if j < 430 then (if j < 429 then (if j = 428 then 0x6c31a9c82285e8cd617e89e19cc2e76a801 else 0) else (if j = 429 then 0x5d305ab86767682df1649addebaac083801 else 0)) else (if j < 431 then (if j = 430 then 0x5cafbb082075e77dd16e9edfbb8ab17e401 else 0) else (if j < 432 then (if j = 431 then 0x672ffa44018966dd399c90619c0ecc72c0e else 0) else (if j = 432 then 0x63709a54018029ad45928c610cb2bb7440b else 0))))) else (if j < 438 then (if j < 435 then (if j < 434 then (if j = 433 then 0x66b0aa1c017ee90d55a78a610ce6cc70804 else 0) else (if j = 434 then 0x68ee7a0c018aa87c75ba89e21c72a46e442 else 0)) else (if j < 436 then (if j = 435 then 0x666d3a480188a75c65cb8ce19bea9575452 else 0) else (if j < 437 then (if j = 436 then 0x716f7954019ce70c25c882230cbac365c42 else 0) else (if j = 437 then 0x6ff09938019728ac65c17ea28d3aca6682f else 0)))) else (if j < 612 then (if j < 439 then (if j = 438 then 0x70ed494801a1272b49ed80633c76986807a else 0) else (if j < 440 then (if j = 439 then 0x6f6e195c019aa6bbe5e182a2cc86ac69859 else 0) else (if j = 440 then 0x757196b801bee9caba1474231e7ec95a432 else 0))) else (if j < 613 then (if j = 612 then 0x65cef71e65e5001dccba68ea503704e8cfc else 0) else (if j < 614 then (if j = 613 then 0x6690e78a8fdd001c60f16e68a162e6dc108 else 0) else (if j = 614 then 0x6cd1a7ba96d1001ba93a6a6801bee1d4d2e else 0))))))

private def uHint (j : Nat) : Nat := (if j < 417 then (if j < 316 then (if j < 266 then (if j < 257 then (if j < 252 then (if j = 250 then 0x80001a0a2d5363b9f94f8029331e84aa976 else 0) else (if j < 255 then (if j = 252 then 0x80001a8dc164e3b9b1668428934a74a7982 else 0) else (if j = 255 then 0x80001badcc51a409816680ea030681a9176 else 0))) else (if j < 261 then (if j = 257 then 0x80031ffd23382277a5e97fab039a6da197d else 0) else (if j < 263 then (if j = 261 then 0x80001bbe0a47a2f929727eaac32a84a6572 else 0) else (if j = 263 then 0x80001e4da236e3086da47eabd32a7ea516e else 0)))) else (if j < 271 then (if j < 267 then (if j = 266 then 0x80001a4682872993c9419ceca742d0574c5 else 0) else (if j < 269 then (if j = 267 then 0x80001a6e56892a13616c9dabd766c9590c6 else 0) else (if j = 269 then 0x800019b64f89e63511739aaac742b65d8ed else 0))) else (if j < 300 then (if j < 290 then (if j = 271 then 0x800019322c8d68b4cd919bea276ab65e0e8 else 0) else (if j = 290 then 0x800019ee2d9e25b535359f6b170eba5b8e7 else 0)) else (if j < 302 then (if j = 300 then 0x8005b6b6058e001bdf26932636ed9678a24 else 0) else (if j = 302 then 0x800017524776420ac3419967e6c16178a2f else 0))))) else (if j < 327 then (if j < 323 then (if j < 321 then (if j = 316 then 0x80380e6192625d441275ffd9d6b57b84d28 else 0) else (if j < 322 then (if j = 321 then 0x80391e9d885f1b92d6e8ffd936f17b8651c else 0) else (if j = 322 then 0x80392dfd7a6f93f39b28ffd9e661828b519 else 0))) else (if j < 325 then (if j = 323 then 0x80393e01906ad364bae4ffda963d888851f else 0) else (if j < 326 then (if j = 325 then 0x8039de25bf694be3d768ffd9a639948c911 else 0) else (if j = 326 then 0x803aae5da36853426f5cffd9569d8a8a90e else 0)))) else (if j < 335 then (if j < 328 then (if j = 327 then 0x803a8d3d657b0aa51f77ffda65f18b8fd13 else 0) else (if j < 331 then (if j = 328 then 0x803a5d3d9f7b04265f56ffdad59d978f118 else 0) else (if j = 331 then 0x803b3ded936d4c048763ffda7629918b510 else 0))) else (if j < 378 then (if j < 336 then (if j = 335 then 0x8005c7862a81001b5322936617018d7762d else 0) else (if j = 336 then 0x800876c20090c01bc3248e657715ab77628 else 0)) else (if j < 416 then (if j = 378 then 0x803ff4e91584e16c32774aaff69621b1d49 else 0) else (if j = 416 then 0x803afde1a06d4a737bb6ffd906599190506 else 0)))))) else (if j < 531 then (if j < 446 then (if j < 443 then (if j < 419 then (if j = 417 then 0x8039dcf5c07d0015a3b1fad9f5c1a393514 else 0) else (if j < 421 then (if j = 419 then 0x803acca1637f82678378ffda55ad8e91d1b else 0) else (if j = 421 then 0x803c6d9daa71074736f2ffd676957b91933 else 0))) else (if j < 444 then (if j = 443 then 0x8000192539832926da235e5a16fece90615 else 0) else (if j < 445 then (if j = 444 then 0x800019414197a5273dea5a1a174ec191e1a else 0) else (if j = 445 then 0x800019c1478da4c6562b5d19271ebe90a30 else 0)))) else (if j < 503 then (if j < 447 then (if j = 446 then 0x800018c8fb8ee727ee2756db172ec292a1c else 0) else (if j < 457 then (if j = 447 then 0x800018c56d8625b7aa005e9ad71ebd92a08 else 0) else (if j = 457 then 0x800018656093a436d23d5d1a1752b89061b else 0))) else (if j < 505 then (if j < 504 then (if j = 503 then 0x800018c0f176abd7a65a5b9b26dacd90e16 else 0) else (if j = 504 then 0x80001851357b67b84a3a5b9be6f6be93a08 else 0)) else (if j < 506 then (if j = 505 then 0x8000179124866917e6535b9b972ac490a06 else 0) else (if j = 506 then 0x800018555e7e6896626a621a1706c28e617 else 0))))) else (if j < 748 then (if j < 541 then (if j < 532 then (if j = 531 then 0x800015fe5061a3a8e63a5260f7262095e68 else 0) else (if j < 537 then (if j = 532 then 0x800016a20064a578525b56e177321693e5c else 0) else (if j = 537 then 0x800018fa1b589ed7628155a3e5626495657 else 0))) else (if j < 551 then (if j < 544 then (if j = 541 then 0x80001791c75ae457faa75862d5a2559565c else 0) else (if j = 544 then 0x800016cdac6ce6d8da4c5d1fe792079564f else 0)) else (if j < 658 then (if j = 551 then 0x80001871ef655e18426f5962b789fd9124b else 0) else (if j = 658 then 0x800015dd58905e6cedcba5a2e7f68f76cd9 else 0)))) else (if j < 754 then (if j < 750 then (if j = 748 then 0x800cbffc177c9c76b28279180975c293632 else 0) else (if j < 753 then (if j = 750 then 0x80103ffcc8491f173e56761aa919d890621 else 0) else (if j = 753 then 0x800018d1896aa5866ea796af754e836ad32 else 0))) else (if j < 758 then (if j < 756 then (if j = 754 then 0x8000183db468e5066eb0942fc53e836c533 else 0) else (if j = 756 then 0x800018e1b34aa4b643129771a4fe8a6d110 else 0)) else (if j < 760 then (if j = 758 then 0x800019b9555862e5036f9572a4c68f69521 else 0) else (if j = 760 then 0x800018b99b55a54746bd97b0054e856c91a else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 231 oHint uHint (231+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 231 oHint uHint (231+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 231 oHint uHint (231+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 231 oHint uHint (231+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 231 oHint uHint (231+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 231 oHint uHint (231+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 231 oHint uHint (231+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 231 oHint uHint (231+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 231 oHint uHint (231+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 231 oHint uHint (231+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 231 oHint uHint (231+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 231 oHint uHint (231+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 231 oHint uHint (231+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 231 oHint uHint (231+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 231 oHint uHint (231+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 231 oHint uHint (231+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 231 oHint uHint (231+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 231 oHint uHint (231+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 231 oHint uHint (231+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 231 oHint uHint (231+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 231 oHint uHint (231+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 231 oHint uHint (231+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 231 oHint uHint (231+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 231 oHint uHint (231+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 231 oHint uHint (231+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 231 oHint uHint (231+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 231 oHint uHint (231+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 231 oHint uHint (231+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 231 oHint uHint (231+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 231 oHint uHint (231+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 231 oHint uHint (231+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 231 oHint uHint (231+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 231 oHint uHint (231+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 231 oHint uHint (231+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 231 oHint uHint (231+k)) 544 8 := by
  decide +kernel


theorem checked : Rows 231 232 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112))) (append_segment (append_segment (append_segment pass128 pass144) (append_segment pass160 pass176)) (append_segment (append_segment pass192 pass208) (append_segment pass224 (append_segment pass240 pass256))))) (append_segment (append_segment (append_segment (append_segment pass272 pass288) (append_segment pass304 pass320)) (append_segment (append_segment pass336 pass352) (append_segment pass368 (append_segment pass384 pass400)))) (append_segment (append_segment (append_segment pass416 pass432) (append_segment pass448 pass464)) (append_segment (append_segment pass480 pass496) (append_segment pass512 (append_segment pass528 pass544))))))

end Row231

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
