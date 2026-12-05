import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row233

private def oHint (j : Nat) : Nat := (if j < 432 then (if j < 427 then (if j < 425 then (if j < 424 then (if j = 423 then 0x56f0fb38bf58682e7109a39e2a82d288001 else 0) else (if j = 424 then 0x50afbb98bb4f25eea12fa9dc99fec094801 else 0)) else (if j < 426 then (if j = 425 then 0x46ef0c54b549656ef515b61b99aa939d001 else 0) else (if j = 426 then 0x5bf0aaf05f6ae77e095697604b2ad680401 else 0))) else (if j < 429 then (if j < 428 then (if j = 427 then 0x5b6ffb3c157ae6cdc9659c223af6c57b401 else 0) else (if j = 428 then 0x63b0da782a7e66adad7992e24b7ee973001 else 0)) else (if j < 430 then (if j = 429 then 0x4eaefbe07d5425ae8156a65d5a42ad95801 else 0) else (if j < 431 then (if j = 430 then 0x4e6e3c2c3164e4de5561ab9f7a0e9a90401 else 0) else (if j = 431 then 0x5d6f1b18017fa4ed959799221adac67d80b else 0))))) else (if j < 436 then (if j < 434 then (if j < 433 then (if j = 432 then 0x596f9b4c0175a74dc58795e1ab62b77f804 else 0) else (if j = 433 then 0x5d6f9aec0275668dc5a493618ba6cc7a001 else 0)) else (if j < 435 then (if j = 434 then 0x612d5ac40184262ccdb89262db3ea376841 else 0) else (if j = 435 then 0x5e6c0b100180652cb9c894a23ac28f7f052 else 0))) else (if j < 438 then (if j < 437 then (if j = 436 then 0x6baea9c8019b64cc49cc88e43b96c96a845 else 0) else (if j = 437 then 0x6b2fd9b00195e65c8dc38463ec12d36a833 else 0)) else (if j < 439 then (if j = 438 then 0x6d6c79a401a1253b5df284e48b6ea06b47f else 0) else (if j < 440 then (if j = 439 then 0x6a6d29cc0199249c09e788a3db76b16e05e else 0) else (if j = 440 then 0x72f096b001c6e6dab62876e61cfae65b436 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 446 then (if j < 318 then (if j < 301 then (if j < 293 then (if j < 271 then (if j < 267 then (if j = 266 then 0x800019ca6d88e8844163abe5883a585992c else 0) else (if j = 267 then 0x800019f6428b6903e989ac64e856535ad2c else 0)) else (if j < 290 then (if j = 271 then 0x800018da1790a78545a7aae3485e445f54a else 0) else (if j = 290 then 0x8000197e14a1e465a954b023d80e425d549 else 0))) else (if j < 298 then (if j < 294 then (if j = 293 then 0x800017be1483492a0ae4b0a07918fc6ba4e else 0) else (if j = 294 then 0x8000184e4c7cce2892b1ace11931026b646 else 0)) else (if j < 299 then (if j = 298 then 0x8000176e0e90cd696eacaaa029691567a4c else 0) else (if j = 299 then 0x800017b2478381ba6b14b020893ceb6a65e else 0)))) else (if j < 314 then (if j < 305 then (if j < 303 then (if j = 301 then 0x800017363b7b8e5912e8ab216904f86de54 else 0) else (if j = 303 then 0x80001802516bcd791ee9ad21b8e0f46e652 else 0)) else (if j < 313 then (if j = 305 then 0x800016462c85c2bae752ada0d904e46ce6d else 0) else (if j = 313 then 0x80383d85c9649ed83d4bffd3a88d1583583 else 0))) else (if j < 316 then (if j < 315 then (if j = 314 then 0x80390dc9d363dc4655d7ffd2c8a51f84d7a else 0) else (if j = 315 then 0x8038bc02246715fd00adffd1f859148a593 else 0)) else (if j < 317 then (if j = 316 then 0x803a1e69975d1fe41e54ffd399011e80967 else 0) else (if j = 317 then 0x8039add1906bd964f67bffd368c11884d6f else 0))))) else (if j < 332 then (if j < 322 then (if j < 320 then (if j < 319 then (if j = 318 then 0x80392ca1b57352e8c5fcffd2a871138a182 else 0) else (if j = 319 then 0x8039bd15ee670ff84626ffd1b891208a17b else 0)) else (if j < 321 then (if j = 320 then 0x803a3e49b05f19037ad7ffd2291d1d85565 else 0) else (if j = 321 then 0x803b9ea98a589dd2cad9ffd309591d81557 else 0))) else (if j < 329 then (if j < 326 then (if j = 322 then 0x803b2df97f6956d39310ffd2f919188595e else 0) else (if j = 326 then 0x803d3e61a96115726351ffd2b94d2284d4c else 0)) else (if j < 330 then (if j = 329 then 0x803a6b8a0078c4fdb588ffd1c8191c8f18d else 0) else (if j = 330 then 0x803afbb5b47f82aaca8dffd228291e8f97c else 0)))) else (if j < 378 then (if j < 334 then (if j < 333 then (if j = 332 then 0x800018523d7b0cc94eaaaaa0d9291169250 else 0) else (if j = 333 then 0x80001725fd8fc35b3306ad9fe93d0767e60 else 0)) else (if j < 337 then (if j = 334 then 0x8000174e2a7a8d79a2e2a9211901076b65d else 0) else (if j = 337 then 0x800017da4e84cc991ea1a6a1892d1666a5a else 0))) else (if j < 443 then (if j < 418 then (if j = 378 then 0x803ff52d167ba2ec72646a68e75db1b915e else 0) else (if j = 418 then 0x803c4d21be66c8a7d2e7ffd2088d298bd67 else 0)) else (if j < 444 then (if j = 443 then 0x800019a54e8666e5e63b730f7912448569d else 0) else (if j < 445 then (if j = 444 then 0x800019c15699a3064e086d4fc9623f86a9c else 0) else (if j = 445 then 0x80001a415e90a2555a48708e994a3884eb6 else 0))))))) else (if j < 693 then (if j < 532 then (if j < 504 then (if j < 457 then (if j < 447 then (if j = 446 then 0x800019510f91e4c70a3f6bd099363a87ea0 else 0) else (if j = 447 then 0x8000195181882376ca1871d0c91e3b87a8b else 0)) else (if j < 503 then (if j = 457 then 0x800018e97496a215ce5a700f996a36852a1 else 0) else (if j = 503 then 0x8000194d027aa986c26d721048e63e86aa0 else 0))) else (if j < 506 then (if j < 505 then (if j = 504 then 0x800018e5477e65477a4d709188f2368928d else 0) else (if j = 505 then 0x80001815358a66e6f669705119223e86a8d else 0)) else (if j < 531 then (if j = 506 then 0x800018dd708366556281758f79123d83ea0 else 0) else (if j = 531 then 0x8000162e3670e3b88a21699a297dbf8ea60 else 0)))) else (if j < 551 then (if j < 541 then (if j < 537 then (if j = 532 then 0x800016ede174a567e2456f1aa991b58c651 else 0) else (if j = 537 then 0x8000185a115d5dc7ee8f631ef7c9cd92a7c else 0)) else (if j < 544 then (if j = 541 then 0x800016cdb560a4087abb635e181dbb92685 else 0) else (if j = 544 then 0x800017258e7da678723171daa979c18f635 else 0))) else (if j < 690 then (if j < 658 then (if j = 551 then 0x800018d5c173de07e265711c99d99989a3d else 0) else (if j = 658 then 0x800016196d895fccf5aca2a0986e667511b else 0)) else (if j < 692 then (if j = 690 then 0x800017ed7395d68a1a488a4fda216aa0266 else 0) else (if j = 692 then 0x800019b5139f524a2253888d7ac55ea326a else 0))))) else (if j < 701 then (if j < 697 then (if j < 695 then (if j < 694 then (if j = 693 then 0x80001acce09796d9823f884f8ac55d9ee5e else 0) else (if j = 694 then 0x80001bccaa9c9828ae4385906ae9619aa5f else 0)) else (if j < 696 then (if j = 695 then 0x80001c1c77a65559164e838e6b55559f267 else 0) else (if j = 696 then 0x8000196d3a9556c93e5787900a55709c26c else 0))) else (if j < 699 then (if j < 698 then (if j = 697 then 0x800019b5318d9549ca6187cf9a39739fa68 else 0) else (if j = 698 then 0x80001bf0a794d709065786cfbadd609c661 else 0)) else (if j < 700 then (if j = 699 then 0x80001c0c60a156591a6c834eaadd5b9f67a else 0) else (if j = 700 then 0x80033de401a6d6e86264820feb595e9b25b else 0)))) else (if j < 742 then (if j < 706 then (if j < 702 then (if j = 701 then 0x8004be0801a39967e65e80922ae16d9665d else 0) else (if j = 702 then 0x80001c9867a7d3d87a78818deb2d609da7b else 0)) else (if j < 741 then (if j = 706 then 0x800d9ec4019c1a670e727d954a89928fe44 else 0) else (if j = 741 then 0x80001925516766853313a568f66e176b180 else 0))) else (if j < 747 then (if j < 746 then (if j = 742 then 0x800019a11f49e605a787a929d672136b568 else 0) else (if j = 746 then 0x800c1fb00188d9d73e827913fad58b92e55 else 0)) else (if j < 751 then (if j = 747 then 0x800fbf78018d5ab71a787ad5ea4d9f8fe48 else 0) else (if j < 758 then (if j = 751 then 0x8010effcf6491f56ea3878190a51ad8a22b else 0) else (if j = 758 then 0x800019a1635c63256f34a5a9965a0c6e579 else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 233 oHint uHint (233+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 233 oHint uHint (233+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 233 oHint uHint (233+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 233 oHint uHint (233+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 233 oHint uHint (233+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 233 oHint uHint (233+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 233 oHint uHint (233+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 233 oHint uHint (233+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 233 oHint uHint (233+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 233 oHint uHint (233+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 233 oHint uHint (233+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 233 oHint uHint (233+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 233 oHint uHint (233+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 233 oHint uHint (233+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 233 oHint uHint (233+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 233 oHint uHint (233+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 233 oHint uHint (233+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 233 oHint uHint (233+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 233 oHint uHint (233+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 233 oHint uHint (233+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 233 oHint uHint (233+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 233 oHint uHint (233+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 233 oHint uHint (233+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 233 oHint uHint (233+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 233 oHint uHint (233+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 233 oHint uHint (233+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 233 oHint uHint (233+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 233 oHint uHint (233+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 233 oHint uHint (233+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 233 oHint uHint (233+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 233 oHint uHint (233+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 233 oHint uHint (233+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 233 oHint uHint (233+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 233 oHint uHint (233+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 233 oHint uHint (233+k)) 544 6 := by
  decide +kernel


theorem checked : Rows 233 234 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112))) (append_segment (append_segment (append_segment pass128 pass144) (append_segment pass160 pass176)) (append_segment (append_segment pass192 pass208) (append_segment pass224 (append_segment pass240 pass256))))) (append_segment (append_segment (append_segment (append_segment pass272 pass288) (append_segment pass304 pass320)) (append_segment (append_segment pass336 pass352) (append_segment pass368 (append_segment pass384 pass400)))) (append_segment (append_segment (append_segment pass416 pass432) (append_segment pass448 pass464)) (append_segment (append_segment pass480 pass496) (append_segment pass512 (append_segment pass528 pass544))))))

end Row233

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
