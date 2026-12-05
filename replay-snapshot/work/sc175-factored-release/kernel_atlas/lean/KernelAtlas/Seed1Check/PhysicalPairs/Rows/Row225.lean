import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row225

private def oHint (j : Nat) : Nat := (if j < 480 then (if j < 402 then (if j < 400 then (if j < 399 then (if j = 398 then 0x4356a5d0bea5b7b8c19830da5ffebe451c3 else 0) else (if j = 399 then 0x40d71638d59778f929732b5a0ffed746dbe else 0)) else (if j < 401 then (if j = 400 then 0x41555680d494ba297d482459fffef942dc7 else 0) else (if j = 401 then 0x4414f698ea88bc09454d221a6ffee4451d7 else 0))) else (if j < 478 then (if j < 477 then (if j = 402 then 0x42d5659cc0a677a931862fda1ffeda419bd else 0) else (if j = 477 then 0x47d47620c1997a68699e28db9ffead449e2 else 0)) else (if j < 479 then (if j = 478 then 0x43d46634b29f38e8e589295b3ffed541dc9 else 0) else (if j = 479 then 0x49542574c6a1b9e8a99a2ddaeffeb2415e1 else 0)))) else (if j < 484 then (if j < 482 then (if j < 481 then (if j = 480 then 0x48d34618c79afaf90d6423dadffed93f1eb else 0) else (if j = 481 then 0x4713d5ac9dab381879b7321baffead419c8 else 0)) else (if j < 483 then (if j = 482 then 0x4c51361497a07af8859f259caffebc3c9ee else 0) else (if j = 483 then 0x46d2c648c2947af9157624db9ffedd3f9d4 else 0))) else (if j < 486 then (if j < 485 then (if j = 484 then 0x4d51b5e4b8997c086d9d261c8ffeae3e5f5 else 0) else (if j = 485 then 0x4a91c5609cacb938dd9c2cdb9ffecb3a5dc else 0)) else (if j < 627 then (if j = 486 then 0x4cd24564a6a6ba0829c6315c8ffe903fde2 else 0) else (if j < 710 then (if j = 627 then 0x9571d43f53c7434b496e4dacd0076db31c6 else 0) else (if j = 710 then 0x2f5ea33759dcc72b811e0078ce94fda6d34 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 379 then (if j < 362 then (if j < 275 then (if j < 272 then (if j < 264 then (if j = 251 then 0x800016b7cd629f27b12069b475161a8b18b else 0) else (if j = 264 then 0x80001c5e7953e0f6557c6cf1245a4c93d8a else 0)) else (if j < 273 then (if j = 272 then 0x800925624093001d36cd7a2386c59582e8f else 0) else (if j = 273 then 0x801005ae4890401d16c677a306cdb983e77 else 0))) else (if j < 308 then (if j < 276 then (if j = 275 then 0x8003358a4e89801c231e7ce4f6c9657faa8 else 0) else (if j = 276 then 0x8008e5aa2c95801cdadb7a2316e5a27fe8e else 0)) else (if j < 360 then (if j = 308 then 0x800a95323293401ca30a78a3e6b99e81291 else 0) else (if j < 361 then (if j = 360 then 0x800018da9c9312959a5486217949315f2d3 else 0) else (if j = 361 then 0x800019ca679491255a7184a17969345bade else 0))))) else (if j < 368 then (if j < 365 then (if j < 364 then (if j = 362 then 0x800018f24d9995b58e5580a229254560ecd else 0) else (if j = 364 then 0x800019ca409d13d48a818322b959285badf else 0)) else (if j < 367 then (if j = 365 then 0x800019266f95d454c67f8562e929265cedb else 0) else (if j = 367 then 0x800019ae4b9115c52e63832239113e602d1 else 0))) else (if j < 370 then (if j < 369 then (if j = 368 then 0x8000187a5f921575fa69822218f54d5fecf else 0) else (if j = 369 then 0x8000198e3e9254b522878362a90d3a5c6dd else 0)) else (if j < 371 then (if j = 370 then 0x800019ae0d9d16348e9382239911345badb else 0) else (if j < 377 then (if j = 371 then 0x800018c6199f181536717ea388ed48606cd else 0) else (if j = 377 then 0x8000198a409657346a7d85a3c9112b5decb else 0)))))) else (if j < 495 then (if j < 452 then (if j < 390 then (if j < 389 then (if j = 379 then 0x800018a9377e54fb3a8c9c9999056386a34 else 0) else (if j = 389 then 0x800018892f7dd35bae9d9c591901578aa3a else 0)) else (if j < 394 then (if j = 390 then 0x8000186d456ad95c42549a57f91d728ce2c else 0) else (if j = 394 then 0x800018a91a74985c2a609c9869556489628 else 0))) else (if j < 488 then (if j < 487 then (if j = 452 then 0x803b9ebd9c5a11c3575fffd7e7395081565 else 0) else (if j = 487 then 0x800018f13e9325e7220c4cd2b7b6b1996a3 else 0)) else (if j < 489 then (if j = 488 then 0x800018dd778865271a105413077eaf99691 else 0) else (if j < 493 then (if j = 489 then 0x80001975288967376e004bd2f766b79bea8 else 0) else (if j = 493 then 0x80001841677da637e62d5094974aae9b28e else 0))))) else (if j < 685 then (if j < 527 then (if j < 499 then (if j = 495 then 0x8000182d4288e8374e2f4f936796bd96e94 else 0) else (if j = 499 then 0x800017ed178668183e3c4894c772b29aa9f else 0)) else (if j < 592 then (if j = 527 then 0x80001636046223895e5f449fc6fe0a996c7 else 0) else (if j < 676 then (if j = 592 then 0x8002e4922dad9f3ffc07721c58269c7d9d3 else 0) else (if j = 676 then 0x80001789a989163a0260851227c5beaae75 else 0)))) else (if j < 715 then (if j < 687 then (if j = 685 then 0x80001a50f99116c952657b8fb895abaea90 else 0) else (if j = 687 then 0x800018b13a999609ae5c7c909851b2ae28b else 0)) else (if j < 716 then (if j = 715 then 0x80001c649f909548b27e74cd791daab02a8 else 0) else (if j < 718 then (if j = 716 then 0x80001cd8768d97a8a67475ce192da2b0a9b else 0) else (if j = 718 then 0x80001f8c2c795877f6846dcd3979a8b12ae else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 225 oHint uHint (225+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 225 oHint uHint (225+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 225 oHint uHint (225+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 225 oHint uHint (225+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 225 oHint uHint (225+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 225 oHint uHint (225+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 225 oHint uHint (225+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 225 oHint uHint (225+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 225 oHint uHint (225+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 225 oHint uHint (225+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 225 oHint uHint (225+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 225 oHint uHint (225+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 225 oHint uHint (225+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 225 oHint uHint (225+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 225 oHint uHint (225+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 225 oHint uHint (225+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 225 oHint uHint (225+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 225 oHint uHint (225+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 225 oHint uHint (225+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 225 oHint uHint (225+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 225 oHint uHint (225+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 225 oHint uHint (225+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 225 oHint uHint (225+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 225 oHint uHint (225+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 225 oHint uHint (225+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 225 oHint uHint (225+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 225 oHint uHint (225+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 225 oHint uHint (225+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 225 oHint uHint (225+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 225 oHint uHint (225+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 225 oHint uHint (225+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 225 oHint uHint (225+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 225 oHint uHint (225+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 225 oHint uHint (225+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 225 oHint uHint (225+k)) 544 14 := by
  decide +kernel


theorem checked : Rows 225 226 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112))) (append_segment (append_segment (append_segment pass128 pass144) (append_segment pass160 pass176)) (append_segment (append_segment pass192 pass208) (append_segment pass224 (append_segment pass240 pass256))))) (append_segment (append_segment (append_segment (append_segment pass272 pass288) (append_segment pass304 pass320)) (append_segment (append_segment pass336 pass352) (append_segment pass368 (append_segment pass384 pass400)))) (append_segment (append_segment (append_segment pass416 pass432) (append_segment pass448 pass464)) (append_segment (append_segment pass480 pass496) (append_segment pass512 (append_segment pass528 pass544))))))

end Row225

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
