import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row237

private def oHint (j : Nat) : Nat := (if j < 432 then (if j < 427 then (if j < 425 then (if j < 424 then (if j = 423 then 0x5930ab189b69255e2d2da85f3b02b87d001 else 0) else (if j = 424 then 0x546f9b649762a37e454dac9dea92ab88401 else 0)) else (if j < 426 then (if j = 425 then 0x4eef9be4855fa46e7d32b45d1a9e8a8b401 else 0) else (if j = 426 then 0x5d701ae05476a51db96d9ca12b9abb76c01 else 0))) else (if j < 429 then (if j < 428 then (if j = 427 then 0x5d2f8b200d8524ad857ba0e2db6ab071c01 else 0) else (if j = 428 then 0x632ffa882985e42d858899a2fbc2cc6c001 else 0)) else (if j < 430 then (if j = 429 then 0x546f1b8c6266e43e056da69ecb0e9e86801 else 0) else (if j < 431 then (if j = 430 then 0x542e8bd01975e3cde577ab208ada9181801 else 0) else (if j = 431 then 0x5e6e9b080188630d4da69d62db3eb37540a else 0))))) else (if j < 436 then (if j < 434 then (if j < 433 then (if j = 432 then 0x5caf4b1c018025dd5d9698e27c02a374006 else 0) else (if j = 433 then 0x5e6efadc067ee4ad79ad98622c12b272001 else 0)) else (if j < 435 then (if j = 434 then 0x61ad1ab4018b24bca9be97231bae926f03b else 0) else (if j = 435 then 0x60ec1ae40188a46c75cd96a2ab5a837584e else 0))) else (if j < 438 then (if j < 437 then (if j = 436 then 0x6a2e29fc019d234c55cd8fa49be2b765437 else 0) else (if j = 437 then 0x692f69f4019724bc91c48ba45c6abd65022 else 0)) else (if j < 439 then (if j = 438 then 0x6bac39d801a1642b71ef8b249bc2926706f else 0) else (if j < 440 then (if j = 439 then 0x68ecd9fc019ae35c11e48e641bcaa26944e else 0) else (if j = 440 then 0x70f0473801c026bae61780650d86c858028 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 457 then (if j < 316 then (if j < 290 then (if j < 269 then (if j < 267 then (if j = 266 then 0x80001a628883ea23a94098ee288ebf430cb else 0) else (if j = 267 then 0x80001a8e5a86eab339699a6d48aab9450cb else 0)) else (if j < 271 then (if j = 269 then 0x800019d25586e6c4f170976c4886a54a0f1 else 0) else (if j = 271 then 0x80001956318aa934a58f986b78b2a64a4ec else 0))) else (if j < 299 then (if j < 293 then (if j = 290 then 0x80001a1e2f9ba64511309cac6836ad490ea else 0) else (if j = 293 then 0x800017c60e848c19b6c79ce738816061e18 else 0)) else (if j < 305 then (if j = 299 then 0x800017ba4183c4da1af79be798994e60628 else 0) else (if j = 305 then 0x8000166a2885c5ba8f3198e828614d62633 else 0)))) else (if j < 443 then (if j < 326 then (if j < 321 then (if j = 316 then 0x803a5f157e5ba023fa4dffd7e835467a147 else 0) else (if j = 321 then 0x803bbf6d6b57de1262e0ffd77891427a539 else 0)) else (if j < 333 then (if j = 326 then 0x803d7f498561d4c1ab6fffd7d8694e7c529 else 0) else (if j = 333 then 0x80001735f98fc69ad2e599a7189d6c5d626 else 0))) else (if j < 445 then (if j < 444 then (if j = 443 then 0x800018fd4586a836ba2d5c1c48b29379228 else 0) else (if j = 444 then 0x8000191d4b99e46719f9581c38f6897ae2b else 0)) else (if j < 446 then (if j = 445 then 0x80001999539063e63a355adb68de8378a42 else 0) else (if j < 447 then (if j = 446 then 0x800018a906926647c631555d08d68a7ba2c else 0) else (if j = 447 then 0x800018b1768924e77e0b5cdcd8ba857c61c else 0)))))) else (if j < 544 then (if j < 506 then (if j < 504 then (if j < 503 then (if j = 457 then 0x8000184967966396b2465a9c28fe817962e else 0) else (if j = 503 then 0x8000189cfb7b6ae78260599d388e9479e28 else 0)) else (if j < 505 then (if j = 504 then 0x8000183d3d7fa6d81e415a1db896877d61b else 0) else (if j = 505 then 0x800017752a8aa857be5a595d78c28f7ae19 else 0))) else (if j < 532 then (if j < 531 then (if j = 506 then 0x800018356582a7c64a705f1c28ae8b77e2b else 0) else (if j = 531 then 0x8000167a446463388a38552228d5f482e58 else 0)) else (if j < 537 then (if j = 532 then 0x80001739f36764f7e65b59a278e5eb80e4c else 0) else (if j < 541 then (if j = 537 then 0x8000188a2457de57c68652a5776a1784e5a else 0) else (if j = 541 then 0x80001715ce5a242856af5364b7ba0683e63 else 0))))) else (if j < 747 then (if j < 658 then (if j < 551 then (if j = 544 then 0x80001759a26fa6387e48606078d1e887a3f else 0) else (if j = 551 then 0x80001915d767dd97da775be38939d07f23e else 0)) else (if j < 746 then (if j = 658 then 0x80001619658f5e3ca1c8a1a288767c6f8fd else 0) else (if j = 746 then 0x8008fffc04845a571e7f7717eafd858a23d else 0))) else (if j < 753 then (if j < 751 then (if j = 747 then 0x800cdfec01865b17027878d8fa999588235 else 0) else (if j = 751 then 0x800f8ffd1a40e006da2e781c3a59ab82e15 else 0)) else (if j < 758 then (if j = 753 then 0x800018c97b6b66166eab96f066727557d31 else 0) else (if j < 760 then (if j = 758 then 0x800019bd4259234503799673a60a7f5451d else 0) else (if j = 760 then 0x800018a98e55a5d752c297f11682755891a else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 237 oHint uHint (237+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 237 oHint uHint (237+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 237 oHint uHint (237+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 237 oHint uHint (237+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 237 oHint uHint (237+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 237 oHint uHint (237+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 237 oHint uHint (237+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 237 oHint uHint (237+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 237 oHint uHint (237+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 237 oHint uHint (237+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 237 oHint uHint (237+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 237 oHint uHint (237+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 237 oHint uHint (237+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 237 oHint uHint (237+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 237 oHint uHint (237+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 237 oHint uHint (237+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 237 oHint uHint (237+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 237 oHint uHint (237+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 237 oHint uHint (237+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 237 oHint uHint (237+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 237 oHint uHint (237+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 237 oHint uHint (237+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 237 oHint uHint (237+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 237 oHint uHint (237+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 237 oHint uHint (237+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 237 oHint uHint (237+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 237 oHint uHint (237+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 237 oHint uHint (237+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 237 oHint uHint (237+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 237 oHint uHint (237+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 237 oHint uHint (237+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 237 oHint uHint (237+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 237 oHint uHint (237+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 237 oHint uHint (237+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 237 oHint uHint (237+k)) 544 2 := by
  decide +kernel


theorem checked : Rows 237 238 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112))) (append_segment (append_segment (append_segment pass128 pass144) (append_segment pass160 pass176)) (append_segment (append_segment pass192 pass208) (append_segment pass224 (append_segment pass240 pass256))))) (append_segment (append_segment (append_segment (append_segment pass272 pass288) (append_segment pass304 pass320)) (append_segment (append_segment pass336 pass352) (append_segment pass368 (append_segment pass384 pass400)))) (append_segment (append_segment (append_segment pass416 pass432) (append_segment pass448 pass464)) (append_segment (append_segment pass480 pass496) (append_segment pass512 (append_segment pass528 pass544))))))

end Row237

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
