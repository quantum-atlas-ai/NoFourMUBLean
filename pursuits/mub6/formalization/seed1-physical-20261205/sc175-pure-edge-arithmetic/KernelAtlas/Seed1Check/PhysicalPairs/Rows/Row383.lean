import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row383

private def oHint (j : Nat) : Nat := (if j < 641 then (if j < 638 then (if j < 636 then (if j = 548 then 0xa171bd306965b621dae093bd46a75a33c01 else 0) else (if j < 637 then (if j = 636 then 0xbfd8cd5d9c9b235a2c0172873c5eeb72dec else 0) else (if j = 637 then 0xbdd4be896b9b9bfba4018584ebfabe845c2 else 0))) else (if j < 639 then (if j = 638 then 0xb65c6bb1f19968095c016a8bfb5af36de0e else 0) else (if j < 640 then (if j = 639 then 0xbadbebe1d899a8d95401674aabcf006ba0f else 0) else (if j = 640 then 0xba59cd09aba0604aac0175c99b76e775deb else 0)))) else (if j < 644 then (if j < 642 then (if j = 641 then 0xc516de394ba31faafc017644fc86e37b1dc else 0) else (if j < 643 then (if j = 642 then 0xd5153fb516ad9a8b28017b803db31b739aa else 0) else (if j = 643 then 0xc891affcf7a4159c5c308d815c5ac08fd91 else 0))) else (if j < 707 then (if j < 645 then (if j = 644 then 0xca920ffcf3a7512bf48d94c23ca2ca88567 else 0) else (if j = 645 then 0xc31a3d2db2a0a309d0016f07cc57156a1ea else 0)) else (if j < 708 then (if j = 707 then 0xc7957f094e9bdd2b48017ec29ce6cf819c2 else 0) else (if j = 708 then 0xc4514ffd0a9b8eec64a89bc2cbc6949dd5b else 0)))))

private def uHint (j : Nat) : Nat := (if j < 759 then (if j < 752 then (if j < 401 then (if j < 400 then (if j = 399 then 0x80001b66904ce3987d0892e5e466ba9c118 else 0) else (if j = 400 then 0x80001b2e9945686834f292a5d43ac99c911 else 0)) else (if j < 486 then (if j = 401 then 0x80001bdac72666f96cdd90e583eeaea811e else 0) else (if j = 486 then 0x80001b59df771a3899a38ba2f57eb69a52a else 0))) else (if j < 756 then (if j < 754 then (if j = 752 then 0x800017ce448e9dd741e2932b27524954195 else 0) else (if j = 754 then 0x8000173284911b37b5cb8feb975a34535af else 0)) else (if j < 757 then (if j = 756 then 0x800017be817fd9a7522191acc7562d4d5b6 else 0) else (if j = 757 then 0x8000183a7f9798e689e4952c37ae1f4e5a6 else 0)))) else (if j < 779 then (if j < 762 then (if j < 761 then (if j = 759 then 0x800018ae798917360e3f946be7c2144a5c4 else 0) else (if j = 761 then 0x8000180ea3905c48254c92aa57362c599b0 else 0)) else (if j < 767 then (if j = 762 then 0x800017a2a3855918b5a38b68376627579ee else 0) else (if j = 767 then 0x800017d283811a6785fa9bed5799d5505bf else 0))) else (if j < 781 then (if j < 780 then (if j = 779 then 0x80001712bf8595c8cdd49aae581dc64a9b6 else 0) else (if j = 780 then 0x800018425e8b1b960a279b2c7769e0521cb else 0)) else (if j < 782 then (if j = 781 then 0x800018a66f8357772a169d6cb7a9e74adc4 else 0) else (if j = 782 then 0x800018965c91daa671ed9cec5799eb4f1bc else 0)))))

private theorem pass000 :
    segment (fun k => checkPair 383 oHint uHint (383+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 383 oHint uHint (383+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 383 oHint uHint (383+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 383 oHint uHint (383+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 383 oHint uHint (383+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 383 oHint uHint (383+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 383 oHint uHint (383+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 383 oHint uHint (383+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 383 oHint uHint (383+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 383 oHint uHint (383+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 383 oHint uHint (383+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 383 oHint uHint (383+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 383 oHint uHint (383+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 383 oHint uHint (383+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 383 oHint uHint (383+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 383 oHint uHint (383+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 383 oHint uHint (383+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 383 oHint uHint (383+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 383 oHint uHint (383+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 383 oHint uHint (383+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 383 oHint uHint (383+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 383 oHint uHint (383+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 383 oHint uHint (383+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 383 oHint uHint (383+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 383 oHint uHint (383+k)) 384 16 := by
  decide +kernel


theorem checked : Rows 383 384 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment pass144 (append_segment pass160 pass176)))) (append_segment (append_segment (append_segment pass192 (append_segment pass208 pass224)) (append_segment pass240 (append_segment pass256 pass272))) (append_segment (append_segment pass288 (append_segment pass304 pass320)) (append_segment (append_segment pass336 pass352) (append_segment pass368 pass384)))))

end Row383

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
