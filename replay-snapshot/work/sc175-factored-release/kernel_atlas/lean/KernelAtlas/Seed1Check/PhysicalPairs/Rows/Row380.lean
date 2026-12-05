import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row380

private def oHint (j : Nat) : Nat := (if j < 642 then (if j < 639 then (if j < 637 then (if j = 636 then 0xbe1afcc9b79ba4a9e4016f04eb6aff7ea19 else 0) else (if j < 638 then (if j = 637 then 0xbc574dd58a9b5e5b38018042bb0ace909f8 else 0) else (if j = 638 then 0xb59dfb55ff9ba8992c0168c9ca970a7762e else 0))) else (if j < 640 then (if j = 639 then 0xb9dd9b79eb9ba969200165886af71975a30 else 0) else (if j < 641 then (if j = 640 then 0xb91b8c91c1a0e18a680173470a9af781a15 else 0) else (if j = 641 then 0xc2194d8972a2216aa4017302ab76f38820f else 0)))) else (if j < 645 then (if j < 643 then (if j = 642 then 0xcad8ce4d55a81d6a902276c01c0714841f1 else 0) else (if j < 644 then (if j = 643 then 0xc3952edd2ea1591bbc3686c01b26c79c5d6 else 0) else (if j = 644 then 0xc6d53f0925a4d4fb74808cc01b7ad396db2 else 0))) else (if j < 708 then (if j < 707 then (if j = 645 then 0xc0dc3ca5caa1643990016c054b572977218 else 0) else (if j = 707 then 0xc4585e35749adf9ae00179806bcedf8e5fd else 0)) else (if j < 709 then (if j = 708 then 0xc3945f452d9b929bfc8c93c01aeaa4a959f else 0) else (if j = 709 then 0xc7d75ead1ea31a7b145d7e001bcacf965e0 else 0)))))

private def uHint (j : Nat) : Nat := (if j < 761 then (if j < 756 then (if j < 752 then (if j = 486 then 0x80001b71e07199f8e5a28fde94ee75ac17d else 0) else (if j < 754 then (if j = 752 then 0x800017d64f8d9d77b9c194a736ea285f5db else 0) else (if j = 754 then 0x8000173a8f8f9ab839ab91a7a6ee145e1f7 else 0))) else (if j < 757 then (if j = 756 then 0x800017ba8d7f1947e1fe92e8e6f20e581fc else 0) else (if j < 759 then (if j = 757 then 0x800018428a9698870dc296684749ff58def else 0) else (if j = 759 then 0x800018ae838897068e1c94e92769ff52df8 else 0)))) else (if j < 779 then (if j < 762 then (if j = 761 then 0x8000181ead8edbc8a92d94a626c60d649f9 else 0) else (if j < 767 then (if j = 762 then 0x800017aead83d8a929868d25d6fe195f616 else 0) else (if j = 767 then 0x800017e67281da9766089b697785b8599fd else 0))) else (if j < 781 then (if j < 780 then (if j = 779 then 0x8000172aaa865638a9e299aa4811a8545f6 else 0) else (if j = 780 then 0x8000185a508adba5f6359b28a749c35ba09 else 0)) else (if j < 782 then (if j = 781 then 0x800018b65f83d7b70e259ce8c789cb54e02 else 0) else (if j = 782 then 0x800018aa4c919ac65dfe9ca86779ce58dfb else 0)))))

private theorem pass000 :
    segment (fun k => checkPair 380 oHint uHint (380+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 380 oHint uHint (380+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 380 oHint uHint (380+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 380 oHint uHint (380+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 380 oHint uHint (380+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 380 oHint uHint (380+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 380 oHint uHint (380+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 380 oHint uHint (380+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 380 oHint uHint (380+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 380 oHint uHint (380+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 380 oHint uHint (380+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 380 oHint uHint (380+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 380 oHint uHint (380+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 380 oHint uHint (380+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 380 oHint uHint (380+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 380 oHint uHint (380+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 380 oHint uHint (380+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 380 oHint uHint (380+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 380 oHint uHint (380+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 380 oHint uHint (380+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 380 oHint uHint (380+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 380 oHint uHint (380+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 380 oHint uHint (380+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 380 oHint uHint (380+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 380 oHint uHint (380+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 380 oHint uHint (380+k)) 400 3 := by
  decide +kernel


theorem checked : Rows 380 381 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192)))) (append_segment (append_segment (append_segment pass208 (append_segment pass224 pass240)) (append_segment pass256 (append_segment pass272 pass288))) (append_segment (append_segment pass304 (append_segment pass320 pass336)) (append_segment (append_segment pass352 pass368) (append_segment pass384 pass400)))))

end Row380

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
