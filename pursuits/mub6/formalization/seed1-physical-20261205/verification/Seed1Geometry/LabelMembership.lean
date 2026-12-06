import MUB6Joint.SecondArithmetic.Precision96.Labels
import Lean.Util.CollectAxioms
import Lean.Elab.Command
import Lean.Elab.Tactic.Omega

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.Seed1Geometry
open NoFourMUBs.KernelAtlas Seed1Precision96

private def key (a : Lab) : Nat × Nat × Nat × Nat × Nat × Nat :=
  (a.w1, a.w2, a.w3, a.w4, a.w5, a.sn)

private def defaultLabel : Lab := ⟨0,0,0,0,0,0⟩

private theorem key_injective : Function.Injective key := by
  intro a b e
  cases a
  cases b
  simp only [key, Prod.mk.injEq] at e
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := e
  rfl

private theorem chunk000 : ∀ b : Fin 32,
    key (labT2 (0 + b.val)) = key (labs2.getD (0 + b.val) defaultLabel) := by decide +kernel

private theorem chunk032 : ∀ b : Fin 32,
    key (labT2 (32 + b.val)) = key (labs2.getD (32 + b.val) defaultLabel) := by decide +kernel

private theorem chunk064 : ∀ b : Fin 32,
    key (labT2 (64 + b.val)) = key (labs2.getD (64 + b.val) defaultLabel) := by decide +kernel

private theorem chunk096 : ∀ b : Fin 32,
    key (labT2 (96 + b.val)) = key (labs2.getD (96 + b.val) defaultLabel) := by decide +kernel

private theorem chunk128 : ∀ b : Fin 32,
    key (labT2 (128 + b.val)) = key (labs2.getD (128 + b.val) defaultLabel) := by decide +kernel

private theorem chunk160 : ∀ b : Fin 32,
    key (labT2 (160 + b.val)) = key (labs2.getD (160 + b.val) defaultLabel) := by decide +kernel

private theorem chunk192 : ∀ b : Fin 32,
    key (labT2 (192 + b.val)) = key (labs2.getD (192 + b.val) defaultLabel) := by decide +kernel

private theorem chunk224 : ∀ b : Fin 32,
    key (labT2 (224 + b.val)) = key (labs2.getD (224 + b.val) defaultLabel) := by decide +kernel

private theorem chunk256 : ∀ b : Fin 32,
    key (labT2 (256 + b.val)) = key (labs2.getD (256 + b.val) defaultLabel) := by decide +kernel

private theorem chunk288 : ∀ b : Fin 32,
    key (labT2 (288 + b.val)) = key (labs2.getD (288 + b.val) defaultLabel) := by decide +kernel

private theorem chunk320 : ∀ b : Fin 32,
    key (labT2 (320 + b.val)) = key (labs2.getD (320 + b.val) defaultLabel) := by decide +kernel

private theorem chunk352 : ∀ b : Fin 32,
    key (labT2 (352 + b.val)) = key (labs2.getD (352 + b.val) defaultLabel) := by decide +kernel

private theorem chunk384 : ∀ b : Fin 32,
    key (labT2 (384 + b.val)) = key (labs2.getD (384 + b.val) defaultLabel) := by decide +kernel

private theorem chunk416 : ∀ b : Fin 32,
    key (labT2 (416 + b.val)) = key (labs2.getD (416 + b.val) defaultLabel) := by decide +kernel

private theorem chunk448 : ∀ b : Fin 32,
    key (labT2 (448 + b.val)) = key (labs2.getD (448 + b.val) defaultLabel) := by decide +kernel

private theorem chunk480 : ∀ b : Fin 32,
    key (labT2 (480 + b.val)) = key (labs2.getD (480 + b.val) defaultLabel) := by decide +kernel

private theorem chunk512 : ∀ b : Fin 32,
    key (labT2 (512 + b.val)) = key (labs2.getD (512 + b.val) defaultLabel) := by decide +kernel

private theorem chunk544 : ∀ b : Fin 32,
    key (labT2 (544 + b.val)) = key (labs2.getD (544 + b.val) defaultLabel) := by decide +kernel

private theorem chunk576 : ∀ b : Fin 32,
    key (labT2 (576 + b.val)) = key (labs2.getD (576 + b.val) defaultLabel) := by decide +kernel

private theorem chunk608 : ∀ b : Fin 32,
    key (labT2 (608 + b.val)) = key (labs2.getD (608 + b.val) defaultLabel) := by decide +kernel

private theorem chunk640 : ∀ b : Fin 32,
    key (labT2 (640 + b.val)) = key (labs2.getD (640 + b.val) defaultLabel) := by decide +kernel

private theorem chunk672 : ∀ b : Fin 32,
    key (labT2 (672 + b.val)) = key (labs2.getD (672 + b.val) defaultLabel) := by decide +kernel

private theorem chunk704 : ∀ b : Fin 32,
    key (labT2 (704 + b.val)) = key (labs2.getD (704 + b.val) defaultLabel) := by decide +kernel

private theorem chunk736 : ∀ b : Fin 32,
    key (labT2 (736 + b.val)) = key (labs2.getD (736 + b.val) defaultLabel) := by decide +kernel

private theorem chunk768 : ∀ b : Fin 15,
    key (labT2 (768 + b.val)) = key (labs2.getD (768 + b.val) defaultLabel) := by decide +kernel

private theorem key_at_index (b : Nat) (hb : b < 783) :
    key (labT2 b) = key (labs2.getD b defaultLabel) := by
  by_cases h0 : b < 32
  · have h : b - 0 < 32 := by omega
    have e := chunk000 ⟨b - 0, h⟩
    have eq : 0 + (b - 0) = b := by omega
    simpa only [eq] using e
  by_cases h32 : b < 64
  · have h : b - 32 < 32 := by omega
    have e := chunk032 ⟨b - 32, h⟩
    have eq : 32 + (b - 32) = b := by omega
    simpa only [eq] using e
  by_cases h64 : b < 96
  · have h : b - 64 < 32 := by omega
    have e := chunk064 ⟨b - 64, h⟩
    have eq : 64 + (b - 64) = b := by omega
    simpa only [eq] using e
  by_cases h96 : b < 128
  · have h : b - 96 < 32 := by omega
    have e := chunk096 ⟨b - 96, h⟩
    have eq : 96 + (b - 96) = b := by omega
    simpa only [eq] using e
  by_cases h128 : b < 160
  · have h : b - 128 < 32 := by omega
    have e := chunk128 ⟨b - 128, h⟩
    have eq : 128 + (b - 128) = b := by omega
    simpa only [eq] using e
  by_cases h160 : b < 192
  · have h : b - 160 < 32 := by omega
    have e := chunk160 ⟨b - 160, h⟩
    have eq : 160 + (b - 160) = b := by omega
    simpa only [eq] using e
  by_cases h192 : b < 224
  · have h : b - 192 < 32 := by omega
    have e := chunk192 ⟨b - 192, h⟩
    have eq : 192 + (b - 192) = b := by omega
    simpa only [eq] using e
  by_cases h224 : b < 256
  · have h : b - 224 < 32 := by omega
    have e := chunk224 ⟨b - 224, h⟩
    have eq : 224 + (b - 224) = b := by omega
    simpa only [eq] using e
  by_cases h256 : b < 288
  · have h : b - 256 < 32 := by omega
    have e := chunk256 ⟨b - 256, h⟩
    have eq : 256 + (b - 256) = b := by omega
    simpa only [eq] using e
  by_cases h288 : b < 320
  · have h : b - 288 < 32 := by omega
    have e := chunk288 ⟨b - 288, h⟩
    have eq : 288 + (b - 288) = b := by omega
    simpa only [eq] using e
  by_cases h320 : b < 352
  · have h : b - 320 < 32 := by omega
    have e := chunk320 ⟨b - 320, h⟩
    have eq : 320 + (b - 320) = b := by omega
    simpa only [eq] using e
  by_cases h352 : b < 384
  · have h : b - 352 < 32 := by omega
    have e := chunk352 ⟨b - 352, h⟩
    have eq : 352 + (b - 352) = b := by omega
    simpa only [eq] using e
  by_cases h384 : b < 416
  · have h : b - 384 < 32 := by omega
    have e := chunk384 ⟨b - 384, h⟩
    have eq : 384 + (b - 384) = b := by omega
    simpa only [eq] using e
  by_cases h416 : b < 448
  · have h : b - 416 < 32 := by omega
    have e := chunk416 ⟨b - 416, h⟩
    have eq : 416 + (b - 416) = b := by omega
    simpa only [eq] using e
  by_cases h448 : b < 480
  · have h : b - 448 < 32 := by omega
    have e := chunk448 ⟨b - 448, h⟩
    have eq : 448 + (b - 448) = b := by omega
    simpa only [eq] using e
  by_cases h480 : b < 512
  · have h : b - 480 < 32 := by omega
    have e := chunk480 ⟨b - 480, h⟩
    have eq : 480 + (b - 480) = b := by omega
    simpa only [eq] using e
  by_cases h512 : b < 544
  · have h : b - 512 < 32 := by omega
    have e := chunk512 ⟨b - 512, h⟩
    have eq : 512 + (b - 512) = b := by omega
    simpa only [eq] using e
  by_cases h544 : b < 576
  · have h : b - 544 < 32 := by omega
    have e := chunk544 ⟨b - 544, h⟩
    have eq : 544 + (b - 544) = b := by omega
    simpa only [eq] using e
  by_cases h576 : b < 608
  · have h : b - 576 < 32 := by omega
    have e := chunk576 ⟨b - 576, h⟩
    have eq : 576 + (b - 576) = b := by omega
    simpa only [eq] using e
  by_cases h608 : b < 640
  · have h : b - 608 < 32 := by omega
    have e := chunk608 ⟨b - 608, h⟩
    have eq : 608 + (b - 608) = b := by omega
    simpa only [eq] using e
  by_cases h640 : b < 672
  · have h : b - 640 < 32 := by omega
    have e := chunk640 ⟨b - 640, h⟩
    have eq : 640 + (b - 640) = b := by omega
    simpa only [eq] using e
  by_cases h672 : b < 704
  · have h : b - 672 < 32 := by omega
    have e := chunk672 ⟨b - 672, h⟩
    have eq : 672 + (b - 672) = b := by omega
    simpa only [eq] using e
  by_cases h704 : b < 736
  · have h : b - 704 < 32 := by omega
    have e := chunk704 ⟨b - 704, h⟩
    have eq : 704 + (b - 704) = b := by omega
    simpa only [eq] using e
  by_cases h736 : b < 768
  · have h : b - 736 < 32 := by omega
    have e := chunk736 ⟨b - 736, h⟩
    have eq : 736 + (b - 736) = b := by omega
    simpa only [eq] using e
  have h : b - 768 < 15 := by omega
  have e := chunk768 ⟨b - 768, h⟩
  have eq : 768 + (b - 768) = b := by omega
  simpa only [eq] using e


/-- Every indexed label used by the seed1 replay belongs to its original released label list. -/
theorem all_labels (b : Nat) (hb : b < 783) : labT2 b ∈ labs2 := by
  have length : 783 ≤ labs2.length := by decide +kernel
  have hb' := Nat.lt_of_lt_of_le hb length
  have e := key_injective (key_at_index b hb)
  change labT2 b = labs2.getD b defaultLabel at e
  rw [e, ← List.getElem_eq_getD (h := hb') defaultLabel]
  exact List.getElem_mem hb'

#print axioms all_labels
run_cmd do
  for ax in ← Lean.collectAxioms ``all_labels do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.Seed1Geometry
