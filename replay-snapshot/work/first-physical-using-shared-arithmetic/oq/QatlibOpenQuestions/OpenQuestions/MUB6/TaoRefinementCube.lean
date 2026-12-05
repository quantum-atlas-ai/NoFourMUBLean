module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoRefinementGeometry
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoCoarseWitnesses
import Lean.Util.CollectAxioms

/-!
# Fixed source parent mask and two-step bisection into the original M=12 labels

oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.TaoRefined

open QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover

/-- Read the M=6 parent mask component shared by all M=12 records. -/
def initialBit (r : Nat) : Bool := (TaoM12.lookup TaoM12.parentWords (r/64)).testBit (r%64)

private def coarseCheck (r : Nat) : Bool :=
  initialBit r || (TaoPhaseGrid.coarseWitnesses.map Prod.fst).contains r

set_option maxRecDepth 10000
private theorem c0 : checkRange 0 coarseCheck 128 = true := by decide +kernel
private theorem c128 : checkRange 128 coarseCheck 128 = true := by decide +kernel
private theorem c256 : checkRange 256 coarseCheck 128 = true := by decide +kernel
private theorem c384 : checkRange 384 coarseCheck 128 = true := by decide +kernel
private theorem c512 : checkRange 512 coarseCheck 128 = true := by decide +kernel
private theorem c640 : checkRange 640 coarseCheck 128 = true := by decide +kernel
private theorem c768 : checkRange 768 coarseCheck 128 = true := by decide +kernel
private theorem c896 : checkRange 896 coarseCheck 128 = true := by decide +kernel
private theorem c1024 : checkRange 1024 coarseCheck 128 = true := by decide +kernel
private theorem c1152 : checkRange 1152 coarseCheck 128 = true := by decide +kernel
private theorem c1280 : checkRange 1280 coarseCheck 128 = true := by decide +kernel
private theorem c1408 : checkRange 1408 coarseCheck 128 = true := by decide +kernel
private theorem c1536 : checkRange 1536 coarseCheck 128 = true := by decide +kernel
private theorem c1664 : checkRange 1664 coarseCheck 128 = true := by decide +kernel
private theorem c1792 : checkRange 1792 coarseCheck 128 = true := by decide +kernel
private theorem c1920 : checkRange 1920 coarseCheck 128 = true := by decide +kernel
private theorem c2048 : checkRange 2048 coarseCheck 128 = true := by decide +kernel
private theorem c2176 : checkRange 2176 coarseCheck 128 = true := by decide +kernel
private theorem c2304 : checkRange 2304 coarseCheck 128 = true := by decide +kernel
private theorem c2432 : checkRange 2432 coarseCheck 128 = true := by decide +kernel
private theorem c2560 : checkRange 2560 coarseCheck 128 = true := by decide +kernel
private theorem c2688 : checkRange 2688 coarseCheck 128 = true := by decide +kernel
private theorem c2816 : checkRange 2816 coarseCheck 128 = true := by decide +kernel
private theorem c2944 : checkRange 2944 coarseCheck 128 = true := by decide +kernel
private theorem c3072 : checkRange 3072 coarseCheck 128 = true := by decide +kernel
private theorem c3200 : checkRange 3200 coarseCheck 128 = true := by decide +kernel
private theorem c3328 : checkRange 3328 coarseCheck 128 = true := by decide +kernel
private theorem c3456 : checkRange 3456 coarseCheck 128 = true := by decide +kernel
private theorem c3584 : checkRange 3584 coarseCheck 128 = true := by decide +kernel
private theorem c3712 : checkRange 3712 coarseCheck 128 = true := by decide +kernel
private theorem c3840 : checkRange 3840 coarseCheck 128 = true := by decide +kernel
private theorem c3968 : checkRange 3968 coarseCheck 128 = true := by decide +kernel
private theorem c4096 : checkRange 4096 coarseCheck 128 = true := by decide +kernel
private theorem c4224 : checkRange 4224 coarseCheck 128 = true := by decide +kernel
private theorem c4352 : checkRange 4352 coarseCheck 128 = true := by decide +kernel
private theorem c4480 : checkRange 4480 coarseCheck 128 = true := by decide +kernel
private theorem c4608 : checkRange 4608 coarseCheck 128 = true := by decide +kernel
private theorem c4736 : checkRange 4736 coarseCheck 128 = true := by decide +kernel
private theorem c4864 : checkRange 4864 coarseCheck 128 = true := by decide +kernel
private theorem c4992 : checkRange 4992 coarseCheck 128 = true := by decide +kernel
private theorem c5120 : checkRange 5120 coarseCheck 128 = true := by decide +kernel
private theorem c5248 : checkRange 5248 coarseCheck 128 = true := by decide +kernel
private theorem c5376 : checkRange 5376 coarseCheck 128 = true := by decide +kernel
private theorem c5504 : checkRange 5504 coarseCheck 128 = true := by decide +kernel
private theorem c5632 : checkRange 5632 coarseCheck 128 = true := by decide +kernel
private theorem c5760 : checkRange 5760 coarseCheck 128 = true := by decide +kernel
private theorem c5888 : checkRange 5888 coarseCheck 128 = true := by decide +kernel
private theorem c6016 : checkRange 6016 coarseCheck 128 = true := by decide +kernel
private theorem c6144 : checkRange 6144 coarseCheck 128 = true := by decide +kernel
private theorem c6272 : checkRange 6272 coarseCheck 128 = true := by decide +kernel
private theorem c6400 : checkRange 6400 coarseCheck 128 = true := by decide +kernel
private theorem c6528 : checkRange 6528 coarseCheck 128 = true := by decide +kernel
private theorem c6656 : checkRange 6656 coarseCheck 128 = true := by decide +kernel
private theorem c6784 : checkRange 6784 coarseCheck 128 = true := by decide +kernel
private theorem c6912 : checkRange 6912 coarseCheck 128 = true := by decide +kernel
private theorem c7040 : checkRange 7040 coarseCheck 128 = true := by decide +kernel
private theorem c7168 : checkRange 7168 coarseCheck 128 = true := by decide +kernel
private theorem c7296 : checkRange 7296 coarseCheck 128 = true := by decide +kernel
private theorem c7424 : checkRange 7424 coarseCheck 128 = true := by decide +kernel
private theorem c7552 : checkRange 7552 coarseCheck 128 = true := by decide +kernel
private theorem c7680 : checkRange 7680 coarseCheck 96 = true := by decide +kernel

private theorem coarseChecked : checkRange 0 coarseCheck 7776 = true :=
  (checked_append 0 coarseCheck 3840 3936
    (checked_append 0 coarseCheck 1920 1920
    (checked_append 0 coarseCheck 896 1024
    (checked_append 0 coarseCheck 384 512
    (checked_append 0 coarseCheck 128 256
    c0 (checked_append 128 coarseCheck 128 128
    c128 c256)) (checked_append 384 coarseCheck 256 256
    (checked_append 384 coarseCheck 128 128
    c384 c512) (checked_append 640 coarseCheck 128 128
    c640 c768))) (checked_append 896 coarseCheck 512 512
    (checked_append 896 coarseCheck 256 256
    (checked_append 896 coarseCheck 128 128
    c896 c1024) (checked_append 1152 coarseCheck 128 128
    c1152 c1280)) (checked_append 1408 coarseCheck 256 256
    (checked_append 1408 coarseCheck 128 128
    c1408 c1536) (checked_append 1664 coarseCheck 128 128
    c1664 c1792)))) (checked_append 1920 coarseCheck 896 1024
    (checked_append 1920 coarseCheck 384 512
    (checked_append 1920 coarseCheck 128 256
    c1920 (checked_append 2048 coarseCheck 128 128
    c2048 c2176)) (checked_append 2304 coarseCheck 256 256
    (checked_append 2304 coarseCheck 128 128
    c2304 c2432) (checked_append 2560 coarseCheck 128 128
    c2560 c2688))) (checked_append 2816 coarseCheck 512 512
    (checked_append 2816 coarseCheck 256 256
    (checked_append 2816 coarseCheck 128 128
    c2816 c2944) (checked_append 3072 coarseCheck 128 128
    c3072 c3200)) (checked_append 3328 coarseCheck 256 256
    (checked_append 3328 coarseCheck 128 128
    c3328 c3456) (checked_append 3584 coarseCheck 128 128
    c3584 c3712))))) (checked_append 3840 coarseCheck 1920 2016
    (checked_append 3840 coarseCheck 896 1024
    (checked_append 3840 coarseCheck 384 512
    (checked_append 3840 coarseCheck 128 256
    c3840 (checked_append 3968 coarseCheck 128 128
    c3968 c4096)) (checked_append 4224 coarseCheck 256 256
    (checked_append 4224 coarseCheck 128 128
    c4224 c4352) (checked_append 4480 coarseCheck 128 128
    c4480 c4608))) (checked_append 4736 coarseCheck 512 512
    (checked_append 4736 coarseCheck 256 256
    (checked_append 4736 coarseCheck 128 128
    c4736 c4864) (checked_append 4992 coarseCheck 128 128
    c4992 c5120)) (checked_append 5248 coarseCheck 256 256
    (checked_append 5248 coarseCheck 128 128
    c5248 c5376) (checked_append 5504 coarseCheck 128 128
    c5504 c5632)))) (checked_append 5760 coarseCheck 1024 992
    (checked_append 5760 coarseCheck 512 512
    (checked_append 5760 coarseCheck 256 256
    (checked_append 5760 coarseCheck 128 128
    c5760 c5888) (checked_append 6016 coarseCheck 128 128
    c6016 c6144)) (checked_append 6272 coarseCheck 256 256
    (checked_append 6272 coarseCheck 128 128
    c6272 c6400) (checked_append 6528 coarseCheck 128 128
    c6528 c6656))) (checked_append 6784 coarseCheck 512 480
    (checked_append 6784 coarseCheck 256 256
    (checked_append 6784 coarseCheck 128 128
    c6784 c6912) (checked_append 7040 coarseCheck 128 128
    c7040 c7168)) (checked_append 7296 coarseCheck 256 224
    (checked_append 7296 coarseCheck 128 128
    c7296 c7424) (checked_append 7552 coarseCheck 128 96
    c7552 c7680))))))

theorem coarse_bit {r : Nat} (hlt : r < 7776) (hn : r ∉ TaoPhaseGrid.coarseWitnesses.map Prod.fst) : initialBit r = true := by
  have hc := checked_at 0 coarseCheck (len := 7776) coarseChecked r (Nat.zero_le _) hlt
  simpa [coarseCheck, hn] using hc

/-- Repacking the five original base-six digits recovers each original index. -/
theorem pack_coarse {n : Nat} (hn : n < 7776) : radixCode 6 (component 6 n) = n := by
  norm_num [radixCode, component, Fin.sum_univ_succ]
  omega

/-- The first retained-cover contract, using the exact 264 published reject rows. -/
def CoarseCover : Prop :=
  ∀ (u : Fin 5 → ℝ), (∀ i, 0 ≤ u i ∧ u i ≤ 1) → UnbiasedPhases u →
    ∃ r, r < 7776 ∧ r ∉ TaoPhaseGrid.coarseWitnesses.map Prod.fst ∧ InBox 6 (component 6 r) u

/-- The entry statement of the verified M=12 mathematical sieve. -/
def PhysicalTwelve : Prop :=
  ∀ n : Fin 248832, TaoM12.survivingParent n.val = true →
    (∃ k : Fin 24240, TaoM12.retainedId k = n.val) ∨ ∃ c : Fin 6,
      TaoBoxes.Excluded (fun i => TaoBoxes.middle 12 (TaoM12.inputDigit n.val i) -
        (TaoM12.sourceExponent c i : ℝ)/3) (1/(2*(12 : ℝ)))

/-- Some original M=12 retained entry contains each unbiased phase vector in the closed cube. -/
theorem twelve_cover_of_coarse (coarse : CoarseCover) (verified : PhysicalTwelve) (u : Fin 5 → ℝ)
    (cube : ∀ i, 0 ≤ u i ∧ u i ≤ 1) (hu : UnbiasedPhases u) :
    ∃ k : Fin 24240, InBox 12 (component 12 (TaoM12.retainedId k)) u := by
  obtain ⟨r, hrlt, hn, inside⟩ := coarse u cube hu
  choose bits hb using fun i => split_coordinate (m := 6) (by decide) (inside i)
  let newDigits := fun i => 2*component 6 r i + (bits i).val
  have dlt (i : Fin 5) : newDigits i < 12 := by
    have h0 : component 6 r i < 6 := Nat.mod_lt _ (by decide)
    have := (bits i).isLt
    dsimp [newDigits]; omega
  let code := radixCode 12 newDigits
  have hcode : code < 248832 := by
    have h0 := dlt 0; have h1 := dlt 1; have h2 := dlt 2; have h3 := dlt 3; have h4 := dlt 4
    norm_num [code, radixCode, Fin.sum_univ_succ]
    omega
  have digit (i : Fin 5) : TaoM12.inputDigit code i = newDigits i :=
    decode_source (Or.inl rfl) newDigits dlt i
  have half (i : Fin 5) : TaoM12.inputDigit code i/2 = component 6 r i := by
    rw [digit]
    have := (bits i).isLt
    dsimp [newDigits]; omega
  have parent : TaoM12.parentId code = r := by
    unfold TaoM12.parentId
    simp_rw [half]
    exact pack_coarse hrlt
  have hp : TaoM12.survivingParent code = true := by
    simpa [TaoM12.survivingParent, parent, initialBit] using coarse_bit hrlt hn
  have child : InBox 12 (TaoM12.inputDigit code) u := by
    intro i
    rw [digit]
    exact hb i
  rcases verified ⟨code,hcode⟩ hp with ⟨k, hk⟩ | ⟨c, hc⟩
  · exact ⟨k, by rw [hk]; exact child⟩
  · exact (not_excluded_of_point child hu c hc).elim

/-- The complete actual 6→12→24→48→96 retained alternative for every unbiased phase vector. -/
theorem cube_to_terminal_of_coarse (coarse : CoarseCover) (h12 : PhysicalTwelve) (h24 : PhysicalClassification level24)
    (h48 : PhysicalClassification level48) (h96 : PhysicalClassification level96)
    (u : Fin 5 → ℝ) (cube : ∀ i, 0 ≤ u i ∧ u i ≤ 1) (hu : UnbiasedPhases u) :
    ∃ j : Fin 6270, InBox 96 (component 96 (level96.keptCode j.val)) u := by
  obtain ⟨k, hk⟩ := twelve_cover_of_coarse coarse h12 u cube hu
  exact from_twelve_to_terminal h24 h48 h96 hu hk

run_cmd do
  for n in [``coarse_bit, ``twelve_cover_of_coarse, ``cube_to_terminal_of_coarse] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "{n} uses {a}"

end QatlibOpenQuestions.MUB6.TaoRefined
