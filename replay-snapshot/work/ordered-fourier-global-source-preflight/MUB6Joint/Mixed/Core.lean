import NoFourMUBs.SeedAtlas.Cert
import NoFourMUBs.SeedAtlas.XShape
import Lean.Util.CollectAxioms

/-! A geometry-preserving alternative to attaching a fresh Stage C tree to each seed.
The Fourier constructor requires the published Fourier exclusion and an explicit containment.
-/
open Matrix Hadamard6 NoFourMUBs.Step2
noncomputable section
namespace NoFourMUBs.SeedAtlas.Mixed
open StageC

/-- Evidence for excluding a quartet on one affine phase enclosure. -/
inductive LocalMethod (P : RMat6) (U : Fin 4 → RMat6) (r n t lamF : ℝ) : Type 1
  | tree (cert : StageCCert ((1 / (2 * Real.pi)) • P) U (r / (2 * Real.pi)) (n / (2 * Real.pi))
    ((t * r + n) / (2 * Real.pi)) ((lamF * r + n) / (2 * Real.pi)))
  | fourier (exclusion : XExclusion (7/40)) (contain : ∀ w ν, wnorm w ≤ r → frob ν ≤ n →
      ∃ d, IsHorizontal d ∧ frob d ≤ 7/40 ∧
        Equivalent (phaseMat (P+(tang U w+ν))) (phaseMat (F6phase+d)))

  | direct (excl : ∀ w ν, wnorm w ≤ r → frob ν ≤ n →
      ¬ QuartetEdge (phaseMat (P + (tang U w + ν))))

namespace LocalMethod

/-- Use an exclusion on the original affine enclosure as a mixed-atlas local method. -/
def ofAffine {P : RMat6} {U : Fin 4 → RMat6} {r n t lamF : ℝ}
    (excl : ∀ (Q : RMat6) (N : Matrix I6 I6 ℤ) (w : Fin 4 → ℝ),
      wnorm w ≤ r → frob (Q - P - tang U w - wind N) ≤ n → ¬ QuartetEdge (phaseMat Q)) :
    LocalMethod P U r n t lamF := by
  apply LocalMethod.direct
  intro w ν hw hn
  refine excl (P + (tang U w + ν)) 0 w hw ?_
  have noWind : wind (0 : Matrix I6 I6 ℤ) = 0 := by
    ext i j
    simp [wind]
  have err : P + (tang U w + ν) - P - tang U w - wind 0 = ν := by
    rw [noWind, sub_zero]
    abel
  rwa [err]

#print axioms ofAffine
run_cmd do
  for ax in ← Lean.collectAxioms ``ofAffine do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end LocalMethod

/-- All original seed geometry and C1 data, with a choice of proved local exclusion. -/
structure SeedBallCert where
  theta0 : Fin 4 → ℝ
  Mth : Matrix (Fin 4) (Fin 4) ℝ
  r : ℝ
  o : ℤˣ
  P : RMat6
  U : Fin 4 → RMat6
  n : ℝ
  t : ℝ
  lamF : ℝ
  hMth : IsUnit Mth.det
  ht0 : 0 ≤ t
  hF0 : 0 ≤ lamF
  hcol : ∀ (w : Fin 4 → ℝ) (i : I6), colnorm (tang U w) i ≤ t * wnorm w
  hfrob : ∀ w : Fin 4 → ℝ, frob (tang U w) ≤ lamF * wnorm w
  /-- **C1** (SPEC §2, §11): for every `‖w‖ ≤ r`, `θ(w)` is strict and some representative of `f_o(θ(w))` up to row
  and column phases has phases `Q` with `‖Q − P − U w − 2πN‖ ≤ n`. -/
  hC1 : ∀ w : Fin 4 → ℝ, wnorm w ≤ r →
    0 < seedR (seedOf (theta0 + Mth *ᵥ w)) ∧
    ∃ Q : RMat6, ∃ N : Matrix I6 I6 ℤ, RepO o (seedOf (theta0 + Mth *ᵥ w)) (phaseMat Q) ∧
      frob (Q - P - tang U w - wind N) ≤ n
  method : LocalMethod P U r n t lamF

namespace SeedBallCert

variable (S : SeedBallCert)

/-- The seed phases `θ(w) = θ₀ + M_θ w`. -/
def θ (w : Fin 4 → ℝ) : Fin 4 → ℝ := S.theta0 + S.Mth *ᵥ w

lemma continuous_θ : Continuous S.θ :=
  continuous_const.add (continuous_const.matrix_mulVec continuous_id)

/-- The seed ball image: the Hadamard matched completions with orientation `o` at `θ(w)`, `‖w‖ ≤ r`. -/
def Ball (K : Mat6) : Prop :=
  Hadamard6.IsHadamard K ∧ ∃ w, wnorm w ≤ S.r ∧ MatchedO S.o (seedOf (S.θ w)) K

lemma strict {w : Fin 4 → ℝ} (hw : wnorm w ≤ S.r) : 0 < seedR (seedOf (S.θ w)) := (S.hC1 w hw).1

/-- **The enclosure:** every point of the seed ball image is equivalent to `e^{i(P + U w + ν)}`, `‖w‖ ≤ r`,
`‖ν‖ ≤ n`. -/
theorem enclosure {K : Mat6} (hK : S.Ball K) :
    ∃ w ν, wnorm w ≤ S.r ∧ frob ν ≤ S.n ∧ Equivalent K (phaseMat (S.P + (tang S.U w + ν))) := by
  obtain ⟨hKH, w, hw, hm⟩ := hK
  obtain ⟨hR, Q, N, hQ, hn⟩ := S.hC1 w hw
  refine ⟨w, Q - S.P - tang S.U w - wind N, hw, hn, ?_⟩
  have e : phaseMat Q = phaseMat (S.P + (tang S.U w + (Q - S.P - tang S.U w - wind N))) := by
    rw [← phaseMat_add_winding (S.P + (tang S.U w + (Q - S.P - tang S.U w - wind N))) N]
    congr 1
    simp only [wind]; abel
  rw [← e]
  exact hQ.equivalent_of_matched hR hKH hm


/-- Recover the pinned certificate when this seed uses a Stage C tree. -/
def asOriginal (cert : StageCCert ((1 / (2 * Real.pi)) • S.P) S.U (S.r / (2 * Real.pi)) (S.n / (2 * Real.pi))
    ((S.t * S.r + S.n) / (2 * Real.pi)) ((S.lamF * S.r + S.n) / (2 * Real.pi))) : NoFourMUBs.SeedAtlas.SeedBallCert where
  theta0 := S.theta0
  Mth := S.Mth
  r := S.r
  o := S.o
  P := S.P
  U := S.U
  n := S.n
  t := S.t
  lamF := S.lamF
  hMth := S.hMth
  ht0 := S.ht0
  hF0 := S.hF0
  hcol := S.hcol
  hfrob := S.hfrob
  hC1 := S.hC1
  stageC := cert

/-- Every previously certified seed is accepted with exactly its original chart and Stage C tree. -/
def ofOriginal (old : NoFourMUBs.SeedAtlas.SeedBallCert) : SeedBallCert where
  theta0 := old.theta0
  Mth := old.Mth
  r := old.r
  o := old.o
  P := old.P
  U := old.U
  n := old.n
  t := old.t
  lamF := old.lamF
  hMth := old.hMth
  ht0 := old.ht0
  hF0 := old.hF0
  hcol := old.hcol
  hfrob := old.hfrob
  hC1 := old.hC1
  method := .tree old.stageC

/-- The local methods exclude quartet edges on the same matched-matrix image. -/
theorem excludes {K : Mat6} (hK : S.Ball K) : ¬ QuartetEdge K := by
  cases S.method with
  | tree cert => exact (S.asOriginal cert).excludes hK
  | fourier x fits =>
    obtain ⟨w,ν,hw,hn,he⟩ := S.enclosure hK
    obtain ⟨d,hd,small,ef⟩ := fits w ν hw hn
    have link := equivalent_trans he ef
    exact fun h => x d hd small (isHadamard_of_equivalent link hK.1)
      (quartetEdge_of_equivalent link h)

  | direct excl =>
    obtain ⟨w,ν,hw,hn,he⟩ := S.enclosure hK
    exact fun hq => excl w ν hw hn (quartetEdge_of_equivalent he hq)

/-- The image also excludes equivalent representatives. -/
theorem excludes_of_equivalent {K M : Mat6} (hK : S.Ball K) (hMK : Equivalent M K) : ¬ QuartetEdge M :=
  fun hq => S.excludes hK (quartetEdge_of_equivalent hMK hq)

#print axioms excludes
run_cmd do
  for ax in ← Lean.collectAxioms ``excludes do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end SeedBallCert
end NoFourMUBs.SeedAtlas.Mixed
