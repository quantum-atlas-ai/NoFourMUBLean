module

public import QatlibOpenQuestions.OpenQuestions.MUB6.PublishedFlat.Circuit
public import QatlibOpenQuestions.OpenQuestions.MUB6.PublishedFlat.Model
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasPublishedSideRoot
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From the evaluated Laurent identities to the four weighted matrix defects

This is the matched-flatness calculation of NoFourMUBs/L1/{SideGram,SideFormulas,FlatMatrix,FlatBridge} at 827b48379bf52fc0272654afe54f682f7eb77036, with side identities from Step2/SideAlg and the elementary root alternative from L1/SideCover. Existing OQ results supply the normalized-side algebra and the full forced-completion Gram equation.
oq_supports: mub6
-/

/-
MIT License

Copyright (c) 2026 Joseph Tindall and Mateo Cárdenes Wuttig

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

section

open ComplexConjugate
namespace QatlibOpenQuestions.MUB6.SeedAtlas.PublishedSide
lemma pi_eq {u v π h : ℂ} (hh : h ≠ 0) (hu : u * conj u = 1) (hv : v * conj v = 1) :
    π = ((-π * h ^ 2 * conj u * conj v) / (h * conj h)) * (-(u * v) * conj h / h) := by
  have hc : conj h ≠ 0 := (map_ne_zero _).mpr hh
  field_simp
  linear_combination (-π * (v * conj v)) * hu + (-π) * hv


end QatlibOpenQuestions.MUB6.SeedAtlas.PublishedSide

end

section

open ComplexConjugate
namespace QatlibOpenQuestions.MUB6.SeedAtlas.PublishedFlat.L1
theorem eq_or_eq_conj_of_roots {w ζ P S : ℂ} (hw1 : w * conj w = P) (hw2 : w + conj w = S)
    (hz1 : ζ * conj ζ = P) (hz2 : ζ + conj ζ = S) : w = ζ ∨ w = conj ζ := by
  have : (w - ζ) * (w - conj ζ) = 0 := by linear_combination hz1 - hw1 - w * hz2 + w * hw2
  rcases mul_eq_zero.1 this with h | h
  · exact Or.inl (sub_eq_zero.1 h)
  · exact Or.inr (sub_eq_zero.1 h)


end QatlibOpenQuestions.MUB6.SeedAtlas.PublishedFlat.L1

end

section

/-!
# The Gram invariants of a side

For Gram data `(s, t, r)` (the entries `G₂₁, G₃₁, G₃₂` of `G = B B*` for a normalised side `B`): the
invariants `X, p, J, g, η, χ, R` of `PROOF.md` Step 2.1, the domain inequalities of `SIDE_EXISTENCE.md` §2, and
the norm identities `|Pⱼ|² = g² + cⱼ χ + cⱼ² η` (6), which make `P₀, P₁, P₂` nonzero when `R > 0`.
-/

open ComplexConjugate QatlibOpenQuestions.MUB6.SeedAtlas.PublishedSide

noncomputable section

namespace QatlibOpenQuestions.MUB6.SeedAtlas.PublishedFlat.L1

/-! ### The Gram invariants (as in `Step2/Statements.lean`) -/

def gX (s : ℂ) : ℝ := Complex.normSq s
def gPs (s t r : ℂ) : ℝ := gX s + gX t + gX r
def gJ (s t r : ℂ) : ℝ := 2 * (s * r * conj t).re
def gG (s t r : ℂ) : ℝ := 27 - 3 * gPs s t r + gJ s t r
def gEta (s t r : ℂ) : ℝ := 9 - gPs s t r + gJ s t r
def gChi (s t r : ℂ) : ℝ :=
  gX s * gX t + gX s * gX r + gX t * gX r - gX s * gX t * gX r - (gPs s t r - 9) * (gPs s t r - 18) +
    (gPs s t r - 15) * gJ s t r
def gR (s t r : ℂ) : ℝ := 4 * gG s t r ^ 2 * gEta s t r - gChi s t r ^ 2

theorem cast_normSq (z : ℂ) : ((Complex.normSq z : ℝ) : ℂ) = z * conj z := (Complex.mul_conj z).symm

theorem cast_twoRe (z : ℂ) : ((2 * z.re : ℝ) : ℂ) = z + conj z := by
  rw [Complex.add_conj]

theorem cast_gJ (s t r : ℂ) : ((gJ s t r : ℝ) : ℂ) = s * r * conj t + conj s * conj r * t := by
  rw [gJ, cast_twoRe]; simp [map_mul]

/-! ### The domain inequalities (`SIDE_EXISTENCE.md` §2) -/

theorem domain {s t r : ℂ} (hR : 0 < gR s t r) (hdet : 0 ≤ 27 - 3 * gPs s t r - gJ s t r) :
    0 < gEta s t r ∧ 0 < gG s t r ∧ gX s < 9 ∧ gX t < 9 := by
  have hη : 0 < gEta s t r := by
    by_contra h
    have : gR s t r ≤ 0 := by
      unfold gR; nlinarith [sq_nonneg (gG s t r), sq_nonneg (gChi s t r)]
    linarith
  have hX : 0 ≤ gX s := Complex.normSq_nonneg _
  have hY : 0 ≤ gX t := Complex.normSq_nonneg _
  have hZ : 0 ≤ gX r := Complex.normSq_nonneg _
  have hp : gPs s t r < 9 := by unfold gEta at hη; linarith
  refine ⟨hη, ?_, ?_, ?_⟩
  · unfold gG; unfold gEta at hη; linarith
  · unfold gPs at hp; linarith
  · unfold gPs at hp; linarith

/-! ### The norm identities (6) -/

/-- `|Pⱼ|² = g² + cⱼ χ + cⱼ² η` for `j = 0, 1, 2`, with `c₀ = 9 − |r|²`, `c₁ = 9 − |t|²`,
`c₂ = 9 − |s|²`. -/
theorem normSq_P (s t r : ℂ) :
    Complex.normSq (P0 s t r) = gG s t r ^ 2 + cR r * gChi s t r + cR r ^ 2 * gEta s t r ∧
    Complex.normSq (P1 s t r) = gG s t r ^ 2 + cR t * gChi s t r + cR t ^ 2 * gEta s t r ∧
    Complex.normSq (P2 s t r) = gG s t r ^ 2 + cR s * gChi s t r + cR s ^ 2 * gEta s t r := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Complex.ofReal_injective <;>
    simp only [cast_normSq, P0, P1, P2, map_add, map_mul, map_pow, Complex.conj_conj, Complex.conj_ofReal] <;>
    push_cast [gG, gEta, gChi, gPs, gX, cR, cast_gJ, cast_normSq] <;> ring

theorem ne_of_norm {P : ℂ} {g η χ c : ℝ} (hη : 0 < η) (hR : 0 < 4 * g ^ 2 * η - χ ^ 2)
    (hn : Complex.normSq P = g ^ 2 + c * χ + c ^ 2 * η) : P ≠ 0 := by
  intro h0
  rw [h0, Complex.normSq_zero] at hn
  nlinarith [sq_nonneg (2 * c * η + χ)]

/-- `R > 0` (with `det (6 I − G) ≥ 0`) makes `P₀, P₁, P₂` nonzero. -/
theorem P_ne_gram {s t r : ℂ} (hR : 0 < gR s t r) (hdet : 0 ≤ 27 - 3 * gPs s t r - gJ s t r) :
    P0 s t r ≠ 0 ∧ P1 s t r ≠ 0 ∧ P2 s t r ≠ 0 := by
  obtain ⟨hη, -, -, -⟩ := domain hR hdet
  obtain ⟨n0, n1, n2⟩ := normSq_P s t r
  exact ⟨ne_of_norm hη hR n0, ne_of_norm hη hR n1, ne_of_norm hη hR n2⟩

end QatlibOpenQuestions.MUB6.SeedAtlas.PublishedFlat.L1

end

section

/-!
# Products and permanent of an actual side

`FLATNESS.md` §3: for a normalised phase side `(1; x; y)` with Gram data `(s, t, r)`, signature `T` and
`g = |det|² > 0`, put `z = T / g`.  If `z z̄ = η` and `g (z + z̄) = χ` and `P₀, P₁, P₂ ≠ 0`, then the conjugate
row products and permanent are rational in `(s, t, r, z)`:
`λⱼ P̄ⱼ = g + cⱼ z̄` with `λ₀ = −u v h̄ / h`, `λ₁ = −v h̄ / h`, `λ₂ = −u h̄ / h` (`SideAlg.lam_eq`), so
`ū = λ̄₀ λ₁`, `v̄ = λ̄₀ λ₂`, `π = z λ₀`.
-/

open ComplexConjugate QatlibOpenQuestions.MUB6.SeedAtlas.PublishedSide

noncomputable section

namespace QatlibOpenQuestions.MUB6.SeedAtlas.PublishedFlat.L1

/-- The algebra of `side_formulas`, for abstract `u, v, π, h` satisfying the three Laurent identities. -/
lemma side_formulas_core {u v π h P0 P1 P2 : ℂ} {g c0 c1 c2 η χ : ℝ}
    (hu : u * conj u = 1) (hv : v * conj v = 1) (hh : h * conj h = (g : ℂ)) (hg0 : 0 < g)
    (I0 : h ^ 2 = u * v * (c0 : ℂ) * conj π - u * v * conj P0)
    (I1 : h ^ 2 = u * v * (c1 : ℂ) * conj π - v * conj P1)
    (I2 : h ^ 2 = u * v * (c2 : ℂ) * conj π - u * conj P2)
    (hzz : ((-π * h ^ 2 * conj u * conj v) / g) * conj ((-π * h ^ 2 * conj u * conj v) / g) = η)
    (hzs : (g : ℂ) * ((-π * h ^ 2 * conj u * conj v) / g + conj ((-π * h ^ 2 * conj u * conj v) / g)) = χ)
    (hP0 : P0 ≠ 0) (hP1 : P1 ≠ 0) (hP2 : P2 ≠ 0) :
    let z := (-π * h ^ 2 * conj u * conj v) / g
    conj u = ((g : ℂ) + c0 * z) * ((g : ℂ) + c1 * conj z) / (P0 * conj P1) ∧
    conj v = ((g : ℂ) + c0 * z) * ((g : ℂ) + c2 * conj z) / (P0 * conj P2) ∧
    conj π = ((χ : ℂ) + c0 * η - g * z) / P0 ∧
    conj u * π = ((g : ℂ) * z + c1 * η) / conj P1 ∧
    conj v * π = ((g : ℂ) * z + c2 * η) / conj P2 := by
  intro z
  have hh0 : h ≠ 0 := by
    rintro rfl
    have : ((g : ℝ) : ℂ) = 0 := by rw [← hh]; simp
    exact hg0.ne' (by exact_mod_cast this)
  have hhc : conj h ≠ 0 := (map_ne_zero _).mpr hh0
  have hP1c : conj P1 ≠ 0 := (map_ne_zero _).mpr hP1
  have hP2c : conj P2 ≠ 0 := (map_ne_zero _).mpr hP2
  have L0 := lam_eq hh0 _ I0
  have L1 := lam_eq hh0 _ I1
  have L2 := lam_eq hh0 _ I2
  rw [hh] at L0 L1 L2
  change _ = _ + _ * conj z at L0 L1 L2
  have L0c := congrArg conj L0
  simp only [map_mul, map_add, Complex.conj_ofReal, Complex.conj_conj] at L0c
  have Kpi : z * (-(u * v) * conj h / h) = π := by
    have := pi_eq (π := π) hh0 hu hv
    rw [hh] at this
    exact this.symm
  have K1 : conj (-(u * v) * conj h / h) * (-v * conj h / h) = conj u := by
    simp only [map_div₀, map_mul, map_neg, Complex.conj_conj]
    field_simp
    linear_combination (conj u) * hv
  have K2 : conj (-(u * v) * conj h / h) * (-u * conj h / h) = conj v := by
    simp only [map_div₀, map_mul, map_neg, Complex.conj_conj]
    field_simp
    linear_combination (conj v) * hu
  have N0 : conj (-(u * v) * conj h / h) * (-(u * v) * conj h / h) = 1 := by
    simp only [map_div₀, map_mul, map_neg, Complex.conj_conj]
    field_simp
    linear_combination (u * conj u) * hv + hu
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [eq_div_iff (mul_ne_zero hP0 hP1c)]
    linear_combination (-(P0 * conj P1)) * K1 + (-v * conj h / h * conj P1) * L0c
      + ((g : ℂ) + c0 * z) * L1
  · rw [eq_div_iff (mul_ne_zero hP0 hP2c)]
    linear_combination (-(P0 * conj P2)) * K2 + (-u * conj h / h * conj P2) * L0c
      + ((g : ℂ) + c0 * z) * L2
  · rw [eq_div_iff hP0]
    have Kc := congrArg conj Kpi
    simp only [map_mul] at Kc
    linear_combination (-P0) * Kc + conj z * L0c + (c0 : ℂ) * hzz + hzs
  · rw [eq_div_iff hP1c]
    linear_combination (-π * conj P1) * K1
      + (-(conj (-(u * v) * conj h / h) * (-v * conj h / h) * conj P1)) * Kpi
      + (z * (-v * conj h / h) * conj P1) * N0 + z * L1 + (c1 : ℂ) * hzz
  · rw [eq_div_iff hP2c]
    linear_combination (-π * conj P2) * K2
      + (-(conj (-(u * v) * conj h / h) * (-u * conj h / h) * conj P2)) * Kpi
      + (z * (-u * conj h / h) * conj P2) * N0 + z * L2 + (c2 : ℂ) * hzz

theorem side_formulas {x y : Fin 3 → ℂ} (hx : ∀ j, Complex.normSq (x j) = 1)
    (hy : ∀ j, Complex.normSq (y j) = 1) {g η χ : ℝ}
    (hg : gS (sS x) (sS y) (rS x y) = g) (hg0 : 0 < g)
    (hzz : (TS x y / g) * conj (TS x y / g) = η) (hzs : (g : ℂ) * (TS x y / g + conj (TS x y / g)) = χ)
    (hP0 : P0 (sS x) (sS y) (rS x y) ≠ 0) (hP1 : P1 (sS x) (sS y) (rS x y) ≠ 0)
    (hP2 : P2 (sS x) (sS y) (rS x y) ≠ 0) :
    let s := sS x; let t := sS y; let r := rS x y; let z := TS x y / g
    let c0 : ℂ := cR r; let c1 : ℂ := cR t; let c2 : ℂ := cR s
    conj (uS x) = ((g : ℂ) + c0 * z) * ((g : ℂ) + c1 * conj z) / (P0 s t r * conj (P1 s t r)) ∧
    conj (uS y) = ((g : ℂ) + c0 * z) * ((g : ℂ) + c2 * conj z) / (P0 s t r * conj (P2 s t r)) ∧
    conj (piS x y) = ((χ : ℂ) + c0 * η - g * z) / P0 s t r ∧
    conj (uS x) * piS x y = ((g : ℂ) * z + c1 * η) / conj (P1 s t r) ∧
    conj (uS y) * piS x y = ((g : ℂ) * z + c2 * η) / conj (P2 s t r) := by
  intro s t r z c0 c1 c2
  obtain ⟨I0, I1, I2, Ig⟩ := side_identities hx hy
  have hu : uS x * conj (uS x) = 1 := by
    rw [Complex.mul_conj]; simp [uS, hx]
  have hv : uS y * conj (uS y) = 1 := by
    rw [Complex.mul_conj]; simp [uS, hy]
  have hh : hS x y * conj (hS x y) = (g : ℂ) := by rw [Complex.mul_conj, Ig, hg]
  exact side_formulas_core hu hv hh hg0 I0 I1 I2 hzz hzs hP0 hP1 hP2

/-- The products `ū, v̄` of `side_formulas`, linear in `z` (`FLATNESS.md` (4.3), (4.4)). -/
theorem side_moments {x y : Fin 3 → ℂ} (hx : ∀ j, Complex.normSq (x j) = 1)
    (hy : ∀ j, Complex.normSq (y j) = 1) {g η χ : ℝ}
    (hg : gS (sS x) (sS y) (rS x y) = g) (hg0 : 0 < g)
    (hzz : (TS x y / g) * conj (TS x y / g) = η) (hzs : (g : ℂ) * (TS x y / g + conj (TS x y / g)) = χ)
    (hP0 : P0 (sS x) (sS y) (rS x y) ≠ 0) (hP1 : P1 (sS x) (sS y) (rS x y) ≠ 0)
    (hP2 : P2 (sS x) (sS y) (rS x y) ≠ 0) :
    let s := sS x; let t := sS y; let r := rS x y; let z := TS x y / g
    let c0 : ℂ := cR r; let c1 : ℂ := cR t; let c2 : ℂ := cR s
    conj (uS x) = ((g : ℂ) ^ 2 + c1 * χ + c0 * c1 * η + z * (g * (c0 - c1))) / (P0 s t r * conj (P1 s t r)) ∧
    conj (uS y) = ((g : ℂ) ^ 2 + c2 * χ + c0 * c2 * η + z * (g * (c0 - c2))) / (P0 s t r * conj (P2 s t r)) ∧
    conj (piS x y) = ((χ : ℂ) + c0 * η - g * z) / P0 s t r ∧
    conj (uS x) * piS x y = ((g : ℂ) * z + c1 * η) / conj (P1 s t r) ∧
    conj (uS y) * piS x y = ((g : ℂ) * z + c2 * η) / conj (P2 s t r) := by
  intro s t r z c0 c1 c2
  obtain ⟨f1, f2, f3, f4, f5⟩ := side_formulas hx hy hg hg0 hzz hzs hP0 hP1 hP2
  refine ⟨?_, ?_, f3, f4, f5⟩
  · rw [f1]; congr 1; linear_combination (c0 * c1) * hzz + c1 * hzs
  · rw [f2]; congr 1; linear_combination (c0 * c2) * hzz + c2 * hzs

end QatlibOpenQuestions.MUB6.SeedAtlas.PublishedFlat.L1

end

section

/-!
# Matched flatness: the matrix argument

`MinimalReconstruction/returns/E_matched_flatness/FLATNESS.md` §4.  For sides `B` (horizontal) and `C`
(vertical) of a corner `E`, the forced block `D = forcedD E B C` makes the completion `H` satisfy
`H H* = 6 I` with no flatness assumption.  Its defects `Δᵢⱼ = |Dᵢⱼ|² − 1` have zero row and column
sums, so in the invertible coordinates `W = C̄ᵀ Δ B̄ᵀ` (4.2) the first row and column vanish.  If the four
remaining weighted defects `W p q` (`p, q ≠ 0`) vanish, then `Δ = 0`: `D` is flat and `H` is Hadamard
(`flat_of_W`).

`W_eq` is (4.5): each weighted defect is a contraction of third-moment matrices, which
`Q3_row1`, `Q3_row2` evaluate for a normalised phase side ((4.3), (4.4)).
-/

open Matrix QatlibOpenQuestions.MUB6.SeedAtlas.PublishedFlat.Model ComplexConjugate QatlibOpenQuestions.MUB6.SeedAtlas.PublishedSide

noncomputable section

namespace QatlibOpenQuestions.MUB6.SeedAtlas.PublishedFlat.L1

/-- Third moments `Q⁽ᵖ⁾ₐ꜀ = Σⱼ Aₐⱼ Ā꜀ⱼ Āₚⱼ` of a row-normalised side `A` (4.2). -/
def Q3 (A : Mat3) (p : Fin 3) : Mat3 := Matrix.of fun a c => ∑ j, A a j * conj (A c j) * conj (A p j)

/-- The forced-block map `K = −E* (6 − E E*)⁻¹`, so that `forcedD E B C = C K B` on candidates. -/
def Kmap (E : Mat3) : Mat3 := -(Eᴴ * (sixI3 - E * Eᴴ)⁻¹)

/-- The weighted defects (4.2). -/
def W (E B C : Mat3) (p q : Fin 3) : ℂ :=
  ∑ i, ∑ j, conj (C i p) * conj (B q j) * ((Complex.normSq (forcedD E B C i j) : ℂ) - 1)

/-! ### Relabelling (handoff M): permuting the rows of `E` and `B`, or the columns of `E` and `C`

`E′ = P E`, `B′ = P B` (or `E′ = E Q`, `C′ = C Q`) give the same forced block, since `D B* = −C E*` determines it;
so the weighted defects are permuted: `W′ = Q* W P*`. -/

/-- Permuting the rows of `E` and `B` leaves the forced block unchanged. -/
theorem forcedD_rowPerm (σ : Equiv.Perm (Fin 3)) (E B C : Mat3) :
    forcedD (E.submatrix σ id) (B.submatrix σ id) C = forcedD E B C := by
  have hinv : (B.submatrix σ id)⁻¹ = B⁻¹.submatrix id σ :=
    Matrix.inv_submatrix_equiv B σ (Equiv.refl _)
  rw [forcedD, forcedD, hinv, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_submatrix,
    Matrix.mul_assoc, Matrix.mul_assoc]
  congr 1
  rw [show (Eᴴ.submatrix id σ) = Eᴴ.submatrix (Equiv.refl _) σ from rfl,
    show ((B⁻¹)ᴴ.submatrix σ id) = (B⁻¹)ᴴ.submatrix σ (Equiv.refl _) from rfl,
    Matrix.submatrix_mul_equiv]
  rfl

/-- Permuting the columns of `E` and `C` leaves the forced block unchanged. -/
theorem forcedD_colPerm (σ : Equiv.Perm (Fin 3)) (E B C : Mat3) :
    forcedD (E.submatrix id σ) B (C.submatrix id σ) = forcedD E B C := by
  rw [forcedD, forcedD, Matrix.conjTranspose_submatrix,
    show (-C.submatrix id σ) = (-C).submatrix (Equiv.refl _) σ from rfl,
    show (Eᴴ.submatrix σ id) = Eᴴ.submatrix σ (Equiv.refl _) from rfl, Matrix.submatrix_mul_equiv]
  rfl

/-- Row relabelling permutes the second index of the weighted defects. -/
theorem W_rowPerm (σ : Equiv.Perm (Fin 3)) (E B C : Mat3) (p q : Fin 3) :
    W (E.submatrix σ id) (B.submatrix σ id) C p q = W E B C p (σ q) := by
  simp only [W, forcedD_rowPerm, Matrix.submatrix_apply, id]

/-- Column relabelling permutes the first index of the weighted defects. -/
theorem W_colPerm (σ : Equiv.Perm (Fin 3)) (E B C : Mat3) (p q : Fin 3) :
    W (E.submatrix id σ) B (C.submatrix id σ) p q = W E B C (σ p) q := by
  simp only [W, forcedD_colPerm, Matrix.submatrix_apply, id]

/-- On candidates with `B` invertible, `forcedD E B C = C K B`. -/
lemma forcedD_eq_CKB (E B C : Mat3) (hB : B ∈ horizontalCandidates E) (hBdet : IsUnit B.det) :
    forcedD E B C = C * Kmap E * B := by
  have hBB : sixI3 - E * Eᴴ = B * Bᴴ := by rw [← hB.2.2]; abel
  rw [forcedD, Kmap, hBB, Matrix.mul_inv_rev, Matrix.conjTranspose_nonsing_inv]
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hBdet,
    Matrix.mul_one]

/-- The expansion behind (4.5), for arbitrary `C`, `K`, `B`. -/
lemma expand (C K B : Mat3) (p q : Fin 3) :
    ∑ i, ∑ j, conj (C i p) * conj (B q j) * ((Complex.normSq ((C * K * B) i j) : ℂ) - 1) =
    ∑ a, ∑ c, Q3 Cᵀ p a c * (K * Q3 B q * Kᴴ) a c -
      (∑ i, conj (C i p)) * (∑ j, conj (B q j)) := by
  simp only [← Complex.mul_conj, Matrix.mul_apply, Fin.sum_univ_three, Q3, Matrix.of_apply,
    Matrix.transpose_apply, Matrix.conjTranspose_apply, map_add, map_mul, Complex.star_def]
  ring

/-- (4.5): a weighted defect as a contraction of third moments. -/
theorem W_eq (E B C : Mat3) (hB : B ∈ horizontalCandidates E) (_hC : C ∈ verticalCandidates E)
    (hBdet : IsUnit B.det) (p q : Fin 3) :
    W E B C p q = ∑ a, ∑ c, Q3 Cᵀ p a c * (Kmap E * Q3 B q * (Kmap E)ᴴ) a c -
      (∑ i, conj (C i p)) * (∑ j, conj (B q j)) := by
  rw [W, forcedD_eq_CKB E B C hB hBdet, expand]

set_option maxHeartbeats 800000 in
/-- Both horizontal and vertical Gram hypotheses are those of the OQ forced completion. -/
theorem completion_rowGram' (E B C : Mat3) (hB : B ∈ horizontalCandidates E)
    (hC : C ∈ verticalCandidates E) (hBdet : IsUnit B.det) (hCdet : IsUnit C.det) :
    completion E B C * (completion E B C)ᴴ = (6 : ℂ) • (1 : Mat6) := by
  have hb : B*Bᴴ=(6:ℂ) • (1:Mat3)-E*Eᴴ := by change _ = sixI3 - _; rw [←hB.2.2]; abel
  have hc : Cᴴ*C=(6:ℂ) • (1:Mat3)-Eᴴ*E := by change _ = sixI3 - _; rw [←hC.2.2]; abel
  simpa only [completion,forcedD_eq] using QatlibOpenQuestions.MUB6.SeedAtlas.ForcedCompletion.full_row_gram E B C hb hc hBdet hCdet

/-- ... and hence also `H* H = 6 I`. -/
theorem completion_colGram' (E B C : Mat3) (hB : B ∈ horizontalCandidates E)
    (hC : C ∈ verticalCandidates E) (hBdet : IsUnit B.det) (hCdet : IsUnit C.det) :
    (completion E B C)ᴴ * completion E B C = (6 : ℂ) • (1 : Mat6) := by
  set H := completion E B C
  have h := completion_rowGram' E B C hB hC hBdet hCdet
  have h1 : H * ((6⁻¹ : ℂ) • Hᴴ) = 1 := by
    rw [Matrix.mul_smul, h, smul_smul]; norm_num
  have h2 := mul_eq_one_comm.mp h1
  rw [Matrix.smul_mul] at h2
  calc Hᴴ * H = (6 : ℂ) • ((6⁻¹ : ℂ) • (Hᴴ * H)) := by rw [smul_smul]; norm_num
    _ = (6 : ℂ) • (1 : Mat6) := by rw [h2]

/-- The defects of each lower row sum to zero (4.1). -/
lemma defect_row_sum (E B C : Mat3) (hB : B ∈ horizontalCandidates E)
    (hC : C ∈ verticalCandidates E) (hBdet : IsUnit B.det) (hCdet : IsUnit C.det) (i : Fin 3) :
    ∑ j, ((Complex.normSq (forcedD E B C i j) : ℂ) - 1) = 0 := by
  have h := congrFun (congrFun (completion_rowGram' E B C hB hC hBdet hCdet) (Sum.inr i)) (Sum.inr i)
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, completion, Matrix.conjTranspose_apply,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Complex.star_def, Complex.mul_conj,
    hC.1 i, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul] at h
  simp only [Fin.sum_univ_three] at h ⊢
  push_cast at h
  linear_combination h

/-- The defects of each right column sum to zero (4.1). -/
lemma defect_col_sum (E B C : Mat3) (hB : B ∈ horizontalCandidates E)
    (hC : C ∈ verticalCandidates E) (hBdet : IsUnit B.det) (hCdet : IsUnit C.det) (j : Fin 3) :
    ∑ i, ((Complex.normSq (forcedD E B C i j) : ℂ) - 1) = 0 := by
  have h := congrFun (congrFun (completion_colGram' E B C hB hC hBdet hCdet) (Sum.inr j)) (Sum.inr j)
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, completion, Matrix.conjTranspose_apply,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Complex.star_def, mul_comm (conj _),
    Complex.mul_conj, hB.1 _ j, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul] at h
  simp only [Fin.sum_univ_three] at h ⊢
  push_cast at h
  linear_combination h

/-- First conjunct of §4.1: the four weighted defects force `D` flat (no hypothesis on `E`). -/
theorem forcedD_entrywiseUnit_of_W (E B C : Mat3) (hB : B ∈ horizontalCandidates E)
    (hC : C ∈ verticalCandidates E) (hBdet : IsUnit B.det) (hCdet : IsUnit C.det)
    (hW : ∀ p q : Fin 3, p ≠ 0 → q ≠ 0 → W E B C p q = 0) :
    EntrywiseUnit (forcedD E B C) := by
  set Δ : Mat3 := Matrix.of fun i j => (Complex.normSq (forcedD E B C i j) : ℂ) - 1 with hΔ
  have hWm : ∀ p q, (Cᴴ * Δ * Bᴴ) p q = W E B C p q := by
    intro p q
    simp only [W, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, hΔ,
      Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hW0 : Cᴴ * Δ * Bᴴ = 0 := by
    ext p q
    rw [hWm, Matrix.zero_apply]
    by_cases hp : p = 0
    · subst hp
      simp only [W, hC.2.1, map_one, one_mul]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, defect_col_sum E B C hB hC hBdet hCdet, mul_zero,
        Finset.sum_const_zero]
    by_cases hq : q = 0
    · subst hq
      simp only [W, hB.2.1, map_one, mul_one]
      simp only [← Finset.mul_sum, defect_row_sum E B C hB hC hBdet hCdet, mul_zero,
        Finset.sum_const_zero]
    exact hW p q hp hq
  have hBstar : IsUnit (Bᴴ).det := by
    rw [Matrix.det_conjTranspose]; exact hBdet.map (starRingEnd ℂ)
  have hCstar : IsUnit (Cᴴ).det := by
    rw [Matrix.det_conjTranspose]; exact hCdet.map (starRingEnd ℂ)
  have hΔ0 : Δ = 0 := by
    calc Δ = ((Cᴴ)⁻¹ * Cᴴ) * Δ * (Bᴴ * (Bᴴ)⁻¹) := by
          rw [Matrix.nonsing_inv_mul _ hCstar, Matrix.mul_nonsing_inv _ hBstar]; simp
      _ = (Cᴴ)⁻¹ * (Cᴴ * Δ * Bᴴ) * (Bᴴ)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hW0]; simp
  intro i j
  have := congrFun (congrFun hΔ0 i) j
  simp only [hΔ, Matrix.of_apply, Matrix.zero_apply, sub_eq_zero] at this
  exact_mod_cast this

/-- **Flatness from the four weighted defects** (§4.1), for a unimodular corner `E`. -/
theorem flat_of_W (E B C : Mat3) (hE : EntrywiseUnit E)
    (hB : B ∈ horizontalCandidates E) (hC : C ∈ verticalCandidates E)
    (hBdet : IsUnit B.det) (hCdet : IsUnit C.det)
    (hW : ∀ p q : Fin 3, p ≠ 0 → q ≠ 0 → W E B C p q = 0) :
    EntrywiseUnit (forcedD E B C) ∧ QatlibOpenQuestions.MUB6.SeedAtlas.PublishedFlat.Model.IsHadamard (completion E B C) := by
  have hD := forcedD_entrywiseUnit_of_W E B C hB hC hBdet hCdet hW
  refine ⟨hD, ?_, completion_rowGram' E B C hB hC hBdet hCdet⟩
  intro i j
  rcases i with i | i <;> rcases j with j | j
  · exact hE i j
  · exact hB.1 i j
  · exact hC.1 i j
  · exact hD i j


/-- The normalised side with rows `1, x, y`. -/
def sideMat (x y : Fin 3 → ℂ) : Mat3 := Matrix.of ![fun _ => 1, x, y]

/-- (4.3): third moments against the second row. -/
theorem Q3_row1 (x y : Fin 3 → ℂ) (hx : ∀ j, Complex.normSq (x j) = 1)
    (hy : ∀ j, Complex.normSq (y j) = 1) :
    Q3 (sideMat x y) 1 =
      let s := sS x; let t := sS y; let r := rS x y; let u := uS x; let π := piS x y
      !![conj s, conj s ^ 2 - 2 * s * conj u, conj s * conj t - conj π;
         3, conj s, conj t;
         r, conj s * r - conj u * π, conj s] := by
  have cx : ∀ j, conj (x j) = (x j)⁻¹ := fun j => conj_eq_inv (hx j)
  have cy : ∀ j, conj (y j) = (y j)⁻¹ := fun j => conj_eq_inv (hy j)
  have h0 := ne_zero_of_normSq (hx 0); have h1 := ne_zero_of_normSq (hx 1)
  have h2 := ne_zero_of_normSq (hx 2)
  have k0 := ne_zero_of_normSq (hy 0); have k1 := ne_zero_of_normSq (hy 1)
  have k2 := ne_zero_of_normSq (hy 2)
  ext a c
  fin_cases a <;> fin_cases c <;>
    simp [Q3, sideMat, Fin.sum_univ_three, sS, rS, uS, piS, map_add, map_mul, cx, cy] <;>
      field_simp <;> ring

/-- (4.4): third moments against the third row. -/
theorem Q3_row2 (x y : Fin 3 → ℂ) (hx : ∀ j, Complex.normSq (x j) = 1)
    (hy : ∀ j, Complex.normSq (y j) = 1) :
    Q3 (sideMat x y) 2 =
      let s := sS x; let t := sS y; let r := rS x y; let v := uS y; let π := piS x y
      !![conj t, conj s * conj t - conj π, conj t ^ 2 - 2 * t * conj v;
         conj r, conj t, conj t * conj r - conj v * π;
         3, conj s, conj t] := by
  have cx : ∀ j, conj (x j) = (x j)⁻¹ := fun j => conj_eq_inv (hx j)
  have cy : ∀ j, conj (y j) = (y j)⁻¹ := fun j => conj_eq_inv (hy j)
  have h0 := ne_zero_of_normSq (hx 0); have h1 := ne_zero_of_normSq (hx 1)
  have h2 := ne_zero_of_normSq (hx 2)
  have k0 := ne_zero_of_normSq (hy 0); have k1 := ne_zero_of_normSq (hy 1)
  have k2 := ne_zero_of_normSq (hy 2)
  ext a c
  fin_cases a <;> fin_cases c <;>
    simp [Q3, sideMat, Fin.sum_univ_three, sS, rS, uS, piS, map_add, map_mul, cx, cy] <;>
      field_simp <;> ring

end QatlibOpenQuestions.MUB6.SeedAtlas.PublishedFlat.L1

end

section

/-!
# Matched flatness: from the kernel checks to the weighted defects

At a strict seed point `ρ`, every `Frac` of `FlatCircuits` evaluates to the quantity it names: the
Gram data and invariants of the two sides, the inverses of the table factors, the forced-block map
`K` and its adjoint.  With the actual-side formulas (`side_moments`), the third moments of a side
against its second row are `Qm 0 + z Qm 1 = (H₀ + ζ H₁) / d` (`Qm_val`, `Qm_cleared`; `ζ = g z` is the
signature), and `K = −U / g`.  Clearing `d_h d_v g²`, the two checked identities `F0`, `F1` (return R2)
give `W₁₁ = 0` (`W_zero11`); the other three defects follow by relabelling (`W_zero`).
-/

open ComplexConjugate QatlibOpenQuestions.MUB6.SeedAtlas.PublishedSide QatlibOpenQuestions.MUB6.SeedAtlas.PublishedFlat.Kronecker Circ Matrix

noncomputable section

namespace QatlibOpenQuestions.MUB6.SeedAtlas.PublishedFlat.L1.FlatCircuits

variable {m : ℕ} {C : Ctx 4 m} {ρ : Fin 4 → ℂ}

@[simp] theorem fval_ofNat (k : ℕ) [k.AtLeastTwo] :
    (no_index (OfNat.ofNat k : Frac C)).val ρ = OfNat.ofNat k := by
  rw [Frac.val_ofNat]; rfl
@[simp] theorem fval_one : (1 : Frac C).val ρ = 1 := by
  rw [show (1 : Frac C) = OfNat.ofNat 1 from rfl, Frac.val_ofNat]; simp
@[simp] theorem fval_zero : (0 : Frac C).val ρ = 0 := by
  rw [show (0 : Frac C) = OfNat.ofNat 0 from rfl, Frac.val_ofNat]; simp

/-- The invariants of Gram data, evaluated. -/
theorem gram_vals (hC : ∀ k, (C.f k).eval ρ ≠ 0) (G : Gram C) {s t r : ℂ} (hs : G.s.val ρ = s)
    (hS : G.S.val ρ = conj s) (ht : G.t.val ρ = t) (hT : G.T.val ρ = conj t) (hr : G.r.val ρ = r)
    (hQ : G.Q.val ρ = conj r) :
    G.g.val ρ = gG s t r ∧ G.eta.val ρ = gEta s t r ∧ G.chi.val ρ = gChi s t r ∧
    G.c0.val ρ = (cR r : ℂ) ∧ G.c1.val ρ = (cR t : ℂ) ∧ G.c2.val ρ = (cR s : ℂ) ∧
    G.P0.val ρ = P0 s t r ∧ G.B1.val ρ = conj (P1 s t r) ∧ G.B2.val ρ = conj (P2 s t r) := by
  have hJ : ((gJ s t r : ℝ) : ℂ) = s * r * conj t + conj s * conj r * t := by
    rw [gJ, cast_twoRe]; simp [map_mul]
  have hX : ((gX s : ℝ) : ℂ) = s * conj s := cast_normSq s
  have hY : ((gX t : ℝ) : ℂ) = t * conj t := cast_normSq t
  have hZ : ((gX r : ℝ) : ℂ) = r * conj r := cast_normSq r
  simp only [Gram.g, Gram.eta, Gram.chi, Gram.c0, Gram.c1, Gram.c2, Gram.P0, Gram.B1, Gram.B2, Gram.p,
    Gram.X, Gram.Y, Gram.Z, Gram.J, Frac.val_add hC, Frac.val_sub hC, Frac.val_mul, fval_ofNat, hs, hS, ht,
    hT, hr, hQ]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [gG, gPs]; push_cast [hX, hY, hZ, hJ]; ring
  · simp only [gEta, gPs]; push_cast [hX, hY, hZ, hJ]; ring
  · simp only [gChi, gPs]; push_cast [hX, hY, hZ, hJ]; ring
  · simp only [cR]; push_cast [← Complex.mul_conj]; ring
  · simp only [cR]; push_cast [← Complex.mul_conj]; ring
  · simp only [cR]; push_cast [← Complex.mul_conj]; ring
  · simp only [P0]; push_cast [← Complex.mul_conj]; ring
  · simp only [P1, map_add, map_mul, map_pow, Complex.conj_conj, Complex.conj_ofReal]
    push_cast [← Complex.mul_conj]; ring
  · simp only [P2, map_add, map_mul, map_pow, Complex.conj_conj, Complex.conj_ofReal]
    push_cast [← Complex.mul_conj]; ring

/-! ### The seed point -/

section Seeds

variable (ρ : Fin 4 → ℂ)

def sh : ℂ := -(1 + ρ 0 + ρ 1)
def th : ℂ := -(1 + ρ 2 + ρ 3)
def rh : ℂ := -(1 + ρ 2 * conj (ρ 0) + ρ 3 * conj (ρ 1))
def sv : ℂ := -(1 + ρ 0 + ρ 2)
def tv : ℂ := -(1 + ρ 1 + ρ 3)
def rv : ℂ := -(1 + ρ 1 * conj (ρ 0) + ρ 3 * conj (ρ 2))

variable {ρ}

theorem conj_unit (hu : ∀ i, Complex.normSq (ρ i) = 1) (i : Fin 4) : conj (ρ i) = (ρ i)⁻¹ :=
  conj_eq_inv (hu i)

theorem cs_ne (hu : ∀ i, Complex.normSq (ρ i) = 1) : ∀ k, (CS.f k).eval ρ ≠ 0 := by
  intro k; fin_cases k <;> simpa [CS, a, b, c, d] using ne_zero_of_normSq (hu _)

set_option hygiene false in
macro "atoms" : tactic => `(tactic| (simp only [Gram.horiz, Gram.vert, Frac.val_neg, Frac.val_add (cs_ne hu),
  Frac.val_mul, fval_one, Frac.val_ofCirc, Frac.val_inv, sh, th, rh, sv, tv, rv, map_neg, map_add, map_one,
  map_mul, Complex.conj_conj, conj_unit hu] <;> simp [CS, a, b, c, d, conj_unit hu, inv_inv] <;> ring))

theorem HS_vals (hu : ∀ i, Complex.normSq (ρ i) = 1) :
    HS.g.val ρ = gG (sh ρ) (th ρ) (rh ρ) ∧ HS.eta.val ρ = gEta (sh ρ) (th ρ) (rh ρ) ∧
    HS.chi.val ρ = gChi (sh ρ) (th ρ) (rh ρ) ∧ HS.P0.val ρ = P0 (sh ρ) (th ρ) (rh ρ) ∧
    HS.B1.val ρ = conj (P1 (sh ρ) (th ρ) (rh ρ)) ∧ HS.B2.val ρ = conj (P2 (sh ρ) (th ρ) (rh ρ)) := by
  obtain ⟨h1, h2, h3, -, -, -, h7, h8, h9⟩ := gram_vals (cs_ne hu) HS (s := sh ρ) (t := th ρ) (r := rh ρ)
    (by simp only [HS]; atoms) (by simp only [HS]; atoms) (by simp only [HS]; atoms)
    (by simp only [HS]; atoms) (by simp only [HS]; atoms) (by simp only [HS]; atoms)
  exact ⟨h1, h2, h3, h7, h8, h9⟩

theorem VS_vals (hu : ∀ i, Complex.normSq (ρ i) = 1) :
    VS.g.val ρ = gG (sv ρ) (tv ρ) (rv ρ) ∧ VS.eta.val ρ = gEta (sv ρ) (tv ρ) (rv ρ) ∧
    VS.chi.val ρ = gChi (sv ρ) (tv ρ) (rv ρ) ∧ VS.P0.val ρ = P0 (sv ρ) (tv ρ) (rv ρ) ∧
    VS.B1.val ρ = conj (P1 (sv ρ) (tv ρ) (rv ρ)) ∧ VS.B2.val ρ = conj (P2 (sv ρ) (tv ρ) (rv ρ)) := by
  obtain ⟨h1, h2, h3, -, -, -, h7, h8, h9⟩ := gram_vals (cs_ne hu) VS (s := sv ρ) (t := tv ρ) (r := rv ρ)
    (by simp only [VS]; atoms) (by simp only [VS]; atoms) (by simp only [VS]; atoms)
    (by simp only [VS]; atoms) (by simp only [VS]; atoms) (by simp only [VS]; atoms)
  exact ⟨h1, h2, h3, h7, h8, h9⟩

theorem monoL_ne (hu : ∀ i, Complex.normSq (ρ i) = 1) (l : List ℕ) : (monoL l).eval ρ ≠ 0 := by
  have := fun i => ne_zero_of_normSq (hu i)
  simp only [monoL, a, b, c, d, eval_mul', eval_pow', eval_var]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (this 0)) (pow_ne_zero _ (this 1)))
    (pow_ne_zero _ (this 2))) (pow_ne_zero _ (this 3))

/-- A table polynomial is its Laurent factor times its monomial. -/
theorem table_eval (hu : ∀ i, Complex.normSq (ρ i) = 1) {x : Frac CS} {l : List ℕ} {P : V}
    (h : (x * Frac.ofCirc (monoL l) - Frac.ofCirc P).num.valid 0 = true) :
    P.eval ρ = x.val ρ * (monoL l).eval ρ := by
  have := Frac.val_eq_zero (ρ := ρ) h
  rw [Frac.val_sub (cs_ne hu), Frac.val_mul, Frac.val_ofCirc, Frac.val_ofCirc] at this
  linear_combination -this

/-- `det E` for the corner with seeds `ρ`. -/
def dE (ρ : Fin 4 → ℂ) : ℂ := ρ 0 * ρ 3 - ρ 1 * ρ 2 - ρ 3 + ρ 1 + ρ 2 - ρ 0

theorem cast_det (s t r : ℂ) : (((27 - 3 * gPs s t r - gJ s t r : ℝ)) : ℂ) =
    27 - 3 * (s * conj s + t * conj t + r * conj r) - (s * r * conj t + conj s * conj r * t) := by
  have hJ : ((gJ s t r : ℝ) : ℂ) = s * r * conj t + conj s * conj r * t := by
    rw [gJ, cast_twoRe]; simp [map_mul]
  simp only [gPs, gX]; push_cast [hJ, cast_normSq]; ring

theorem det_gram (hu : ∀ i, Complex.normSq (ρ i) = 1) :
    (((27 - 3 * gPs (sh ρ) (th ρ) (rh ρ) - gJ (sh ρ) (th ρ) (rh ρ) : ℝ) : ℂ) = dE ρ * conj (dE ρ)) ∧
    (((27 - 3 * gPs (sv ρ) (tv ρ) (rv ρ) - gJ (sv ρ) (tv ρ) (rv ρ) : ℝ) : ℂ) = dE ρ * conj (dE ρ)) := by
  have n := fun i => ne_zero_of_normSq (hu i)
  have h0 := n 0; have h1 := n 1; have h2 := n 2; have h3 := n 3
  constructor <;>
  · rw [cast_det]
    simp only [sh, th, rh, sv, tv, rv, dE]
    simp only [map_neg, map_add, map_sub, map_one, map_mul, Complex.conj_conj]
    simp only [conj_unit hu]
    field_simp
    ring

theorem det_nonneg (hu : ∀ i, Complex.normSq (ρ i) = 1) :
    0 ≤ 27 - 3 * gPs (sh ρ) (th ρ) (rh ρ) - gJ (sh ρ) (th ρ) (rh ρ) ∧
    0 ≤ 27 - 3 * gPs (sv ρ) (tv ρ) (rv ρ) - gJ (sv ρ) (tv ρ) (rv ρ) := by
  obtain ⟨h1, h2⟩ := det_gram hu
  rw [Complex.mul_conj] at h1 h2
  exact ⟨by rw [Complex.ofReal_injective h1]; exact Complex.normSq_nonneg _,
    by rw [Complex.ofReal_injective h2]; exact Complex.normSq_nonneg _⟩

/-- A strict seed point: unit seeds and `R > 0`. -/
structure Strict (ρ : Fin 4 → ℂ) : Prop where
  unit : ∀ i, Complex.normSq (ρ i) = 1
  R : 0 < gR (sh ρ) (th ρ) (rh ρ)

theorem hv_eq (hu : ∀ i, Complex.normSq (ρ i) = 1) :
    gG (sv ρ) (tv ρ) (rv ρ) = gG (sh ρ) (th ρ) (rh ρ) ∧ gEta (sv ρ) (tv ρ) (rv ρ) = gEta (sh ρ) (th ρ) (rh ρ) ∧
    gChi (sv ρ) (tv ρ) (rv ρ) = gChi (sh ρ) (th ρ) (rh ρ) := by
  obtain ⟨g1, e1, c1, -⟩ := HS_vals hu
  obtain ⟨g2, e2, c2, -⟩ := VS_vals hu
  have k1 := Frac.val_eq_zero (ρ := ρ) g_hv_valid
  have k2 := Frac.val_eq_zero (ρ := ρ) eta_hv_valid
  have k3 := Frac.val_eq_zero (ρ := ρ) chi_hv_valid
  rw [Frac.val_sub (cs_ne hu)] at k1 k2 k3
  rw [g1, g2] at k1; rw [e1, e2] at k2; rw [c1, c2] at k3
  exact ⟨by exact_mod_cast sub_eq_zero.1 k1, by exact_mod_cast sub_eq_zero.1 k2,
    by exact_mod_cast sub_eq_zero.1 k3⟩

theorem Strict.facts (h : Strict ρ) :
    0 < gG (sh ρ) (th ρ) (rh ρ) ∧ 0 < gR (sv ρ) (tv ρ) (rv ρ) ∧
    (P0 (sh ρ) (th ρ) (rh ρ) ≠ 0 ∧ P1 (sh ρ) (th ρ) (rh ρ) ≠ 0 ∧ P2 (sh ρ) (th ρ) (rh ρ) ≠ 0) ∧
    (P0 (sv ρ) (tv ρ) (rv ρ) ≠ 0 ∧ P1 (sv ρ) (tv ρ) (rv ρ) ≠ 0 ∧ P2 (sv ρ) (tv ρ) (rv ρ) ≠ 0) := by
  obtain ⟨d1, d2⟩ := det_nonneg h.unit
  obtain ⟨eg, ee, ec⟩ := hv_eq h.unit
  have hRv : 0 < gR (sv ρ) (tv ρ) (rv ρ) := by unfold gR; rw [eg, ee, ec]; exact h.R
  exact ⟨(domain h.R d1).2.1, hRv, P_ne_gram h.R d1, P_ne_gram hRv d2⟩

theorem c0_ne (h : Strict ρ) : ∀ k, (C0.f k).eval ρ ≠ 0 := by
  obtain ⟨hg, -, ⟨p0, p1, p2⟩, ⟨q0, q1, q2⟩⟩ := h.facts
  obtain ⟨g1, -, -, h4, h5, h6⟩ := HS_vals h.unit
  obtain ⟨-, -, -, v4, v5, v6⟩ := VS_vals h.unit
  have m := monoL_ne h.unit
  have u := fun i => ne_zero_of_normSq (h.unit i)
  intro k
  fin_cases k
  · simpa [C0, a] using u 0
  · simpa [C0, b] using u 1
  · simpa [C0, c] using u 2
  · simpa [C0, d] using u 3
  · change gP.eval ρ ≠ 0; rw [table_eval h.unit gP_valid, g1]
    exact mul_ne_zero (by exact_mod_cast hg.ne') (m _)
  · change P0hP.eval ρ ≠ 0; rw [table_eval h.unit P0hP_valid, h4]; exact mul_ne_zero p0 (m _)
  · change B1hP.eval ρ ≠ 0; rw [table_eval h.unit B1hP_valid, h5]; exact mul_ne_zero ((map_ne_zero _).2 p1) (m _)
  · change B2hP.eval ρ ≠ 0; rw [table_eval h.unit B2hP_valid, h6]; exact mul_ne_zero ((map_ne_zero _).2 p2) (m _)
  · change P0vP.eval ρ ≠ 0; rw [table_eval h.unit P0vP_valid, v4]; exact mul_ne_zero q0 (m _)
  · change B1vP.eval ρ ≠ 0; rw [table_eval h.unit B1vP_valid, v5]; exact mul_ne_zero ((map_ne_zero _).2 q1) (m _)
  · change B2vP.eval ρ ≠ 0; rw [table_eval h.unit B2vP_valid, v6]; exact mul_ne_zero ((map_ne_zero _).2 q2) (m _)
  · simp [C0]
  · simp [C0]
  · simp [C0]

set_option hygiene false in
macro "atoms0" : tactic => `(tactic| (simp only [H, Vg, Gram.horiz, Gram.vert, fa, fb, fc, fd, fl, ia, ib, ic, id',
  Frac.val_neg, Frac.val_add (c0_ne h), Frac.val_mul, fval_one, Frac.val_ofCirc, Frac.val_inv, sh, th, rh, sv, tv,
  rv, map_neg, map_add, map_one, map_mul, Complex.conj_conj, conj_unit h.unit] <;>
  simp [C0, a, b, c, d, conj_unit h.unit, inv_inv] <;> ring))

theorem H_vals (h : Strict ρ) :
    H.g.val ρ = gG (sh ρ) (th ρ) (rh ρ) ∧ H.eta.val ρ = gEta (sh ρ) (th ρ) (rh ρ) ∧
    H.chi.val ρ = gChi (sh ρ) (th ρ) (rh ρ) ∧ H.c0.val ρ = (cR (rh ρ) : ℂ) ∧ H.c1.val ρ = (cR (th ρ) : ℂ) ∧
    H.c2.val ρ = (cR (sh ρ) : ℂ) ∧ H.P0.val ρ = P0 (sh ρ) (th ρ) (rh ρ) ∧
    H.B1.val ρ = conj (P1 (sh ρ) (th ρ) (rh ρ)) ∧ H.B2.val ρ = conj (P2 (sh ρ) (th ρ) (rh ρ)) ∧
    H.s.val ρ = sh ρ ∧ H.S.val ρ = conj (sh ρ) ∧ H.t.val ρ = th ρ ∧ H.T.val ρ = conj (th ρ) ∧
    H.r.val ρ = rh ρ ∧ H.Q.val ρ = conj (rh ρ) := by
  have e1 : H.s.val ρ = sh ρ := by atoms0
  have e2 : H.S.val ρ = conj (sh ρ) := by atoms0
  have e3 : H.t.val ρ = th ρ := by atoms0
  have e4 : H.T.val ρ = conj (th ρ) := by atoms0
  have e5 : H.r.val ρ = rh ρ := by atoms0
  have e6 : H.Q.val ρ = conj (rh ρ) := by atoms0
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := gram_vals (c0_ne h) H e1 e2 e3 e4 e5 e6
  exact ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, e1, e2, e3, e4, e5, e6⟩

theorem Vg_vals (h : Strict ρ) :
    Vg.g.val ρ = gG (sv ρ) (tv ρ) (rv ρ) ∧ Vg.eta.val ρ = gEta (sv ρ) (tv ρ) (rv ρ) ∧
    Vg.chi.val ρ = gChi (sv ρ) (tv ρ) (rv ρ) ∧ Vg.c0.val ρ = (cR (rv ρ) : ℂ) ∧ Vg.c1.val ρ = (cR (tv ρ) : ℂ) ∧
    Vg.c2.val ρ = (cR (sv ρ) : ℂ) ∧ Vg.P0.val ρ = P0 (sv ρ) (tv ρ) (rv ρ) ∧
    Vg.B1.val ρ = conj (P1 (sv ρ) (tv ρ) (rv ρ)) ∧ Vg.B2.val ρ = conj (P2 (sv ρ) (tv ρ) (rv ρ)) ∧
    Vg.s.val ρ = sv ρ ∧ Vg.S.val ρ = conj (sv ρ) ∧ Vg.t.val ρ = tv ρ ∧ Vg.T.val ρ = conj (tv ρ) ∧
    Vg.r.val ρ = rv ρ ∧ Vg.Q.val ρ = conj (rv ρ) := by
  have e1 : Vg.s.val ρ = sv ρ := by atoms0
  have e2 : Vg.S.val ρ = conj (sv ρ) := by atoms0
  have e3 : Vg.t.val ρ = tv ρ := by atoms0
  have e4 : Vg.T.val ρ = conj (tv ρ) := by atoms0
  have e5 : Vg.r.val ρ = rv ρ := by atoms0
  have e6 : Vg.Q.val ρ = conj (rv ρ) := by atoms0
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := gram_vals (c0_ne h) Vg e1 e2 e3 e4 e5 e6
  exact ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, e1, e2, e3, e4, e5, e6⟩

theorem tinv_val (h : Strict ρ) {k : Fin 14} {l : List ℕ} {x : Frac CS} {P : V} (hk : C0.f k = P)
    (hx : (x * Frac.ofCirc (monoL l) - Frac.ofCirc P).num.valid 0 = true) :
    (tinv k l).val ρ = (x.val ρ)⁻¹ := by
  have hm := monoL_ne h.unit l
  have hP : P.eval ρ ≠ 0 := hk ▸ c0_ne h k
  rw [table_eval h.unit hx] at hP
  have hx0 := (mul_ne_zero_iff.1 hP).1
  rw [tinv, Frac.val_mul, Frac.val_inv, fl, Frac.val_ofCirc, hk, table_eval h.unit hx]
  field_simp

theorem inv_vals (h : Strict ρ) :
    ig.val ρ = ((gG (sh ρ) (th ρ) (rh ρ) : ℝ) : ℂ)⁻¹ ∧ iP0h.val ρ = (P0 (sh ρ) (th ρ) (rh ρ))⁻¹ ∧
    iB1h.val ρ = (conj (P1 (sh ρ) (th ρ) (rh ρ)))⁻¹ ∧ iB2h.val ρ = (conj (P2 (sh ρ) (th ρ) (rh ρ)))⁻¹ ∧
    iP0v.val ρ = (P0 (sv ρ) (tv ρ) (rv ρ))⁻¹ ∧ iB1v.val ρ = (conj (P1 (sv ρ) (tv ρ) (rv ρ)))⁻¹ ∧
    iB2v.val ρ = (conj (P2 (sv ρ) (tv ρ) (rv ρ)))⁻¹ := by
  obtain ⟨g1, -, -, h4, h5, h6⟩ := HS_vals h.unit
  obtain ⟨-, -, -, v4, v5, v6⟩ := VS_vals h.unit
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ig, tinv_val h (by simp [C0]) gP_valid, g1]
  · rw [iP0h, tinv_val h (by simp [C0]) P0hP_valid, h4]
  · rw [iB1h, tinv_val h (by simp [C0]) B1hP_valid, h5]
  · rw [iB2h, tinv_val h (by simp [C0]) B2hP_valid, h6]
  · rw [iP0v, tinv_val h (by simp [C0]) P0vP_valid, v4]
  · rw [iB1v, tinv_val h (by simp [C0]) B1vP_valid, v5]
  · rw [iB2v, tinv_val h (by simp [C0]) B2vP_valid, v6]

/-! ### The forced-block map -/

/-- The corner. -/
def Em (ρ : Fin 4 → ℂ) : QatlibOpenQuestions.MUB6.SeedAtlas.PublishedFlat.Model.Mat3 := QatlibOpenQuestions.MUB6.SeedAtlas.PublishedFlat.Model.corner (ρ 0) (ρ 1) (ρ 2) (ρ 3)

theorem E_vals (h : Strict ρ) (i j : Fin 3) : (E i j).val ρ = Em ρ i j ∧ (Ec i j).val ρ = conj (Em ρ i j) := by
  fin_cases i <;> fin_cases j <;>
    simp [E, Ec, Em, QatlibOpenQuestions.MUB6.SeedAtlas.PublishedFlat.Model.corner, fa, fb, fc, fd, fl, ia, ib, ic, id', Frac.val_ofCirc, Frac.val_inv,
      C0, a, b, c, d, conj_unit h.unit] <;> exact fval_one

theorem Gh_val (h : Strict ρ) (i j : Fin 3) :
    (Gh i j).val ρ = (QatlibOpenQuestions.MUB6.SeedAtlas.PublishedFlat.Model.sixI3 - Em ρ * (Em ρ)ᴴ) i j := by
  have u := fun i => ne_zero_of_normSq (h.unit i)
  have e : ∀ i j, (E i j).val ρ = Em ρ i j := fun i j => (E_vals h i j).1
  have ec : ∀ i j, (Ec i j).val ρ = conj (Em ρ i j) := fun i j => (E_vals h i j).2
  simp only [Gh, Frac.val_sub (c0_ne h), Frac.val_add (c0_ne h), Frac.val_mul, e, ec]
  simp only [QatlibOpenQuestions.MUB6.SeedAtlas.PublishedFlat.Model.sixI3, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Fin.sum_univ_three, smul_eq_mul, Complex.star_def]
  split_ifs <;> simp

/-- `G = 6 I − E E*` in Gram form. -/
theorem G_eq (h : Strict ρ) : QatlibOpenQuestions.MUB6.SeedAtlas.PublishedFlat.Model.sixI3 - Em ρ * (Em ρ)ᴴ =
    !![3, conj (sh ρ), conj (th ρ); sh ρ, 3, conj (rh ρ); th ρ, rh ρ, 3] := by
  have n : ∀ i, ρ i * conj (ρ i) = 1 := fun i => by rw [Complex.mul_conj, h.unit i, Complex.ofReal_one]
  ext i j
  simp only [QatlibOpenQuestions.MUB6.SeedAtlas.PublishedFlat.Model.sixI3, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.mul_apply,
    Fin.sum_univ_three, Matrix.conjTranspose_apply, Complex.star_def, smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    simp [Em, QatlibOpenQuestions.MUB6.SeedAtlas.PublishedFlat.Model.corner, sh, th, rh] <;>
    (first
      | ring1
      | linear_combination (-1 : ℂ) * n 0 - n 1
      | linear_combination (-1 : ℂ) * n 2 - n 3)

theorem det_G (h : Strict ρ) : (QatlibOpenQuestions.MUB6.SeedAtlas.PublishedFlat.Model.sixI3 - Em ρ * (Em ρ)ᴴ).det = gG (sh ρ) (th ρ) (rh ρ) := by
  rw [G_eq h, Matrix.det_fin_three]
  have hJ : ((gJ (sh ρ) (th ρ) (rh ρ) : ℝ) : ℂ) = sh ρ * rh ρ * conj (th ρ) + conj (sh ρ) * conj (rh ρ) * th ρ := by
    rw [gJ, cast_twoRe]; simp [map_mul]
  simp only [gG, gPs, gX]; push_cast [hJ, cast_normSq]
  simp; ring

theorem Ginv_val (h : Strict ρ) (i j : Fin 3) :
    (Ginv i j).val ρ = (QatlibOpenQuestions.MUB6.SeedAtlas.PublishedFlat.Model.sixI3 - Em ρ * (Em ρ)ᴴ)⁻¹ i j := by
  obtain ⟨hg, -⟩ := h.facts
  have hg' : ((gG (sh ρ) (th ρ) (rh ρ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hg.ne'
  have hdet := det_G h
  rw [G_eq h] at hdet ⊢
  rw [Matrix.inv_def, hdet, Ring.inverse_eq_inv', Matrix.smul_apply, Matrix.adjugate_fin_three]
  have hG := fun i j => Gh_val h i j
  rw [G_eq h] at hG
  have ig' := (inv_vals h).1
  fin_cases i <;> fin_cases j <;>
    simp [Ginv, adjG, oth, Frac.val_mul, Frac.val_sub (c0_ne h), Frac.val_neg, hG, ig', fval_one] <;> ring

theorem K_val (h : Strict ρ) (i j : Fin 3) : (K i j).val ρ = Kmap (Em ρ) i j := by
  have e := fun i j => (E_vals h i j).2
  simp only [K, Kmap, Frac.val_neg, Frac.val_add (c0_ne h), Frac.val_mul, e, Ginv_val h,
    Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_three, Matrix.conjTranspose_apply, Complex.star_def]

theorem Kst_val (h : Strict ρ) (i j : Fin 3) : (Kst i j).val ρ = (Kmap (Em ρ))ᴴ i j := by
  have e := fun i j => (E_vals h i j).1
  have hH : (QatlibOpenQuestions.MUB6.SeedAtlas.PublishedFlat.Model.sixI3 - Em ρ * (Em ρ)ᴴ)ᴴ = QatlibOpenQuestions.MUB6.SeedAtlas.PublishedFlat.Model.sixI3 - Em ρ * (Em ρ)ᴴ := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp [QatlibOpenQuestions.MUB6.SeedAtlas.PublishedFlat.Model.sixI3, Matrix.conjTranspose_smul]
  have hK : (Kmap (Em ρ))ᴴ = -((QatlibOpenQuestions.MUB6.SeedAtlas.PublishedFlat.Model.sixI3 - Em ρ * (Em ρ)ᴴ)⁻¹ * Em ρ) := by
    rw [Kmap, Matrix.conjTranspose_neg, Matrix.conjTranspose_mul, Matrix.conjTranspose_nonsing_inv, hH,
      Matrix.conjTranspose_conjTranspose]
  rw [hK]
  simp only [Kst, Frac.val_neg, Frac.val_add (c0_ne h), Frac.val_mul, e, Ginv_val h, Matrix.neg_apply,
    Matrix.mul_apply, Fin.sum_univ_three]

/-! ### Third moments of an actual side -/

theorem gS_eq (s t r : ℂ) : gS s t r = gG s t r := by
  simp only [gS, gG, gPs, gX, gJ]
  have : (conj s * conj r * t).re = (s * r * conj t).re := by
    rw [← Complex.conj_re]; simp [map_mul]
  rw [this]

/-- The third moments of a normalised phase side `(1; x; y)` whose Gram data `G` evaluates to
`(s, t, r)`, against its second row: `Q⁽¹⁾ = Qm 0 + z Qm 1` with `z = T / g` (`FLATNESS.md` (4.3)). -/
theorem Qm_val (h : Strict ρ) (G : Gram C0) {iP0 iB1 : Fr} {x y : Fin 3 → ℂ}
    (hx : ∀ j, Complex.normSq (x j) = 1) (hy : ∀ j, Complex.normSq (y j) = 1)
    (hs : G.s.val ρ = sS x) (hS : G.S.val ρ = conj (sS x)) (hT : G.T.val ρ = conj (sS y))
    (hr : G.r.val ρ = rS x y) (hc0 : G.c0.val ρ = (cR (rS x y) : ℂ)) (hc1 : G.c1.val ρ = (cR (sS y) : ℂ))
    {g η χ : ℝ} (hg : H.g.val ρ = g) (he : H.eta.val ρ = η) (hc : H.chi.val ρ = χ)
    (hgS : gS (sS x) (sS y) (rS x y) = g) (hg0 : 0 < g)
    (hzz : (TS x y / g) * conj (TS x y / g) = η) (hzs : (g : ℂ) * (TS x y / g + conj (TS x y / g)) = χ)
    (hP0 : P0 (sS x) (sS y) (rS x y) ≠ 0) (hP1 : P1 (sS x) (sS y) (rS x y) ≠ 0)
    (hP2 : P2 (sS x) (sS y) (rS x y) ≠ 0)
    (hi0 : iP0.val ρ = (P0 (sS x) (sS y) (rS x y))⁻¹) (hi1 : iB1.val ρ = (conj (P1 (sS x) (sS y) (rS x y)))⁻¹)
    (a c : Fin 3) :
    Q3 (sideMat x y) 1 a c = (Qm G iP0 iB1 0 a c).val ρ + TS x y / g * (Qm G iP0 iB1 1 a c).val ρ := by
  obtain ⟨f1, -, f3, f4, -⟩ := side_moments hx hy hgS hg0 hzz hzs hP0 hP1 hP2
  have hC := c0_ne h
  rw [Q3_row1 x y hx hy]
  fin_cases a <;> fin_cases c <;>
    simp only [Qm, Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.empty_val',
      Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.tail_cons, Matrix.head_fin_const,
      Frac.val_add hC, Frac.val_sub hC, Frac.val_mul, Frac.val_neg, fval_ofNat, fval_zero, hs, hS, hT, hr,
      hc0, hc1, hg, he, hc, hi0, hi1] <;>
    first
      | ring1
      | linear_combination (-2 * sS x) * f1
      | linear_combination -f3
      | linear_combination -f4

/-- Return R2's cleared third moments: `Qm 0 = H₀ / d_G` and `Qm 1 = g H₁ / d_G`, `d_G = P₀ P̄₁`. -/
theorem Qm_cleared (h : Strict ρ) (G : Gram C0) {iP0 iB1 : Fr} (hP : G.P0.val ρ ≠ 0) (hB : G.B1.val ρ ≠ 0)
    (hi0 : iP0.val ρ = (G.P0.val ρ)⁻¹) (hi1 : iB1.val ρ = (G.B1.val ρ)⁻¹) (a c : Fin 3) :
    (Qm G iP0 iB1 0 a c).val ρ = (H0m G a c).val ρ / (dG G).val ρ ∧
      (Qm G iP0 iB1 1 a c).val ρ = H.g.val ρ * (H1m G a c).val ρ / (dG G).val ρ := by
  have hC := c0_ne h
  fin_cases a <;> fin_cases c <;>
    simp only [Qm, H0m, H1m, dG, Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.empty_val',
      Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.tail_cons, Matrix.head_fin_const,
      Frac.val_add hC, Frac.val_sub hC, Frac.val_mul, Frac.val_neg, fval_ofNat, fval_zero, hi0, hi1] <;>
    constructor <;> (try field_simp) <;> (try ring)

/-! ### The two sides as candidates -/

theorem Gv_eq (h : Strict ρ) : QatlibOpenQuestions.MUB6.SeedAtlas.PublishedFlat.Model.sixI3 - (Em ρ)ᴴ * Em ρ =
    !![3, sv ρ, tv ρ; conj (sv ρ), 3, rv ρ; conj (tv ρ), conj (rv ρ), 3] := by
  have n : ∀ i, ρ i * conj (ρ i) = 1 := fun i => by rw [Complex.mul_conj, h.unit i, Complex.ofReal_one]
  have n' : ∀ i, conj (ρ i) * ρ i = 1 := fun i => by rw [mul_comm]; exact n i
  ext i j
  simp only [QatlibOpenQuestions.MUB6.SeedAtlas.PublishedFlat.Model.sixI3, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.mul_apply,
    Fin.sum_univ_three, Matrix.conjTranspose_apply, Complex.star_def, smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    simp [Em, QatlibOpenQuestions.MUB6.SeedAtlas.PublishedFlat.Model.corner, sv, tv, rv] <;>
    (first
      | ring1
      | linear_combination (-1 : ℂ) * n' 0 - n' 2
      | linear_combination (-1 : ℂ) * n' 1 - n' 3)

theorem unit_mul_conj {x : Fin 3 → ℂ} (hx : ∀ j, Complex.normSq (x j) = 1) (j : Fin 3) :
    x j * conj (x j) = 1 := by rw [Complex.mul_conj, hx j, Complex.ofReal_one]

theorem side_gram {x y : Fin 3 → ℂ} (hx : ∀ j, Complex.normSq (x j) = 1) (hy : ∀ j, Complex.normSq (y j) = 1) :
    sideMat x y * (sideMat x y)ᴴ =
      !![3, conj (sS x), conj (sS y); sS x, 3, conj (rS x y); sS y, rS x y, 3] := by
  have ex := unit_mul_conj hx; have ey := unit_mul_conj hy
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sideMat, Matrix.mul_apply, Fin.sum_univ_three, sS, rS, map_add, ex, ey]
  all_goals ring1

theorem horiz_cand (h : Strict ρ) {x y : Fin 3 → ℂ} (hx : ∀ j, Complex.normSq (x j) = 1)
    (hy : ∀ j, Complex.normSq (y j) = 1) (hs : sS x = sh ρ) (ht : sS y = th ρ) (hr : rS x y = rh ρ) :
    sideMat x y ∈ QatlibOpenQuestions.MUB6.SeedAtlas.PublishedFlat.Model.horizontalCandidates (Em ρ) := by
  refine ⟨?_, fun j => rfl, ?_⟩
  · intro i j; fin_cases i <;> simp [sideMat, hx, hy]
  · rw [side_gram hx hy, hs, ht, hr, ← G_eq h]; abel

theorem vert_cand (h : Strict ρ) {x y : Fin 3 → ℂ} (hx : ∀ j, Complex.normSq (x j) = 1)
    (hy : ∀ j, Complex.normSq (y j) = 1) (hs : sS x = sv ρ) (ht : sS y = tv ρ) (hr : rS x y = rv ρ) :
    (sideMat x y)ᵀ ∈ QatlibOpenQuestions.MUB6.SeedAtlas.PublishedFlat.Model.verticalCandidates (Em ρ) := by
  refine ⟨?_, fun i => rfl, ?_⟩
  · intro i j; fin_cases j <;> simp [sideMat, hx, hy]
  · have hT : ((sideMat x y)ᵀ)ᴴ * (sideMat x y)ᵀ = (sideMat x y * (sideMat x y)ᴴ)ᵀ := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply, Complex.star_def]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    have hM : (!![3, conj (sv ρ), conj (tv ρ); sv ρ, 3, conj (rv ρ); tv ρ, rv ρ, 3] : QatlibOpenQuestions.MUB6.SeedAtlas.PublishedFlat.Model.Mat3)ᵀ =
        !![3, sv ρ, tv ρ; conj (sv ρ), 3, rv ρ; conj (tv ρ), conj (rv ρ), 3] := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [hT, side_gram hx hy, hs, ht, hr, hM, ← Gv_eq h]; abel

/-! ### The weighted defects -/

theorem sum9_val (hC : ∀ k, (C0.f k).eval ρ ≠ 0) (f : Fin 3 → Fin 3 → Fr) :
    (sum9 f).val ρ = ∑ a, ∑ c, (f a c).val ρ := by
  simp only [sum9, Frac.val_add hC, Fin.sum_univ_three]; ring

/-- The algebra of return R2: with the third moments `(v₀ + ζ̄ v₁) / d_v` and `(m₀ + ζ m₁) / e`, on the
matched sheet (`ζ + ζ̄ = χ`, `ζ ζ̄ = η'`) the cleared weighted defect is `F₀ + ζ F₁`. -/
theorem W_alg {v0 v1 m0 m1 : Fin 3 → Fin 3 → ℂ} {ζ ζb χ η' e dv S : ℂ} (he : e ≠ 0) (hdv : dv ≠ 0)
    (h1 : ζ + ζb = χ) (h2 : ζ * ζb = η')
    (hF0 : (∑ a, ∑ c, v0 a c * m0 a c) + χ * (∑ a, ∑ c, v1 a c * m0 a c) +
      η' * (∑ a, ∑ c, v1 a c * m1 a c) - e * dv * S = 0)
    (hF1 : (∑ a, ∑ c, v0 a c * m1 a c) - ∑ a, ∑ c, v1 a c * m0 a c = 0) :
    ∑ a, ∑ c, (v0 a c + ζb * v1 a c) / dv * ((m0 a c + ζ * m1 a c) / e) - S = 0 := by
  have e1 : ∑ a, ∑ c, (v0 a c + ζb * v1 a c) / dv * ((m0 a c + ζ * m1 a c) / e) =
      ((∑ a, ∑ c, v0 a c * m0 a c) + ζ * ((∑ a, ∑ c, v0 a c * m1 a c) - ∑ a, ∑ c, v1 a c * m0 a c) +
        (ζ + ζb) * (∑ a, ∑ c, v1 a c * m0 a c) + ζ * ζb * (∑ a, ∑ c, v1 a c * m1 a c)) / (e * dv) := by
    simp only [Fin.sum_univ_three]; field_simp; ring
  rw [e1, h1, h2, hF1, sub_eq_zero, div_eq_iff (mul_ne_zero he hdv)]
  linear_combination hF0

/-- **The weighted defect `W₁₁` at a strict seed point**, from the two kernel checks `F0`, `F1` (return R2):
for actual sides on the two conjugate roots, `d_h d_v g² W₁₁ = F₀ + ζ F₁ = 0`. -/
theorem W_zero11 (h : Strict ρ) {ns : ℕ} (hF : F0.num.validR ns = true ∧ F1.num.validR ns = true)
    {x y x' y' : Fin 3 → ℂ} (hx : ∀ j, Complex.normSq (x j) = 1) (hy : ∀ j, Complex.normSq (y j) = 1)
    (hx' : ∀ j, Complex.normSq (x' j) = 1) (hy' : ∀ j, Complex.normSq (y' j) = 1)
    (hs : sS x = sh ρ) (ht : sS y = th ρ) (hr : rS x y = rh ρ)
    (hs' : sS x' = sv ρ) (ht' : sS y' = tv ρ) (hr' : rS x' y' = rv ρ) {ζ : ℂ}
    (hT : TS x y = ζ) (hT' : TS x' y' = conj ζ)
    (hζ : ζ * conj ζ = ((gG (sh ρ) (th ρ) (rh ρ) : ℝ) : ℂ) ^ 2 * (gEta (sh ρ) (th ρ) (rh ρ) : ℂ))
    (hζc : ζ + conj ζ = (gChi (sh ρ) (th ρ) (rh ρ) : ℂ))
    (hBdet : IsUnit (sideMat x y).det) :
    W (Em ρ) (sideMat x y) (sideMat x' y')ᵀ 1 1 = 0 := by
  obtain ⟨hg0, -, ⟨p0, p1, p2⟩, ⟨q0, q1, q2⟩⟩ := h.facts
  obtain ⟨eg, -, -⟩ := hv_eq h.unit
  obtain ⟨Hg, He, Hc, Hc0, Hc1, -, HP0, HB1, -, Hs, HS, -, HT, Hr, -⟩ := H_vals h
  obtain ⟨-, -, -, Vc0, Vc1, -, VP0, VB1, -, Vs, VS, -, VT, Vr, -⟩ := Vg_vals h
  obtain ⟨ig', i0h, i1h, -, i0v, i1v, -⟩ := inv_vals h
  have hC := c0_ne h
  set g := gG (sh ρ) (th ρ) (rh ρ)
  set η := gEta (sh ρ) (th ρ) (rh ρ)
  set χ := gChi (sh ρ) (th ρ) (rh ρ)
  have gne : (g : ℂ) ≠ 0 := by exact_mod_cast hg0.ne'
  have cd : ∀ w : ℂ, conj (w / g) = conj w / g := fun w => by rw [map_div₀, Complex.conj_ofReal]
  have hzz : ζ / g * conj (ζ / g) = η := by
    rw [cd]; field_simp; linear_combination hζ
  have hzs : (g : ℂ) * (ζ / g + conj (ζ / g)) = χ := by
    rw [cd]; field_simp; linear_combination hζc
  have hzz' : conj ζ / g * conj (conj ζ / g) = η := by
    rw [cd, Complex.conj_conj]; field_simp; linear_combination hζ
  have hzs' : (g : ℂ) * (conj ζ / g + conj (conj ζ / g)) = χ := by
    rw [cd, Complex.conj_conj]; field_simp; linear_combination hζc
  -- the cleared denominators `d_h = P₀ʰ P̄₁ʰ`, `d_v = P₀ᵛ P̄₁ᵛ`
  have dh0 : (dG H).val ρ ≠ 0 := by
    rw [dG, Frac.val_mul, HP0, HB1]; exact mul_ne_zero p0 ((map_ne_zero _).2 p1)
  have dv0 : (dG Vg).val ρ ≠ 0 := by
    rw [dG, Frac.val_mul, VP0, VB1]; exact mul_ne_zero q0 ((map_ne_zero _).2 q1)
  -- the third moments of the two sides against their second rows, `(H₀ + ζ H₁) / d`
  have QH : ∀ a c, Q3 (sideMat x y) 1 a c = ((H0m H a c).val ρ + ζ * (H1m H a c).val ρ) / (dG H).val ρ := by
    intro a c
    have := Qm_val h H hx hy (Hs.trans hs.symm) (HS.trans (by rw [hs])) (HT.trans (by rw [ht]))
      (Hr.trans hr.symm) (Hc0.trans (by rw [hr])) (Hc1.trans (by rw [ht])) Hg He Hc
      (by rw [gS_eq, hs, ht, hr]) hg0 (by rw [hT]; exact hzz) (by rw [hT]; exact hzs)
      (by rw [hs, ht, hr]; exact p0) (by rw [hs, ht, hr]; exact p1) (by rw [hs, ht, hr]; exact p2)
      (by rw [i0h, hs, ht, hr]) (by rw [i1h, hs, ht, hr]) a c
    obtain ⟨e0, e1⟩ := Qm_cleared h H (by rw [HP0]; exact p0) (by rw [HB1]; exact (map_ne_zero _).2 p1)
      (by rw [i0h, HP0]) (by rw [i1h, HB1]) a c
    rw [hT, e0, e1, Hg] at this
    rw [this]; field_simp
  have QV : ∀ a c, Q3 (sideMat x' y') 1 a c =
      ((H0m Vg a c).val ρ + conj ζ * (H1m Vg a c).val ρ) / (dG Vg).val ρ := by
    intro a c
    have := Qm_val h Vg hx' hy' (Vs.trans hs'.symm) (VS.trans (by rw [hs'])) (VT.trans (by rw [ht']))
      (Vr.trans hr'.symm) (Vc0.trans (by rw [hr'])) (Vc1.trans (by rw [ht'])) Hg He Hc
      (by rw [gS_eq, hs', ht', hr', eg]) hg0 (by rw [hT']; exact hzz') (by rw [hT']; exact hzs')
      (by rw [hs', ht', hr']; exact q0) (by rw [hs', ht', hr']; exact q1) (by rw [hs', ht', hr']; exact q2)
      (by rw [i0v, hs', ht', hr']) (by rw [i1v, hs', ht', hr']) a c
    obtain ⟨e0, e1⟩ := Qm_cleared h Vg (by rw [VP0]; exact q0) (by rw [VB1]; exact (map_ne_zero _).2 q1)
      (by rw [i0v, VP0]) (by rw [i1v, VB1]) a c
    rw [hT', e0, e1, Hg] at this
    rw [this]; field_simp
  -- `K = −U / g` and `K* = −U* / g`
  have KU : ∀ a b, (K a b).val ρ = -(UE a b).val ρ * (g : ℂ)⁻¹ := by
    intro a b; simp only [K, UE, Ginv, Frac.val_neg, Frac.val_add hC, Frac.val_mul, ig']; ring
  have KUs : ∀ b c, (Kst b c).val ρ = -(UEst b c).val ρ * (g : ℂ)⁻¹ := by
    intro b c; simp only [Kst, UEst, Ginv, Frac.val_neg, Frac.val_add hC, Frac.val_mul, ig']; ring
  have M : ∀ a c, (Kmap (Em ρ) * Q3 (sideMat x y) 1 * (Kmap (Em ρ))ᴴ) a c =
      ((UMU (H0m H) a c).val ρ + ζ * (UMU (H1m H) a c).val ρ) / ((dG H).val ρ * g * g) := by
    intro a c
    simp only [Matrix.mul_apply, Fin.sum_univ_three, ← K_val h, ← Kst_val h, KU, KUs, QH, UMU, UM,
      Frac.val_add hC, Frac.val_mul]
    field_simp
    ring
  have hcons : (∑ i, conj ((sideMat x' y')ᵀ i 1)) * (∑ j, conj (sideMat x y 1 j)) = Vg.S.val ρ * H.S.val ρ := by
    simp [sideMat, Fin.sum_univ_three, VS, HS, ← hs, ← hs', sS, map_add]
  rw [W_eq _ _ _ (horiz_cand h hx hy hs ht hr) (vert_cand h hx' hy' hs' ht' hr') hBdet,
    Matrix.transpose_transpose, hcons]
  simp only [QV, M]
  have f0 := Frac.val_eq_zero_of_validR hF.1 ρ
  have f1 := Frac.val_eq_zero_of_validR hF.2 ρ
  simp only [F0, F1, Jp, Frac.val_sub hC, Frac.val_add hC, Frac.val_mul, sum9_val hC, Hc, He, Hg] at f0 f1
  refine W_alg (mul_ne_zero (mul_ne_zero dh0 gne) gne) dv0 hζc hζ ?_ f1
  linear_combination f0

/-! ### The other three weighted defects, by relabelling (handoff M)

Exchanging rows 1, 2 of the corner (`E ↦ P E`, seeds `(a, b, c, d) ↦ (c, d, a, b)`) and of the horizontal side
(`B ↦ P B`, rows `x, y ↦ y, x`) keeps the forced block and swaps `W₁₁` with `W₁₂` (`W_rowPerm`); exchanging columns
(`E ↦ E P`, seeds `↦ (b, a, d, c)`, `C ↦ C P`) swaps `W₁q` with `W₂q` (`W_colPerm`).  The relabelled seed is again
strict, with the same invariants, and the relabelled sides are again actual sides with the same signatures. -/

/-- The seeds of `P E`: rows 1 and 2 of the corner exchanged. -/
def rowSwap (ρ : Fin 4 → ℂ) : Fin 4 → ℂ := ![ρ 2, ρ 3, ρ 0, ρ 1]
/-- The seeds of `E P`: columns 1 and 2 of the corner exchanged. -/
def colSwap (ρ : Fin 4 → ℂ) : Fin 4 → ℂ := ![ρ 1, ρ 0, ρ 3, ρ 2]

theorem Em_rowSwap : Em (rowSwap ρ) = (Em ρ).submatrix (Equiv.swap 1 2) id := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Em, QatlibOpenQuestions.MUB6.SeedAtlas.PublishedFlat.Model.corner, rowSwap, Equiv.swap_apply_of_ne_of_ne]

theorem Em_colSwap : Em (colSwap ρ) = (Em ρ).submatrix id (Equiv.swap 1 2) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Em, QatlibOpenQuestions.MUB6.SeedAtlas.PublishedFlat.Model.corner, colSwap, Equiv.swap_apply_of_ne_of_ne]

theorem sh_rowSwap : sh (rowSwap ρ) = th ρ := rfl
theorem th_rowSwap : th (rowSwap ρ) = sh ρ := rfl
theorem rh_rowSwap : rh (rowSwap ρ) = conj (rh ρ) := by
  simp only [rh, rowSwap, map_neg, map_add, map_one, map_mul, Complex.conj_conj]; simp; ring
theorem sv_rowSwap : sv (rowSwap ρ) = sv ρ := by simp only [sv, rowSwap]; simp; ring
theorem tv_rowSwap : tv (rowSwap ρ) = tv ρ := by simp only [tv, rowSwap]; simp; ring
theorem rv_rowSwap : rv (rowSwap ρ) = rv ρ := by simp only [rv, rowSwap]; simp; ring

theorem sh_colSwap : sh (colSwap ρ) = sh ρ := by simp only [sh, colSwap]; simp; ring
theorem th_colSwap : th (colSwap ρ) = th ρ := by simp only [th, colSwap]; simp; ring
theorem rh_colSwap : rh (colSwap ρ) = rh ρ := by simp only [rh, colSwap]; simp; ring
theorem sv_colSwap : sv (colSwap ρ) = tv ρ := rfl
theorem tv_colSwap : tv (colSwap ρ) = sv ρ := rfl
theorem rv_colSwap : rv (colSwap ρ) = conj (rv ρ) := by
  simp only [rv, colSwap, map_neg, map_add, map_one, map_mul, Complex.conj_conj]; simp; ring

/-- The invariants are unchanged by `(s, t, r) ↦ (t, s, r̄)`. -/
theorem gram_swap (s t r : ℂ) :
    gG t s (conj r) = gG s t r ∧ gEta t s (conj r) = gEta s t r ∧ gChi t s (conj r) = gChi s t r ∧
      gR t s (conj r) = gR s t r := by
  have hX : gX (conj r) = gX r := Complex.normSq_conj r
  have hP : gPs t s (conj r) = gPs s t r := by simp only [gPs, hX]; ring
  have hJ : gJ t s (conj r) = gJ s t r := by
    simp only [gJ]
    rw [show t * conj r * conj s = conj (s * r * conj t) by simp only [map_mul, Complex.conj_conj]; ring,
      Complex.conj_re]
  have hG : gG t s (conj r) = gG s t r := by simp only [gG, hP, hJ]
  have hE : gEta t s (conj r) = gEta s t r := by simp only [gEta, hP, hJ]
  have hC : gChi t s (conj r) = gChi s t r := by simp only [gChi, hP, hJ, hX]; ring
  exact ⟨hG, hE, hC, by simp only [gR, hG, hE, hC]⟩

theorem Strict.rowSwap (h : Strict ρ) : Strict (rowSwap ρ) :=
  ⟨fun i => by fin_cases i <;> simp [FlatCircuits.rowSwap, h.unit],
    by rw [sh_rowSwap, th_rowSwap, rh_rowSwap, (gram_swap _ _ _).2.2.2]; exact h.R⟩

theorem Strict.colSwap (h : Strict ρ) : Strict (colSwap ρ) :=
  ⟨fun i => by fin_cases i <;> simp [FlatCircuits.colSwap, h.unit],
    by rw [sh_colSwap, th_colSwap, rh_colSwap]; exact h.R⟩

/-- The side with its two lower rows exchanged. -/
theorem sideMat_swap (x y : Fin 3 → ℂ) : sideMat y x = (sideMat x y).submatrix (Equiv.swap 1 2) id := by
  ext i j; fin_cases i <;> simp [sideMat, Equiv.swap_apply_of_ne_of_ne]

theorem sideMatT_swap (x y : Fin 3 → ℂ) :
    (sideMat y x)ᵀ = ((sideMat x y)ᵀ).submatrix id (Equiv.swap 1 2) := by
  ext i j; fin_cases j <;> simp [sideMat, Equiv.swap_apply_of_ne_of_ne]

theorem rS_swap (x y : Fin 3 → ℂ) : rS y x = conj (rS x y) := by
  simp only [rS, map_add, map_mul, Complex.conj_conj]; ring

theorem TS_swap (x y : Fin 3 → ℂ) : TS y x = TS x y := by
  have hp : piS y x = piS x y := by simp only [piS]; ring
  have hh : hS y x = -hS x y := by simp only [hS]; ring
  simp only [TS, hp, hh, neg_sq]; ring

theorem det_sideMat_swap (x y : Fin 3 → ℂ) : (sideMat y x).det = -(sideMat x y).det := by
  rw [sideMat_swap, Matrix.det_permute, Equiv.Perm.sign_swap (by decide)]; simp

/-- The weighted defects `W₁q` (`q ≠ 0`): `W₁₂` is `W₁₁` at the row-relabelled seed. -/
theorem W_zero_row1 (h : Strict ρ)
    {ns : ℕ} (hF : F0.num.validR ns = true ∧ F1.num.validR ns = true)
    {x y x' y' : Fin 3 → ℂ} (hx : ∀ j, Complex.normSq (x j) = 1) (hy : ∀ j, Complex.normSq (y j) = 1)
    (hx' : ∀ j, Complex.normSq (x' j) = 1) (hy' : ∀ j, Complex.normSq (y' j) = 1)
    (hs : sS x = sh ρ) (ht : sS y = th ρ) (hr : rS x y = rh ρ)
    (hs' : sS x' = sv ρ) (ht' : sS y' = tv ρ) (hr' : rS x' y' = rv ρ) {ζ : ℂ}
    (hT : TS x y = ζ) (hT' : TS x' y' = conj ζ)
    (hζ : ζ * conj ζ = ((gG (sh ρ) (th ρ) (rh ρ) : ℝ) : ℂ) ^ 2 * (gEta (sh ρ) (th ρ) (rh ρ) : ℂ))
    (hζc : ζ + conj ζ = (gChi (sh ρ) (th ρ) (rh ρ) : ℂ))
    (hBdet : IsUnit (sideMat x y).det) (q : Fin 3) (hq : q ≠ 0) :
    W (Em ρ) (sideMat x y) (sideMat x' y')ᵀ 1 q = 0 := by
  obtain ⟨hG, hE, hC, -⟩ := gram_swap (sh ρ) (th ρ) (rh ρ)
  fin_cases q
  · exact absurd rfl hq
  · exact W_zero11 h hF hx hy hx' hy' hs ht hr hs' ht' hr' hT hT' hζ hζc hBdet
  · have e := W_zero11 h.rowSwap hF hy hx hx' hy' (by rw [sh_rowSwap]; exact ht)
      (by rw [th_rowSwap]; exact hs) (by rw [rS_swap, rh_rowSwap, hr]) (by rw [sv_rowSwap]; exact hs')
      (by rw [tv_rowSwap]; exact ht') (by rw [rv_rowSwap]; exact hr') (by rw [TS_swap]; exact hT) hT'
      (by rw [sh_rowSwap, th_rowSwap, rh_rowSwap, hG, hE]; exact hζ)
      (by rw [sh_rowSwap, th_rowSwap, rh_rowSwap, hC]; exact hζc)
      (by rw [det_sideMat_swap]; exact hBdet.neg)
    rw [Em_rowSwap, sideMat_swap x y, W_rowPerm] at e
    exact e

/-- **Matched flatness at a strict seed point**: for actual sides on the two conjugate roots, the four weighted
defects vanish.  `W₁₁` is checked (`W_zero11`); the other three are `W₁₁` at relabelled seeds. -/
theorem W_zero (h : Strict ρ)
    {ns : ℕ} (hF : F0.num.validR ns = true ∧ F1.num.validR ns = true)
    {x y x' y' : Fin 3 → ℂ} (hx : ∀ j, Complex.normSq (x j) = 1) (hy : ∀ j, Complex.normSq (y j) = 1)
    (hx' : ∀ j, Complex.normSq (x' j) = 1) (hy' : ∀ j, Complex.normSq (y' j) = 1)
    (hs : sS x = sh ρ) (ht : sS y = th ρ) (hr : rS x y = rh ρ)
    (hs' : sS x' = sv ρ) (ht' : sS y' = tv ρ) (hr' : rS x' y' = rv ρ) {ζ : ℂ}
    (hT : TS x y = ζ) (hT' : TS x' y' = conj ζ)
    (hζ : ζ * conj ζ = ((gG (sh ρ) (th ρ) (rh ρ) : ℝ) : ℂ) ^ 2 * (gEta (sh ρ) (th ρ) (rh ρ) : ℂ))
    (hζc : ζ + conj ζ = (gChi (sh ρ) (th ρ) (rh ρ) : ℂ))
    (hBdet : IsUnit (sideMat x y).det) (p q : Fin 3) (hp : p ≠ 0) (hq : q ≠ 0) :
    W (Em ρ) (sideMat x y) (sideMat x' y')ᵀ p q = 0 := by
  fin_cases p
  · exact absurd rfl hp
  · exact W_zero_row1 h hF hx hy hx' hy' hs ht hr hs' ht' hr' hT hT' hζ hζc hBdet q hq
  · have e := W_zero_row1 h.colSwap hF hx hy hy' hx' (by rw [sh_colSwap]; exact hs)
      (by rw [th_colSwap]; exact ht) (by rw [rh_colSwap]; exact hr) (by rw [sv_colSwap]; exact ht')
      (by rw [tv_colSwap]; exact hs') (by rw [rS_swap, rv_colSwap, hr']) hT (by rw [TS_swap]; exact hT')
      (by rw [sh_colSwap, th_colSwap, rh_colSwap]; exact hζ) (by rw [sh_colSwap, th_colSwap, rh_colSwap]; exact hζc)
      hBdet q hq
    rw [Em_colSwap, sideMatT_swap x' y', W_colPerm] at e
    exact e

end Seeds

end QatlibOpenQuestions.MUB6.SeedAtlas.PublishedFlat.L1.FlatCircuits

end
