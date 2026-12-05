module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Data.Complex.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.GroupTheory.SemidirectProduct
public import QatlibOpenQuestions.Concepts.SemidirectHSP.G0R0a

/-!
oq_supports: semidirect-hsp

Fixed research source: PR #232 at b3a14e80e689e88279cdd20f48a70fc9a95e137d.
This module preserves the original declaration namespaces and mathematical scope.
See pursuits/semidirect-hsp/consolidation.md for source and validation boundaries.
-/

@[expose] public section

set_option autoImplicit false

open ComplexOrder ComplexConjugate Complex Matrix Finset

noncomputable section

namespace G1Probe2

section Dihedral

variable (N : ℕ) [_nonzero : NeZero N]

/-- `DihedralSemidirect N` 有限。 -/
instance instFintypeD : Fintype (G0R0.DihedralSemidirect N) :=
  Fintype.ofEquiv _ SemidirectProduct.equivProd.symm

/-- 反射生成元。 -/
def reflElt : G0R0.DihedralSemidirect N := ⟨1, Multiplicative.ofAdd 1⟩

lemma reflElt_sq : reflElt N * reflElt N = 1 := by
  refine SemidirectProduct.ext ?_ ?_
  · rw [SemidirectProduct.mul_left]
    show (1 : Multiplicative (ZMod N)) *
      G0R0.dihedralAction N (Multiplicative.ofAdd 1) (1 : Multiplicative (ZMod N)) = 1
    rw [map_one, one_mul]
  · rw [SemidirectProduct.mul_right]
    show Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = (1 : Multiplicative (ZMod 2))
    have h : (((1 : ZMod 2)) + 1) = 0 := by decide
    rw [← ofAdd_add, h, ofAdd_zero]

lemma reflElt_inv : (reflElt N)⁻¹ = reflElt N := inv_eq_iff_mul_eq_one.mpr (reflElt_sq N)

lemma mem_reflElt_zpowers {g} (hg : g ∈ Subgroup.zpowers (reflElt N)) :
    g = 1 ∨ g = reflElt N := by
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hg
  subst hm
  clear hg
  induction m using Int.induction_on with
  | zero => exact Or.inl (zpow_zero _)
  | succ n ih =>
    rw [_root_.zpow_add, zpow_one]
    rcases ih with h | h
    · rw [h, one_mul]; exact Or.inr rfl
    · rw [h, reflElt_sq]; exact Or.inl rfl
  | pred n ih =>
    have hshift : (((-↑n : ℤ)) - 1) = -↑n + (-1 : ℤ) := by ring
    rw [hshift, _root_.zpow_add, _root_.zpow_neg_one, reflElt_inv]
    rcases ih with h | h
    · rw [h, one_mul]; exact Or.inr rfl
    · rw [h, reflElt_sq]; exact Or.inl rfl

/-- 陪集代表。 -/
def cosetRep (d : ZMod N) (t : ZMod 2) : G0R0.DihedralSemidirect N :=
  ⟨Multiplicative.ofAdd d, Multiplicative.ofAdd t⟩

lemma cosetRep_mul_reflElt (d : ZMod N) (t : ZMod 2) :
    cosetRep N d t * reflElt N = cosetRep N d (t + 1) := by
  refine SemidirectProduct.ext ?_ ?_
  · rw [SemidirectProduct.mul_left]
    show Multiplicative.ofAdd d *
      G0R0.dihedralAction N (Multiplicative.ofAdd t) (1 : Multiplicative (ZMod N))
      = Multiplicative.ofAdd d
    rw [map_one, mul_one]
  · rw [SemidirectProduct.mul_right]
    show Multiplicative.ofAdd t * Multiplicative.ofAdd 1 = Multiplicative.ofAdd (t + 1)
    exact ofAdd_add _ _

lemma cosetRep_left_injective (t t' : ZMod 2) {d d' : ZMod N}
    (hc : cosetRep N d t = cosetRep N d' t') : d = d' := by
  exact Multiplicative.ofAdd.injective
    (show Multiplicative.ofAdd d = Multiplicative.ofAdd d' from
      congrArg SemidirectProduct.left hc)

/-- 基向量。 -/
def ketOf {n : Type} [DecidableEq n] (g : n) : n → ℂ :=
  fun i => if i = g then 1 else 0

lemma ketOf_self {n : Type} [DecidableEq n] (g : n) : ketOf g g = 1 := by
  rw [ketOf]
  exact if_pos rfl

lemma ketOf_ne {n : Type} [DecidableEq n] {g i : n} (h : i ≠ g) : ketOf g i = 0 := if_neg h

/-- 秩一算子。 -/
def ketBra {n : Type} (v : n → ℂ) : Matrix n n ℂ :=
  Matrix.of fun i j => v i * conj (v j)

lemma ketBra_apply {n : Type} (v : n → ℂ) (i j : n) :
    ketBra v i j = v i * conj (v j) := rfl

lemma ketBra_ketOf_mul_zero {n : Type} [Fintype n] [DecidableEq n] {g h : n} (hne : g ≠ h) :
    ketBra (ketOf g) * ketBra (ketOf h) = 0 := by
  funext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  by_cases hi : i = g
  · refine Finset.sum_eq_zero (fun k _ => ?_)
    simp only [ketBra_apply, ketOf]
    rw [if_pos hi]
    by_cases hk : k = g
    · rw [if_pos hk, if_neg (fun hc : k = h => hne (hk.symm.trans hc))]
      simp
    · rw [if_neg hk, map_zero (starRingEnd ℂ), mul_zero, zero_mul]
  · refine Finset.sum_eq_zero (fun k _ => ?_)
    simp only [ketBra_apply, ketOf]
    rw [if_neg hi]
    simp

#check @ketBra_ketOf_mul_zero

example (d d' : ZMod N) (t t' : ZMod 2) (h : d ≠ d') :
    ketBra (ketOf (cosetRep N d t)) * ketBra (ketOf (cosetRep N d' t')) = 0 :=
  ketBra_ketOf_mul_zero (by
    intro hEq
    exact h (cosetRep_left_injective N t t' hEq))

end Dihedral

end G1Probe2
