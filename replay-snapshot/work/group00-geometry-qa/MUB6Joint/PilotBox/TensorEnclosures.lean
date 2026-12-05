import MUB6Joint.PilotBox.ProjectedTensorBox
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.TensorEnclosures
open Matrix TangentArithmetic ProjectedTensorBox
open TangentIntervals (BoundWeights)

/-- One signed, possibly reindexed physical term of a projected Taylor coefficient. -/
structure Term (n : ℕ) where
  products : Products n
  sample : Fin 30 → Fin 30
  den : ℤ

/-- Reindex the columns in a raw tensor without changing the physical row weights. -/
def Term.reindex {n : ℕ} (T : Term n) (perm : Fin n → Fin n) : Term n :=
  ⟨fun i k j => T.products i k (perm j), T.sample, T.den⟩

/-- The actual matrix obtained by combining the signed Taylor terms. -/
noncomputable def combined {n m : ℕ} (H : Matrix (Fin 6) (Fin 6) ℂ) (B : Inverse)
    (terms : Fin m → Term n) : Matrix (Fin 21) (Fin n) ℝ :=
  ∑ t, physical H B (terms t).products (terms t).sample (terms t).den

/-- The physical matrix of a reindexed term is precisely the corresponding column submatrix. -/
theorem Term.physical_reindex {n : ℕ} (T : Term n) (perm : Fin n → Fin n)
    (H : Matrix (Fin 6) (Fin 6) ℂ) (B : Inverse) :
    physical H B (T.reindex perm).products (T.reindex perm).sample (T.reindex perm).den =
      (physical H B T.products T.sample T.den).submatrix id perm := rfl

private theorem lift_scale (x d f common : ℤ) (he : d*f = common) (hc : 0 < common) :
    (x:ℝ)/(d:ℝ) = ((x*f:ℤ):ℝ)/(common:ℝ) := by
  have hf : (f:ℝ) ≠ 0 := by
    exact_mod_cast (show f ≠ 0 by intro z; rw [z,mul_zero] at he; exact hc.ne' he.symm)
  rw [← he, Int.cast_mul, Int.cast_mul]
  exact (mul_div_mul_right _ _ hf).symm

private theorem common_bound {m : ℕ} (x mid rad : Fin m → ℝ)
    (entry : ∀ t, |x t-mid t| ≤ rad t) :
    |(∑ t,x t)-(∑ t,mid t)| ≤ ∑ t,rad t := by
  rw [← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => entry t)

/-- Every entry of the actual summed Taylor matrix lies in the supplied rational box once
its midpoint and width have been replayed in exact integers. -/
theorem checked_entry {n m : ℕ} (H : Matrix (Fin 6) (Fin 6) ℂ) (s : Tables) (B : Inverse)
    (inside : ∀ i k, (box s (1/2^26) i k).Mem (H i k)) (weights : BoundWeights s)
    (terms : Fin m → Term n) (pos : ∀ t, 0 < (terms t).den)
    (common d : ℤ) (hc : 0 < common) (hd : 0 < d) (f : Fin m → ℤ)
    (factors : ∀ t, scale (terms t).den*f t = common)
    (i : Fin 21) (j : Fin n) (mid rad : ℤ)
    (midEq : (∑ t, midpoint s B (terms t).products (terms t).sample i j * f t)*d = mid*common)
    (radEq : (∑ t, width s B (terms t).products (terms t).sample i j * f t)*d = rad*common) :
    |combined H B terms i j - (mid:ℝ)/(d:ℝ)| ≤ (rad:ℝ)/(d:ℝ) := by
  let x := fun t => physical H B (terms t).products (terms t).sample (terms t).den i j
  let M := fun t => midpoint s B (terms t).products (terms t).sample i j
  let R := fun t => width s B (terms t).products (terms t).sample i j
  have one (t : Fin m) : |x t - (M t:ℝ)/(scale (terms t).den:ℝ)| ≤
      (R t:ℝ)/(scale (terms t).den:ℝ) :=
    entry_mem s H inside weights B (terms t).products (terms t).sample (terms t).den (pos t) i j
  have convert_sum (num : Fin m → ℤ) (target : ℤ)
      (match_sum : (∑ t, num t*f t)*d = target*common) :
      (∑ t, (num t:ℝ)/(scale (terms t).den:ℝ)) = (target:ℝ)/(d:ℝ) := by
    calc
      _ = ∑ t, ((num t*f t:ℤ):ℝ)/(common:ℝ) := by
        apply Finset.sum_congr rfl
        intro t _
        exact lift_scale (num t) (scale (terms t).den) (f t) common (factors t) hc
      _ = _ := by
        rw [← Finset.sum_div, ← Int.cast_sum]
        have hc' : (common:ℝ) ≠ 0 := by exact_mod_cast hc.ne'
        have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
        exact (div_eq_div_iff hc' hd').mpr (by exact_mod_cast match_sum)
  have bound := common_bound x (fun t => (M t:ℝ)/(scale (terms t).den:ℝ))
    (fun t => (R t:ℝ)/(scale (terms t).den:ℝ)) one
  rw [convert_sum M mid midEq,convert_sum R rad radEq] at bound
  simpa only [combined,Matrix.sum_apply,x] using bound

#print axioms checked_entry
run_cmd do
  for ax in ← Lean.collectAxioms ``checked_entry do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.TensorEnclosures
