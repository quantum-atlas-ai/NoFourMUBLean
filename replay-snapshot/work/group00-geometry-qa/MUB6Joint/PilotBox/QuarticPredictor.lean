import MUB6Joint.PilotBox.TensorEnclosures
import MUB6Joint.PilotBox.CubicPredictor

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.QuarticPredictor
open Matrix TangentArithmetic TensorColumns TensorEnclosures
open QatlibOpenQuestions.MUB6.SeedAtlas
open GramVariation (delta mixed bilinear factors)
open HigherJets (project rotate)
open DirectDifference (centerProducts)
open ProjectedPredictor (projected)
open PhysicalNormalMap (Parameters)
open PhysicalTensorGrid (grid)
open PhysicalTensorMap (evaluate mul mul_evaluate signed)
open PhysicalTensorChannel (sample)
open ProjectedTensorBox (Products physical)
open FirstOrderGram (horizontalDirection)

/-- The four slots in the two-pairs order used by the published interval calculation. -/
abbrev Slots := (Fin 4 × Fin 4) × (Fin 4 × Fin 4)

private def cross : Equiv.Perm Slots where
  toFun v := ((v.1.1,v.2.1),(v.1.2,v.2.2))
  invFun v := ((v.1.1,v.2.1),(v.1.2,v.2.2))
  left_inv := by rintro ⟨⟨a,b⟩,⟨c,d⟩⟩; rfl
  right_inv := by rintro ⟨⟨a,b⟩,⟨c,d⟩⟩; rfl

private def tailCycle : Equiv.Perm Slots where
  toFun v := ((v.1.1,v.2.2),(v.1.2,v.2.1))
  invFun v := ((v.1.1,v.2.1),(v.2.2,v.1.2))
  left_inv := by rintro ⟨⟨a,b⟩,⟨c,d⟩⟩; rfl
  right_inv := by rintro ⟨⟨a,b⟩,⟨c,d⟩⟩; rfl

private def headCycle : Equiv.Perm Slots where
  toFun v := ((v.1.2,v.2.1),(v.1.1,v.2.2))
  invFun v := ((v.2.1,v.1.1),(v.1.2,v.2.2))
  left_inv := by rintro ⟨⟨a,b⟩,⟨c,d⟩⟩; rfl
  right_inv := by rintro ⟨⟨a,b⟩,⟨c,d⟩⟩; rfl

private def switch : Equiv.Perm Slots := Equiv.prodComm _ _

/-- The pure fourfold tangent term, with the sign of the fourth ambient derivative. -/
def pureTerm (u : Grid 4) (du : ℤ) : Term 256 :=
  let A := mul (grid u) (grid u)
  ⟨signed 0 (mul A A),sample 0,(du*du)*(du*du)⟩

/-- The two quadratic factors, with the sign of the second ambient derivative. -/
def quadTerm (q : Grid 16) (dq : ℤ) : Term 256 :=
  ⟨signed 2 (mul (grid q) (grid q)),sample 2,dq*dq⟩

/-- The two tangent factors and one quadratic factor, with the sign of the third ambient derivative. -/
def mixedTerm (u : Grid 4) (q : Grid 16) (du dq : ℤ) : Term 256 :=
  ⟨signed 3 (mul (mul (grid u) (grid u)) (grid q)),sample 3,(du*du)*dq⟩

/-- Three quadratic pairings and six placements of one quadratic factor, followed by the pure term. -/
def terms (u : Grid 4) (q : Grid 16) (du dq : ℤ) : Fin 10 → Term 256 :=
  let Q := quadTerm q dq
  let M := mixedTerm u q du dq
  ![Q,Q.reindex (fourthPerm 4 cross),Q.reindex (fourthPerm 4 tailCycle),
    M.reindex (fourthPerm 4 switch),M.reindex (fourthPerm 4 (cross.trans switch)),
    M.reindex (fourthPerm 4 headCycle),M.reindex (fourthPerm 4 tailCycle),M.reindex (fourthPerm 4 cross),M,
    pureTerm u du]

private theorem paired (H : Matrix (Fin 6) (Fin 6) ℂ) (B : Inverse) (T : Term 256)
    (p : Parameters) (e : Equiv.Perm Slots)
    (prod_eq : ∀ a b c d,
      (p a*p b)*(p c*p d) = (p (e ((a,b),(c,d))).1.1*p (e ((a,b),(c,d))).1.2)*
        (p (e ((a,b),(c,d))).2.1*p (e ((a,b),(c,d))).2.2)) :
    Matrix.toEuclideanLin (physical H B (T.reindex (fourthPerm 4 e)).products
      (T.reindex (fourthPerm 4 e)).sample (T.reindex (fourthPerm 4 e)).den) (fourth p) =
      Matrix.toEuclideanLin (physical H B T.products T.sample T.den) (fourth p) := by
  rw [T.physical_reindex]
  exact fourth_reindex _ e p prod_eq

/-- The summed fourth-order matrix acts as the actual fourth projected Gram derivative. -/
theorem action (H : Matrix (Fin 6) (Fin 6) ℂ) (B : Inverse) (u : Grid 4) (q : Grid 16)
    (du dq : ℤ) (hu : 0 < du) (hq : 0 < dq) (p : Parameters) :
    let a := horizontalDirection u du p
    let b := horizontalDirection q dq (MixedTensor.dyad p p)
    projected (TangentDefect.leftMatrix B) (centerProducts H) (delta a) (delta b) 4 0 =
      Matrix.toEuclideanLin (combined H B (terms u q du dq)) (fourth p) := by
  dsimp only
  let W := TangentDefect.leftMatrix B
  let a := horizontalDirection u du p
  let b := horizontalDirection q dq (MixedTensor.dyad p p)
  let T := pureTerm u du
  let Q := quadTerm q dq
  let M := mixedTerm u q du dq
  let G := fun X : Term 256 => Matrix.toEuclideanLin (physical H B X.products X.sample X.den) (fourth p)
  have s : G T = project W (mixed (centerProducts H) a a [a,a]) := by
    have row (i : Fin 30) (k : Fin 6) :
        evaluate (mul (mul (grid u) (grid u)) (mul (grid u) (grid u))) ((du*du)*(du*du)) (fourth p) i k =
          (delta a (StoredJacobian.rowIndex i) k)^4 := by
      rw [fourth,mul_evaluate]
      simp only [mul_evaluate, PhysicalTensorGrid.evaluation]
      change (delta a _ _ * delta a _ _) * (delta a _ _ * delta a _ _) = _
      ring
    have action := PhysicalTensorMap.projection H B 0
      (mul (mul (grid u) (grid u)) (mul (grid u) (grid u))) ((du*du)*(du*du))
      (mul_pos (mul_pos hu hu) (mul_pos hu hu)) (fourth p) (fun i k => (delta a i k)^4) row
    refine action.symm.trans ?_
    apply congrArg (project W)
    funext i
    simp only [mixed,bilinear,factors,mul_one]
    refine Finset.sum_congr rfl fun k _ => ?_
    change (Complex.I^0 * centerProducts H i k) * _ = _
    simp only [pow_zero,one_mul,Complex.ofReal_mul,Complex.ofReal_pow]
    ring
  have t : G Q = -project W (mixed (centerProducts H) b b []) := by
    have row (i : Fin 30) (k : Fin 6) : evaluate (mul (grid q) (grid q)) (dq*dq) (fourth p) i k =
        delta b (StoredJacobian.rowIndex i) k * delta b (StoredJacobian.rowIndex i) k := by
      rw [fourth,mul_evaluate]
      simp only [PhysicalTensorGrid.evaluation, b]
    have action := PhysicalTensorMap.projection H B 2 (mul (grid q) (grid q)) (dq*dq)
      (mul_pos hq hq) (fourth p) (fun i k => delta b i k * delta b i k) row
    refine action.symm.trans ?_
    rw [← map_neg]
    apply congrArg (project W)
    funext i
    simp only [mixed,bilinear,factors,Pi.neg_apply,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    change (Complex.I^2 * centerProducts H i k) * _ = _
    rw [Complex.I_sq]
    simp only [Complex.ofReal_one, mul_one]
    all_goals ring
  have v : G M = -project W (mixed (rotate (centerProducts H)) a a [b]) := by
    have row (i : Fin 30) (k : Fin 6) :
        evaluate (mul (mul (grid u) (grid u)) (grid q)) ((du*du)*dq) (fourth p) i k =
          (delta a (StoredJacobian.rowIndex i) k)^2 * delta b (StoredJacobian.rowIndex i) k := by
      rw [fourth,mul_evaluate,mul_evaluate]
      simp only [PhysicalTensorGrid.evaluation]
      change delta a _ _ * delta a _ _ * delta b _ _ = _
      ring
    have action := PhysicalTensorMap.projection H B 3
      (mul (mul (grid u) (grid u)) (grid q)) ((du*du)*dq)
      (mul_pos (mul_pos hu hu) hq) (fourth p) (fun i k => (delta a i k)^2 * delta b i k) row
    refine action.symm.trans ?_
    rw [← map_neg]
    apply congrArg (project W)
    funext i
    simp only [mixed,bilinear,factors,mul_one,Pi.neg_apply,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    change (Complex.I^3 * centerProducts H i k)*_ = _
    simp only [pow_succ (Complex.I) 2,Complex.I_sq,neg_one_mul,rotate,Complex.ofReal_pow,Complex.ofReal_mul]
    ring
  have inCross (X : Term 256) : G (X.reindex (fourthPerm 4 cross)) = G X :=
    paired H B X p cross (by intro i j k l; dsimp [cross]; ring)
  have inTail (X : Term 256) : G (X.reindex (fourthPerm 4 tailCycle)) = G X :=
    paired H B X p tailCycle (by intro i j k l; dsimp [tailCycle]; ring)
  have inHead (X : Term 256) : G (X.reindex (fourthPerm 4 headCycle)) = G X :=
    paired H B X p headCycle (by intro i j k l; dsimp [headCycle]; ring)
  have inSwitch (X : Term 256) : G (X.reindex (fourthPerm 4 switch)) = G X :=
    paired H B X p switch (by intro i j k l; dsimp [switch,Equiv.prodComm]; ring)
  have inBoth (X : Term 256) : G (X.reindex (fourthPerm 4 (cross.trans switch))) = G X :=
    paired H B X p (cross.trans switch) (by intro i j k l; dsimp [cross,switch,Equiv.prodComm]; ring)
  rw [PredictorOriginJets.fourth, combined, map_sum, LinearMap.sum_apply]
  change project W (mixed (centerProducts H) a a [a,a]) - (3:ℝ) • project W (mixed (centerProducts H) b b []) -
    (6:ℝ) • project W (mixed (rotate (centerProducts H)) a a [b]) = ∑ i, G (terms u q du dq i)
  have qt : project W (mixed (centerProducts H) b b []) = -G Q := by rw [t,neg_neg]
  have vt : project W (mixed (rotate (centerProducts H)) a a [b]) = -G M := by rw [v,neg_neg]
  have sum_terms : (∑ i, G (terms u q du dq i)) =
      G Q + (G (Q.reindex (fourthPerm 4 cross)) + (G (Q.reindex (fourthPerm 4 tailCycle)) +
      (G (M.reindex (fourthPerm 4 switch)) + (G (M.reindex (fourthPerm 4 (cross.trans switch))) +
      (G (M.reindex (fourthPerm 4 headCycle)) + (G (M.reindex (fourthPerm 4 tailCycle)) +
      (G (M.reindex (fourthPerm 4 cross)) + (G M + G T)))))))) := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    all_goals rfl
  rw [← s,qt,vt,sum_terms,inCross Q,inTail Q,inSwitch M,inBoth M,inHead M,inTail M,inCross M]
  module

#print axioms action
run_cmd do
  for ax in ← Lean.collectAxioms ``action do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.QuarticPredictor
