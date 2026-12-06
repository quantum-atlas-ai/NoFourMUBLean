module

public import QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer

theorem quad_abs_le {n : Type*} [Fintype n] (d : n → n → ℝ) (z : n → ℝ) (δ : ℝ)
    (hd : ∀ i j, |d i j| ≤ δ) :
    |quad d z| ≤ δ * (∑ i, |z i|)^2 := by
  have hprod : ∑ i, ∑ j, δ * |z i| * |z j| = δ * (∑ i, |z i|)^2 := by
    calc
      _ = ∑ i, (δ*|z i|)*(∑ j, |z j|) := by
        apply Finset.sum_congr rfl
        intro i _
        exact (Finset.mul_sum ..).symm
      _ = (∑ i, δ*|z i|)*(∑ j, |z j|) := (Finset.sum_mul ..).symm
      _ = _ := by rw [←Finset.mul_sum]; ring
  calc |quad d z| = |∑ i, ∑ j, d i j * z i * z j| := rfl
    _ ≤ ∑ i, ∑ j, |d i j * z i * z j| := by
      calc |∑ i, ∑ j, d i j * z i * z j| ≤
          ∑ i, |∑ j, d i j * z i * z j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i, ∑ j, |d i j * z i * z j| :=
          Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, δ * |z i| * |z j| := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      rw [abs_mul, abs_mul]
      have hleft : |d i j| * |z i| ≤ δ * |z i| :=
        mul_le_mul_of_nonneg_right (hd i j) (abs_nonneg _)
      exact mul_le_mul_of_nonneg_right hleft (abs_nonneg _)
    _ = δ * (∑ i, |z i|)^2 := hprod

/-- A uniform bound on the entry defect of a homogeneous Gram matrix. -/
theorem quad_defect_upper (D : Fin 5 → Fin 5 → ℝ) (z : Fin 5 → ℝ) (δ : ℝ)
    (hδ : 0≤δ) (entries : ∀ i j, |D i j|≤δ) (unit : ∑ i,(z i)^2=2) :
    quad D z ≤ 10*δ := by
  have mean : (∑ i,|z i|)^2 ≤ 5*∑ i,(z i)^2 := by
    simpa only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_ofNat,mul_one,sq_abs] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin 5 => (1:ℝ)) (fun i=>|z i|)
  rw [unit] at mean
  exact (le_abs_self _).trans ((quad_abs_le D z δ entries).trans
    ((mul_le_mul_of_nonneg_left mean hδ).trans_eq (by ring)))

/-- A rounded factor with entrywise error and strict remaining margin is
sufficient on the entire original closed cap. -/
theorem transfer_of_approx_gram
    (k : Fin 4 → Fin 5 → ℝ) (rows : Fin 5 → Fin 5 → ℝ)
    (p a : Fin 5 → ℝ) (m lam s δ : ℝ)
    (hcert : ∀ i j, |(∑ r,k r i*k r j)+(∑ n,p n*(rows n i*rows n j))+
        m/2*(a i*axis j+axis i*a j)-
        (lam*(if i=j then 1 else 0)+(s-2*lam)*(axis i*axis j))|≤δ)
    (hp : ∀ n, 0≤p n) (hm : 0≤m) (hδ : 0≤δ) (hs : s+10*δ<1)
    (z : Fin 5 → ℝ) (hunit : ∑ i,(z i)^2=2) (hone : z 4=1)
    (hcap : 0≤∑ i,a i*z i) :
    (∑ r,(∑ i,k r i*z i)^2)<1 := by
  let L (i j : Fin 5) : ℝ := (∑ r,k r i*k r j)+(∑ n,p n*(rows n i*rows n j))+
    m/2*(a i*axis j+axis i*a j)
  let R (i j : Fin 5) : ℝ := lam*(if i=j then 1 else 0)+(s-2*lam)*(axis i*axis j)
  let D (i j : Fin 5) : ℝ := L i j-R i j
  have err := quad_defect_upper D z δ hδ hcert hunit
  have eq : quad L z=quad R z+quad D z := by
    rw [←quad_add]
    apply congrArg (fun x=>quad x z)
    funext i j
    dsimp only [D]
    ring
  have ha : (∑ i,axis i*z i)=1 := by simp [axis,ite_mul,hone]
  simp only [L,R,quad_add,quad_scalar,quad_sum,quad_row,quad_mixed,quad_diag,ha,hunit,one_mul,mul_one] at eq
  have pos : 0≤∑ n,p n*(∑ i,rows n i*z i)^2 :=
    Finset.sum_nonneg fun n _=>mul_nonneg (hp n) (sq_nonneg _)
  nlinarith only [eq,err,pos,mul_nonneg hm hcap,hs]

/-- Rational data are checked without computing real functions. -/
def ApproxGramCheck (k : Fin 4 → Fin 5 → ℚ) (rows : Fin 5 → Fin 5 → ℚ)
    (p a : Fin 5 → ℚ) (m lam s δ : ℚ) : Prop :=
  (∀ i j, |(∑ r,k r i*k r j)+(∑ n,p n*(rows n i*rows n j))+
      m/2*(a i*axis j+axis i*a j)-
      (lam*(if i=j then 1 else 0)+(s-2*lam)*(axis i*axis j))|≤δ) ∧
  (∀ n,0≤p n) ∧ 0≤m ∧ 0≤δ ∧ s+10*δ<1

instance (k : Fin 4 → Fin 5 → ℚ) (rows : Fin 5 → Fin 5 → ℚ)
    (p a : Fin 5 → ℚ) (m lam s δ : ℚ) : Decidable (ApproxGramCheck k rows p a m lam s δ) := by
  unfold ApproxGramCheck
  infer_instance

theorem transfer_of_approx_rat (k : Fin 4 → Fin 5 → ℚ) (rows : Fin 5 → Fin 5 → ℚ)
    (p a : Fin 5 → ℚ) (m lam s δ : ℚ) (h : ApproxGramCheck k rows p a m lam s δ)
    (z : Fin 5 → ℝ) (hunit : ∑ i,(z i)^2=2) (hone : z 4=1)
    (hcap : 0≤∑ i,(a i:ℝ)*z i) :
    (∑ r,(∑ i,(k r i:ℝ)*z i)^2)<1 := by
  obtain ⟨hg,hp,hm,hδ,hs⟩ := h
  apply transfer_of_approx_gram (fun r i=>(k r i:ℝ)) (fun n i=>(rows n i:ℝ))
    (fun n=>(p n:ℝ)) (fun i=>(a i:ℝ)) (m:ℝ) (lam:ℝ) (s:ℝ) (δ:ℝ) _ _ _ _ _
    z hunit hone hcap
  · intro i j
    have hh := (Rat.cast_le (K:=ℝ)).mpr (hg i j)
    have hcast (b : Prop) [Decidable b] (q : ℚ) :
        (((if b then q else 0 : ℚ):ℝ))=if b then (q:ℝ) else 0 := by split <;> simp
    simpa [axis,hcast] using hh
  · intro n; exact_mod_cast hp n
  · exact_mod_cast hm
  · exact_mod_cast hδ
  · exact_mod_cast hs

#print axioms transfer_of_approx_rat
run_cmd do
  for n in [``quad_defect_upper,``transfer_of_approx_gram,``transfer_of_approx_rat] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer
