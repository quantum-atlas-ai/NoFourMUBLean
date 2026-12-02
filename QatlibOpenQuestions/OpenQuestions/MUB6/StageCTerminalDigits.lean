module

public import QatlibOpenQuestions.OpenQuestions.MUB6.StageCTerminalLabels
import Lean.Elab.Tactic.Omega

/-! Exact conversion between the five terminal-grid coordinates and the packed source address.
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace QatlibOpenQuestions.MUB6.StageCTerminal

/-- The first free coordinate is the least significant source digit. -/
def encode : List (Fin 96) → ℕ
  | [] => 0
  | d::ds => 2*d.val+1 + 192*encode ds

private theorem unpack (ds : List (Fin 96)) (i : Fin ds.length) :
    (encode ds / 192^i.val) % 192 = 2*(ds.get i).val+1 := by
  induction ds with
  | nil => exact Fin.elim0 i
  | cons d ds ih =>
    have last : 2*d.val + 1 < 192 := by have := d.isLt; omega
    refine Fin.cases ?_ (fun k => ?_) i
    · change ((2*d.val+1+192*encode ds)/192^0)%192 = 2*d.val+1
      simp [Nat.add_mod, Nat.mod_eq_of_lt last]
    · have div : (encode (d::ds))/192 = encode ds := by
        rw [encode, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt last, Nat.zero_add]
      change (encode (d::ds)/192^(k.val+1))%192 = 2*(ds.get k).val+1
      rw [pow_succ', ← Nat.div_div_eq_div_mul, div]
      exact ih k

/-- Terminal-bin packed address in the authors' 192-tick representation. -/
def address (b : Fin 5 → Fin 96) : ℕ := encode (List.ofFn b)

/-- The decoded phase tick of a free coordinate is the odd numerator of its own midpoint. -/
theorem digit_address (b : Fin 5 → Fin 96) (j : Fin 5) :
    digit (address b) j.succ = (2*(b j).val+1 : ℕ) := by
  let k : Fin (List.ofFn b).length := ⟨j.val,by simp⟩
  have h := unpack (List.ofFn b) k
  change ((encode (List.ofFn b)/192^j.val%192 : ℕ) : ℤ) = _
  exact_mod_cast (show encode (List.ofFn b)/192^j.val%192 = 2*(b j).val+1 by
    simpa only [k,List.get_eq_getElem,List.getElem_ofFn] using h)

/-- Different closed-grid addresses have different packed midpoint codes. -/
theorem address_injective : Function.Injective address := by
  intro b c he
  funext i
  have h := congrArg (fun u => digit u i.succ) he
  simp only [digit_address] at h
  apply Fin.ext
  omega

end QatlibOpenQuestions.MUB6.StageCTerminal
