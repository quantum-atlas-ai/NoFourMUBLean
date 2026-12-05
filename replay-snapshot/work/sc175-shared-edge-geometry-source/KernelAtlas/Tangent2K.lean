import KernelAtlas.SC175Replay.EdgeBase
import KernelAtlas.SC175Replay.Numerics
import KernelAtlas.Tangent2

/-!
# The sharper tangent test (v2): the kernel checker

A `Nat`-only checker for the v2 tests of `Tangent2.lean`, computed **directly from the six row values** of a bin (no
lane packing), and driven by a per-bin hint.

* Signed integers are pairs `(p, m)` of naturals with value `p − m` (`ZP`); `zmul`, `zadd`, `zabs` are four
  multiplications, two additions and one comparison.
* Square roots are integer upper bounds `s` with `X ≤ s²`: `isqU` computes a candidate (bisection for the bit length,
  then Newton), and the checker tests `X ≤ s²` itself, so `isqU` needs no proof.
* The hint `h` names the test: `h % 4 = 1` is the scalar test (6.12) on column `(h >>> 2) % 8`; `h % 4 = 2` is the
  linear test with multiplier `y_i = ((h >>> (2 + 10 i)) % 1024) − 512`; anything else is no test.  The hint is
  untrusted: the checker decides the named test for whatever `h` it is given.

The per-bin data: `s_i = acc_i − 6B` (Gaussian integer), `w_{ji} = row_j,i − B`, `N_i = |s_i|²`,
`Jt_{ij} = Im(conj(s_i) w_{ji})`, `Rt_{ij} = Re(conj(s_i) w_{ji})`, `Bt_{ik} = Σ_j T'_{kji} Jt_{ij}`
(`= Σ_j (T' − OT)_{kji} Jt_{ij}` because `Σ_j Jt_{ij} = 0`).
-/

namespace NoFourMUBs.KernelAtlas

open Matrix Hadamard6 NoFourMUBs.StageC

/-! ### Signed pairs -/





























/-! ### The untrusted square root -/







/-! ### Configuration -/







/-! ### The per-bin data -/















/-! ### Hints -/







/-! ### The tests -/











/-! ### The hinted traversal

As `binOK` of `Bins.lean`, with the v2 test after the direct test.  The hint list is threaded through the traversal:
every bin that survives the direct test consumes one hint (`0` if the list is exhausted). -/

noncomputable section

















def baseH (c : Cfg) (t : T2Cfg) (leafOK : LeafFn) (acc : V12) (t1 t2 t3 t4 t5 : CT) (hs : List ℕ) :
    Option (List ℕ) :=
  cond (rejectB c (c.lv 0) acc) (some hs)
    (cond (tang2B c t 0 (hd hs) acc (rowv c.W0 t1 t2 t3 t4 t5) || leafOK acc t1 t2 t3 t4 t5) (some (tl hs)) none)



/-- The recursive check of one bin at depth `d`. -/
def binH (c : Cfg) (t : T2Cfg) (leafOK : LeafFn) (d : ℕ) : BinFnH :=
  Nat.rec (motive := fun _ => BinFnH) (baseH c t leafOK) (fun d ih => stepH c t d ih) d



def top5H (c : Cfg) (t : T2Cfg) (leafOK : LeafFn) (a4 : V12) (c1 c2 c3 c4 : CT) (L5 : List CT) :
    List ℕ → Option (List ℕ) :=
  allH L5 fun c5 => binH c t leafOK 3 (a4.add c5.v) c1 c2 c3 c4 c5

def top4H (c : Cfg) (t : T2Cfg) (leafOK : LeafFn) (a3 : V12) (c1 c2 c3 : CT) (L4 L5 : List CT) :
    List ℕ → Option (List ℕ) :=
  allH L4 fun c4 => top5H c t leafOK (a3.add c4.v) c1 c2 c3 c4 L5

def top3H (c : Cfg) (t : T2Cfg) (leafOK : LeafFn) (a2 : V12) (c1 c2 : CT) (L3 L4 L5 : List CT) :
    List ℕ → Option (List ℕ) :=
  allH L3 fun c3 => top4H c t leafOK (a2.add c3.v) c1 c2 c3 L4 L5

/-- One sub-slab (first two coordinate trees fixed) with its hint list. -/
def subH (c : Cfg) (t : T2Cfg) (leafOK : LeafFn) (c1 c2 : CT) (L3 L4 L5 : List CT) (hs : List ℕ) : Bool :=
  Option.isSome (top3H c t leafOK ((c.W0.add c1.v).add c2.v) c1 c2 L3 L4 L5 hs)

end

end NoFourMUBs.KernelAtlas
