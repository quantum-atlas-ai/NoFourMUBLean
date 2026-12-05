import KernelAtlas.Seed1Check.ColorCertificate.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.Seed1Check.ColorCertificate
noncomputable def color (v k : Nat) : Nat := mask (choiceIndex (5*v+k))
noncomputable def covered (v : Nat) : Nat :=
  color v 0 ||| (color v 1 ||| (color v 2 ||| (color v 3 ||| color v 4)))
noncomputable def bounds (v : Nat) : Bool :=
  (List.range 5).all fun k => decide (choiceIndex (5*v+k) < maskCount)
noncomputable def subsetCheck (v : Nat) : Bool :=
  ((decide (rankValue v < 2)) && bounds v) && (((cross v &&& domain (rankValue v)) ||| covered v) == covered v)
noncomputable def domainCheck (k j : Nat) : Bool :=
  (domain k).testBit j == decide (k ≤ rankValue j)
noncomputable def symmetryCheck (v j : Nat) : Bool :=
  (cross v).testBit j == (cross j).testBit v
noncomputable def maskCheck (k j : Nat) : Bool :=
  !(mask k).testBit j || ((orth j &&& mask k) == 0)
noncomputable def maskRow (k : Nat) : Bool := (List.range 783).all (maskCheck k)
noncomputable def symRow (v : Nat) : Bool := (List.range 783).all (symmetryCheck v)
noncomputable def domainRow (k : Nat) : Bool := (List.range 783).all (domainCheck k)
noncomputable def rowsPass (p : Nat → Bool) (s n : Nat) : Bool :=
  (List.range n).all fun j => p (s+j)
end NoFourMUBs.KernelAtlas.Seed1Check.ColorCertificate
