module

@[expose] public def facetSmokeValue : Nat := 84 / 2

public theorem facetSmokeVerified : facetSmokeValue = 42 := by decide +kernel
