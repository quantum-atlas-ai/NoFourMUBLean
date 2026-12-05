"""Find exact binary grids for all released radian centers and tangent frames."""

from collections import Counter
import json

from check_atlas_tangent_norms import read_atlas
from check_seed_atlas_cap_rows import decode_dyadic


def profile(records, field, length):
    exponents = Counter()
    entries_above_60 = 0
    for seed in records:
        if len(seed[field]) != length:
            raise ValueError(f"unexpected shape for {field}")
        maximum = 0
        for term in seed[field]:
            denominator = decode_dyadic(term).denominator
            bits = denominator.bit_length() - 1
            if denominator != 2**bits:
                raise ValueError(f"non-dyadic value in {field}")
            maximum = max(maximum, bits)
            entries_above_60 += bits > 60
        exponents[maximum] += 1
    return {
        "seeds": len(records),
        "coefficients": len(records) * length,
        "coefficients_above_60_bits": entries_above_60,
        "seeds_above_60_bits": sum(n for e, n in exponents.items() if e > 60),
        "common_denominator_exponent": max(exponents),
        "per_seed_exponent_counts": dict(sorted(exponents.items())),
    }


if __name__ == "__main__":
    records = read_atlas()
    print(json.dumps({k: profile(records, k, size) for k, size in (("P", 36), ("U", 144))}, indent=2))
