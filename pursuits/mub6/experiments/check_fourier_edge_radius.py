"""Check the published F6-012 radius and identify its upstream phase theorem."""

from fractions import Fraction
import gzip
import hashlib
import json
from pathlib import Path
import tarfile

from check_seed_atlas_cap_rows import ATLAS, EXPECTED_SHA256


def check():
    raw = ATLAS.read_bytes()
    if hashlib.sha256(raw).hexdigest() != EXPECTED_SHA256:
        raise ValueError("unexpected atlas checksum")
    edge, = json.loads(gzip.decompress(raw))["edge"]
    if (edge["chart"],edge["exclusion"]) != ("F6-012","X"):
        raise ValueError("unexpected Fourier edge chart")
    radius = Fraction.from_float(float.fromhex(edge["x_radius"]))
    gap = Fraction(7,40) - radius
    if (radius,gap) != (Fraction(3152519739159347,18014398509481984), Fraction(1,90071992547409920)):
        raise ValueError("the published dyadic radius changed")
    graph_radius = Fraction.from_float(float.fromhex(edge["graph"]["R"]))
    graph_sigma = Fraction.from_float(float.fromhex(edge["graph"]["sigma"]))
    if not (graph_radius > 0 and graph_sigma > 0 and 12 * graph_radius**2 < graph_sigma**2 < 3):
        raise ValueError("the graph radius or normal lower bound is incompatible with the Fourier spectrum")
    names = ["lean/NoFourMUBs/X/Main.lean","lean/NoFourMUBs/X/Radius0175.lean",
             "lean/NoFourMUBs/X/Frame.lean",
             "lean/NoFourMUBs/SeedAtlas/XShape.lean","kernel_atlas/lean/KernelAtlas/X/SC175/XC.lean"]
    hashes = {}
    with tarfile.open(ATLAS.with_name("nofour-827b4837.tar.gz"),"r:gz") as archive:
        for name in names:
            file = archive.extractfile(name)
            if file is None:
                raise ValueError(f"missing source {name}")
            hashes[name] = hashlib.sha256(file.read()).hexdigest()
    return {"chart":edge["chart"],"exclusion":edge["exclusion"],"x_radius_hex":edge["x_radius"],
            "x_radius_exact":str(radius),"phase_theorem_radius":"7/40","positive_difference":str(gap),
            "graph_radius_exact":str(graph_radius),"graph_sigma_exact":str(graph_sigma),
            "atlas_sha256":EXPECTED_SHA256,"upstream_source_sha256":hashes}


if __name__ == "__main__":
    print(json.dumps(check(),indent=2))
