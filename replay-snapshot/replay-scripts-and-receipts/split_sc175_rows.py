"""Split the 144 independent published SC175 checks without editing any declaration."""
import argparse
import hashlib
from pathlib import Path
import re
import subprocess

REV = "827b48379bf52fc0272654afe54f682f7eb77036"
BASE = "kernel_atlas/lean/KernelAtlas/X/SC175"
NS = "NoFourMUBs.KernelAtlas.X.SC175"
MOD = "KernelAtlas.X.SC175"
END = f"end {NS}\n".encode()

def generate(repo, out):
    for i in range(12):
        name = f"H2Slab{i:02}.lean"
        raw = subprocess.check_output(["git", "-C", str(repo), "show", f"{REV}:{BASE}/{name}"])
        starts = list(re.finditer(r"^noncomputable def hs_(\d+)_(\d+) : List ℕ".encode(), raw, re.M))
        assert [(int(m[1]), int(m[2])) for m in starts] == [(i,j) for j in range(12)]
        assert raw.endswith(END)
        header = raw[:starts[0].start()]
        chunks = []
        imports = []
        for j, match in enumerate(starts):
            end = starts[j+1].start() if j < 11 else len(raw)-len(END)
            block = raw[match.start():end]
            proof = (f"theorem sub2_{i}_{j} : subL cfg t2cfg (leafLH labs2 labT2 408) "
                     f"T1_{i} T2_{j} L3 L4 L5 hs_{i}_{j} = true := by decide +kernel\n").encode()
            assert block.count(proof)==1 and block.count(b"\ntheorem ")==1
            child = f"Cell{i:02}_{j:02}"
            dst = out/"Subslabs"/(child+".lean")
            dst.parent.mkdir(parents=True, exist_ok=True)
            dst.write_bytes(header + block + END)
            assert dst.read_bytes()[len(header):-len(END)]==block
            imports.append(f"import {MOD}.Subslabs.{child}\n")
            chunks.append(block)
        assert header+b"".join(chunks)+END==raw
        (out/name).write_text("".join(imports))
        print(name,hashlib.sha256(raw).hexdigest())
    print("Preserved 144 pairs of original hint definitions and kernel proofs.")

if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repo",type=Path)
    parser.add_argument("output",type=Path)
    args=parser.parse_args()
    generate(args.repo,args.output)
