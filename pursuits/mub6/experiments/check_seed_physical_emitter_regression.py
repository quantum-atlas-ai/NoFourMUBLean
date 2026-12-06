"""Reconstruct every published Seed1 physical row source and compare exact bytes.

The reference directory is the original PhysicalPairs/Rows tree, not the
generated output. This verifies generator fidelity, not new Lean theorems.
"""
import argparse
import hashlib
import json
from pathlib import Path

from export_seed1_stagec_coloring import physical_graph
from export_seed1_stagec_pairs import PREFIX, render, row_proof


def check(reference):
    graph, hints, receipt = physical_graph()
    order = len(graph["orth"])
    if order != 783:
        raise ValueError("unexpected original Seed1 inventory")
    bits = {k:[int(x,16) for x in graph[k]] for k in ("orth","cross")}
    hashes = {}
    for i in range(order):
        for k in bits:
            if not all((bits[k][i]>>j&1)==(bits[k][j]>>i&1) for j in range(i,order)):
                raise ValueError(f"asymmetric graph at row {i}")
            if not all(i<j<order and not (bits[k][i]>>j&1) and 0<=int(w,16)<(1<<140)
                       for j,w in hints[k][i]):
                raise ValueError(f"invalid ascending hint at row {i}")
        body = render([PREFIX+".OrderedRows"],row_proof(i,order,hints["orth"][i],hints["cross"][i])).encode()
        original = reference/f"Row{i:03}.lean"
        if body != original.read_bytes():
            raise ValueError(f"source regression at {original}")
        hashes[str(i)] = hashlib.sha256(body).hexdigest()
    return {"scope":"source-level regression; all original row sources reconstructed, no new kernel claim",
            "n":order, "original_graph_sha256":receipt["graph_and_witnesses"]["sha256"],
            "orth_bits":sum(x.bit_count() for x in bits["orth"]),
            "cross_bits":sum(x.bit_count() for x in bits["cross"]), "source_hashes":hashes}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    result = check(args.reference)
    args.output.write_text(json.dumps(result,indent=2)+"\n")
    print("All",result["n"],"original physical row sources byte-identical")
