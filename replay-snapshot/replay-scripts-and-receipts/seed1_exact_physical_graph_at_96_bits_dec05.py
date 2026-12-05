"""Generate direct and jointly corrected edge witnesses for the original seed 1 labels."""
from hashlib import sha256
import gzip
import json
from pathlib import Path
import sys
from time import monotonic

import numpy as np

from assemble_actual_sc175_upper_join import put
from replay_seed1_more_tangent_bits_dec05 import data,folder,g,rounded,p_matrix,frame,den,trace

sys.setrecursionlimit(100000)
sys.set_int_max_str_digits(0)
source_phase = np.array(p_matrix, dtype=float) / g.SC.TWO_PI
source_frame = np.array(frame, dtype=float).transpose(1,2,0).reshape(36,4) / den
assert len(rounded) == len(trace["labels"]) == 783
assert source_phase.shape == (6,6) and source_frame.shape == (36,4)
t0 = monotonic()
print("constructing exact edge witnesses for 783 original label centers",flush=True)
graph = g.label_graph(data, rounded, source_phase, source_frame)
print(graph["stats"], "two_cliques", graph["found"], "clique_calls", graph["calls"],
      "elapsed", monotonic()-t0, flush=True)
graph["seed"] = 1
graph["precision"] = 96
graph["original_labels"] = 783
graph["source_trace_sha256"] = "397d2222eca5342b49af4aa9106956455a31424fe2f4b456546030f3992ec48a"
graph["tangent_sha256"] = sha256((folder/"T2Data.lean").read_bytes()).hexdigest()
out = folder / "physical-edge-witnesses.json.gz"
put(out, gzip.compress(json.dumps(graph,separators=(",",":")).encode(),mtime=0))
if not graph["found"]:
    graph["bitset"] = graph["calls"] > g.BITSET_MIN
    if graph["bitset"]:
        graph["QCH"], graph["qcalls"] = g.bitset_chunks(graph["oR"],graph["uR"],len(rounded))
    generate = folder/"physical"
    generate.mkdir(exist_ok=True)
    g.write_graph(generate, "NoFourMUBs.KernelAtlas.Seed1Check",
                  "the published seed 1 graph on the original label centers", graph,len(rounded))
    print("generated physical graph and clique-check modules",flush=True)
