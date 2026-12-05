"""Check the selected physically supported graph, its labelled pairs, and its Stage C adapter."""
from continue_proofs_dec03 import build,t

project=t/"sc175-factored-release"
prefix="KernelAtlas.Seed1Check.PhysicalPairs"
rank="KernelAtlas.Seed1Check.PhysicalColor"
build("seed1-physical-graph-last-label-pilot",project,[prefix+".Rows.Row782"],4)
build("seed1-physical-graph-first-label-with-exact-joint-hints",project,[prefix+".Rows.Row000"],4)
build("seed1-physical-graph-ranked-clique-exclusion",project,[rank+".Six"],4)
for lo in reversed(range(0,783,24)):
    build(f"seed1-published-physical-graph-pairs-{lo:03}",project,[prefix+f".Rows.Block{lo:03}"],4)
build("seed1-stagec-consumes-the-supported-physical-graph",project,[prefix+".Stage"],4)
