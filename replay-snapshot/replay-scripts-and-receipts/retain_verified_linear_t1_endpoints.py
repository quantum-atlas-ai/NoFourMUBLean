"""Retain the Lean objects that check the two rational pi endpoints."""
import json
from pathlib import Path

from retain_verified_group00_sources_dec05 import (
    actual, axe, dump, hash_file, notes, repo, source, successful, white, work,
)

assert successful('group00-two-linear-t1-exact-at-both-pi-endpoints')
dest = notes/'fourier-group00-linear-t1-replay.json'
record = json.loads(dest.read_bytes())
payload = {}
for cap in record['cases']:
    seed = cap['seed']
    module = 'QatlibOpenQuestions.OpenQuestions.MUB6.'+cap['generated_lean']['module']
    trace, setup, proof = actual(module,payload)
    assert proof['source_sha256']==cap['generated_lean']['source_sha256']
    evidence = axe(trace)
    exact = f'QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer.LinearShard{seed}to{seed+1}'
    decls = {name:evidence[name] for name in (exact+'.all_entries',exact+'.all_valid')}
    assert all(set(a)==white for a in decls.values())
    parent = 'QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransferShards'
    artifact, = [Path(f) for paths in setup['importArts'][parent] for f in paths if f.endswith('.olean')]
    parent_source = source(parent)
    assert (repo/parent_source).read_bytes()==(work/parent_source).read_bytes()
    proof.update({'module':module,'declarations':decls,'actual_imports': {
        parent:{'source_sha256':hash_file(work/parent_source),'olean_sha256':hash_file(artifact)}}})
    cap['lean_endpoint_check']=proof

for dest_file, data in payload.items():
    dest_file.write_bytes(data)
dump(dest,record)
