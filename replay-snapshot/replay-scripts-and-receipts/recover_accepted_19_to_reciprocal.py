from continue_proofs_dec03 import t,strict,build,done
key='pilot-physical-reciprocal-pair'
assert done('pilot-physical-t0-v5') and 'lean::memory_exception' in (t/(key+'.log')).read_text()
build(key,strict/'.lake/mub6-joint/work/package',['MUB6Joint.Mixed.Group00Reciprocal'],10)
