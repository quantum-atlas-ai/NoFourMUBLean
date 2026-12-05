from continue_proofs_dec03 import t,build,script
p=t/'group00-geometry-qa'
for n in [2346,2569,2598,2634]:
    build(f'pilot-actual-frozen-gram-{n}',p,[f'MUB6Joint.PilotGram.Stored{n}'],10)
script('pilot-original-normal-gram-assembly','pilot_gram_aggregate')
