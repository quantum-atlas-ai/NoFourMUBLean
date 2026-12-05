from continue_proofs_dec03 import t,w,e,strict,build,done,script
p=strict/'.lake/mub6-joint/work/package'
assert done('strict-table-rational-consumer-v3') and 'lean::memory_exception' in (t/'strict-qa-physical-2346.log').read_text()
for n in (2346,2569,2598,2634,2728):
    build('strict-qa-physical-'+str(n),p,['MUB6Joint.FourierPilot.Seed'+str(n)+'Physical'],10)
script('four-physical-charts','strict_on_actual_charts',w,t,e)
