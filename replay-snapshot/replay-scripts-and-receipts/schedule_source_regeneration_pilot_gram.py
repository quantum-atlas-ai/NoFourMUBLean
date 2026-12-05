from continue_proofs_dec03 import t,e,call
call('real-gram-source-identity',[e,'run','--no-prepare','--allow-local-heavy','--full-gate','--jobs','1','--lean-threads','1','--memory-budget','2GiB','--local-pool-cpu','4','--local-pool-mib','24576','--',t.parent/'mub6-t1t3-env-20261201/bin/python','-B',t/'compare_four_pilot_jacobians.py'],t/'packed-qa')
