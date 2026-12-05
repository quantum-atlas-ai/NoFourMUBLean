from continue_proofs_dec03 import t,e,call
p=t/'packed-qa';python=t.parent/'mub6-t1t3-env-20261201/bin/python'
call('checked-pilot-jacobian-inputs',[e,'--project','.', 'run','--no-prepare','--allow-local-heavy','--full-gate','--jobs','1','--lean-threads','1','--memory-budget','2GiB','--local-pool-cpu','4','--local-pool-mib','24576','--module-timeout','9600','--stage-timeout','86400','--',python,'-B',t/'actual_pilot_jacobians.py'],p)
