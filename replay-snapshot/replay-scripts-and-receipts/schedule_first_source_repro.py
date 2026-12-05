from continue_proofs_dec03 import call,t,e
call('first-source-repro-all144',[e,'run','--no-prepare','--allow-local-heavy','--full-gate','--jobs','1','--lean-threads','1','--memory-budget','2GiB','--local-pool-cpu','4','--local-pool-mib','24576','--','/usr/bin/python3','-B',t/'reproduce_first_light_project.py'],t/'packed-qa')
