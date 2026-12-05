from continue_proofs_dec03 import t,w,e,done,call,env
import sys,time
while not done('factored-release-physics'):time.sleep(20)
if not done('sc175-double-joint-pair'):
    label=t/'check_double_joint_pair.py'
    new=(t/'check_double_joint_pair_admitted.py')
    new.write_text(label.read_text().replace("'--memory-budget','4GiB'", "'--memory-budget','10GiB'"))
    call('recover-native-double-joint-pair',[sys.executable,'-B',new,w,t,e])
