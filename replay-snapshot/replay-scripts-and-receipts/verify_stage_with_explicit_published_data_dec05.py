"""Pin the published Stage C inputs before elaborating the certificate application."""

from hashlib import sha256
from time import sleep

from continue_proofs_dec03 import build, t


root = t/'sc175-upper-shared-geometry'
source = root/'SC175Consumer/StageFromCheckedCover.lean'
key = 'sc175-stage-from-finite-index-transport'
old = '''  exact stage_from_ordered cover parOK parameters tabOK labs2OK small_labels edges_checked
    ColorCertificate.noTwoReleased nonnegative ReplayWindows.SourceOperator.source_op le_rfl le_rfl le_rfl le_rfl le_rfl
'''
new = '''  exact stage_from_ordered
    (tb := tab) (c := cfg) (pq := pq) (t := t2cfg) (tq := tq2)
    (L1 := L1) (L2 := L2) (L3 := L3) (L4 := L4) (L5 := L5)
    (rH := tq2.rHbar) (n := tq2.nbar) (r := pq.rbar) (rF := pq.rFbar)
    (labs := labs2) (oR := oR2) (uR := uR2) (K := pq.Kbar)
    cover parOK parameters tabOK labs2OK small_labels edges_checked ColorCertificate.noTwoReleased
    nonnegative ReplayWindows.SourceOperator.source_op le_rfl le_rfl le_rfl le_rfl le_rfl
'''


def run():
    text = source.read_text()
    assert text.count(old) == 1
    staged = t/'StageFromCheckedCover.explicit-data.lean'
    staged.write_text(text.replace(old, new))
    print('Prepared explicit published input application.', sha256(staged.read_bytes()).hexdigest(), flush=True)
    log = t/(key+'.log')
    receipt = log.with_suffix('.exit')
    while not (receipt.is_file() and receipt.stat().st_mtime_ns >= log.stat().st_mtime_ns):
        sleep(20)
    if receipt.read_text().strip() == '0':
        return
    last = log.read_text()
    assert 'Building SC175Consumer.StageFromCheckedCover' in last and 'excessive memory consumption' in last
    assert source.read_text() == text
    source.write_bytes(staged.read_bytes())
    build(key, root, ['SC175Consumer.StageFromCheckedCover'], 8)


if __name__ == '__main__':
    run()
