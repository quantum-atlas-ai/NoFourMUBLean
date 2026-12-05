"""Use the separately checked cubic interval and column-sliced mixed matrix on the same physical chart."""

from pathlib import Path
from time import sleep

from assemble_actual_sc175_upper_join import put
from continue_proofs_dec03 import build, t
from replay_remaining_group00_continuations import FROM, TO, PILOT, local_closure, replace_once


prefix = 'MUB6Joint.PilotBox.'
analytic = 'SlicedCertifiedBallJets2346'
matched = 'SlicedCertifiedMatched2346'
actual = 'SlicedCertifiedActual2346'


def stage():
    jet = (FROM/PILOT/'FactoredCertifiedBallJets2346.lean').read_text()
    jet = jet.replace('FactoredCertifiedBallJets2346',analytic)
    jet = jet.replace('FrobeniusCubicBinding2346','CubicBinding2346')
    jet = jet.replace('FactoredMixedBinding2346','SplitMixedBinding2346')
    proof = '''    refine (CubicBinding2346.jet_bound H inside d).trans ?_
    exact mul_le_mul_of_nonneg_left (power_le_one d hd 3) (by norm_num : (0:ℝ) ≤ 6490425/16384)
'''
    exact = '''    refine (CubicBinding2346.jet_bound H inside d).trans ?_
    have cmp : ((12968427 / 32768) + (1 / 16384) : ℝ) ≤ 6490425 / 16384 := by norm_num
    exact (mul_le_mul_of_nonneg_right cmp (pow_nonneg (norm_nonneg d) 3)).trans
      (mul_le_mul_of_nonneg_left (power_le_one d hd 3) (by norm_num : (0:ℝ) ≤ 6490425/16384))
'''
    put(FROM/PILOT/(analytic+'.lean'),replace_once(jet,proof,exact).encode())

    body = (TO/PILOT/'FactoredCertifiedActual2346.lean').read_text()
    body = body.replace('FactoredCertifiedActual2346',actual)
    body = body.replace('FactoredCertifiedBallJets2346',analytic)
    put(TO/PILOT/(actual+'.lean'),body.encode())

    body = (TO/PILOT/'FactoredCertifiedMatched2346.lean').read_text()
    body = body.replace('FactoredCertifiedMatched2346',matched)
    body = body.replace('FactoredCertifiedActual2346',actual)
    put(TO/PILOT/(matched+'.lean'),body.encode())


def ready(key):
    mark,log=(t/(key+suffix) for suffix in ('.exit','.log'))
    return (mark.is_file() and log.is_file() and mark.stat().st_mtime_ns >= log.stat().st_mtime_ns
            and mark.read_text().strip()=='0')


def run():
    stage()
    required=['group00-2346-real-cubic-predictor-interval-kernel',
              'group00-2346-split-exact-mixed-physical-binding']
    while not all(ready(key) for key in required):
        sleep(30)
    build('group00-2346-sliced-original-physical-jets',FROM,[prefix+analytic],6)
    local_closure([prefix+analytic])
    reached=local_closure([prefix+matched],match_existing=False)
    assert prefix+analytic in reached
    build('group00-2346-sliced-continuation-and-original-atlas',TO,[prefix+matched],6)


if __name__ == '__main__':
    run()
