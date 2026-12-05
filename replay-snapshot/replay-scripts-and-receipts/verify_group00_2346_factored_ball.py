"""Carry the factored physical jets into the original 2346 matched chart."""

import time

from continue_proofs_dec03 import build, t
from replay_remaining_group00_continuations import FROM, TO, PILOT, local_closure
from stage_remaining_group00_ball_jets import install

NS = "MUB6Joint.PilotBox."


def transformed(root, source, replacements):
    file = root/PILOT/(source+".lean")
    text = file.read_text()
    for before, after in replacements:
        assert before in text, (file,before)
        text = text.replace(before,after)
    old = replacements[0][0]
    new = replacements[0][1]
    assert old == source
    install(file.with_name(new+".lean"),text)


def prepare():
    transformed(FROM,"FrobeniusCertifiedBallJets2346", (
        ("FrobeniusCertifiedBallJets2346","FactoredCertifiedBallJets2346"),
        ("FrobeniusMixedBinding2346","FactoredMixedBinding2346"),
        ("FrobeniusQuarticBinding2346","FactoredQuarticBinding2346"),
    ))
    transformed(TO,"FrobeniusCertifiedActual2346", (
        ("FrobeniusCertifiedActual2346","FactoredCertifiedActual2346"),
        ("FrobeniusCertifiedBallJets2346","FactoredCertifiedBallJets2346"),
    ))
    transformed(TO,"FrobeniusCertifiedMatched2346", (
        ("FrobeniusCertifiedMatched2346","FactoredCertifiedMatched2346"),
        ("FrobeniusCertifiedActual2346","FactoredCertifiedActual2346"),
    ))


def wait(key):
    result, log = (t/(key+suffix) for suffix in (".exit",".log"))
    while not (result.is_file() and log.is_file() and result.stat().st_mtime_ns >= log.stat().st_mtime_ns):
        time.sleep(30)
    return int(result.read_text().strip())


if __name__=="__main__":
    prepare()
    if wait("group00-original-2346-factored-mixed-binding-kernel") != 0:
        raise RuntimeError("The factored mixed matrix binding still needs verification.")
    analytic = NS+"FactoredCertifiedBallJets2346"
    build("group00-original-2346-factored-jet-bounds-kernel",FROM,[analytic],6)
    local_closure([analytic])
    matched = NS+"FactoredCertifiedMatched2346"
    assert analytic in local_closure([matched],match_existing=False)
    build("group00-original-2346-factored-ball-and-atlas-kernel",TO,[matched],6)
