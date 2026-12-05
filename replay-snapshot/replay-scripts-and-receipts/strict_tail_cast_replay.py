from continue_proofs_dec03 import t, strict, build, strict_charts
p = strict / '.lake/mub6-joint/work/package'
for f in [p/'MUB6Joint/FourierTableChecks.lean',t/'strict-repaired-sources/FourierTableChecks.lean']:
    s = f.read_text()
    a = '  · exact_mod_cast c.tail'
    b = """  · simpa only [Rat.cast_sum, Rat.cast_mul, Rat.cast_abs, Rat.cast_intCast,
      Rat.cast_pow, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using
        ((Rat.cast_le (K := ℝ)).2 c.tail)"""
    assert a in s or b in s
    if a in s:
        f.write_text(s.replace(a, b))
build('strict-table-rational-consumer-v3',p,['MUB6Joint.FourierTableChecks'])
strict_charts()
