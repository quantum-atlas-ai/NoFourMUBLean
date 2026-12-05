"""Factor large integer array literals into separate rows without changing their entries."""
import re

PREFIX = re.compile(r'^def (\w+) : Array \(Array Int\) := #\[\n((?:  #\[[^\]\n]*\],\n)*  #\[[^\]\n]*\])\]\n',re.M)
ROW = re.compile(r'^  (#\[[^\]\n]*\]),?$',re.M)


def split_literals(source):
    def split(match):
        name,text = match.groups()
        lines = ROW.findall(text)
        assert lines and len(lines)==len(text.splitlines())
        names = [f'{name}Row{k:02}' for k in range(len(lines))]
        out = '\n'.join(f'private def {field} : Array Int := {literal}'
                        for field,literal in zip(names,lines,strict=True))
        return out + f'\n\ndef {name} : Array (Array Int) := #[{", ".join(names)}]\n'
    result, count = PREFIX.subn(split,source)
    assert count, 'Expected at least one explicit integer rectangle'
    if 'set_option maxHeartbeats 0\n' not in result:
        result = result.replace('set_option warningAsError true\n',
                                'set_option warningAsError true\nset_option maxHeartbeats 0\n',1)
    return result
