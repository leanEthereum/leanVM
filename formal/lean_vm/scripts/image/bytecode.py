"""The bytecode's image (`LeanVM/Guest/Image/Code.lean`): a record per instruction of `Statement/Data/Bytecode*.lean`'s
blocks, in program order.

`blocks()` gives each block's instructions' records, the pc of each record its first field.
"""
import glob
import os
import re

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, '..', '..', '..', 'Statement', 'Data')
KIND = {'xor': 0, 'mul': 1, 'set': 2, 'deref': 3, 'jump': 4, 'keccak': 5}
MODE = {'.cell': 0, '.pc': 1, '.fp': 2}
CELLS = {'.one': 0, '.two': 1, '.all': 2}
BLOCK = re.compile(r'^def (f\d+c\d+) : List OffsetInstruction := \[(.*?)\]$', re.M | re.S)


def fits(x, w):
    assert 0 <= x < 1 << w, (x, w)
    return x


def record(pc, ins):
    """Instruction `ins`'s record at `pc`, from its text (`.set 429 9468097514626110246 0`)."""
    p = ins.split()
    k = p[0][1:]
    r = fits(pc, 20) | KIND[k] << 20
    offs = [int(x) for x in p[1:9 if k == 'keccak' else 2 if k == 'set' else 4]]
    for i, o in enumerate(offs):
        r |= fits(o, 24) << (23 + 24 * i)
    if k == 'set':
        r |= fits(int(p[2]), 64) << 47 | fits(int(p[3]), 64) << 111
    elif k == 'deref':
        r |= MODE[p[4]] << 95
    elif k == 'keccak':
        r |= (p[9] == 'true') << 215 | (p[10] == 'true') << 216 | CELLS[p[11]] << 217
    return r


def blocks():
    """Each block's records, in program order."""
    text = {}
    for path in sorted(glob.glob(os.path.join(DATA, 'Bytecode[0-9]*.lean'))):
        for m in BLOCK.finditer(open(path, encoding='utf-8').read()):
            text[m.group(1)] = [s.strip() for s in m.group(2).split(',') if s.strip()]
    top = open(os.path.join(DATA, 'Bytecode.lean'), encoding='utf-8').read()
    out, pc = [], 0
    for b in re.findall(r'f\d+c\d+', top[top.index('def blocks'):]):
        out.append([record(pc + i, ins) for i, ins in enumerate(text[b])])
        pc += len(text[b])
    return out
