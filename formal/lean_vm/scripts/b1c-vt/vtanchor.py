# Library: the positions and values in verify_tables' body (vt_ir.txt from dump.py, or $VT_IR) that the generators past
# its table sumcheck read, found from the body rather than fixed: the `eq_prefix_chain` call filling `zc_peq` (`EQP`,
# its first argument `PEQ`, its last `GZN`), the last table sumcheck record's loads before it (its cursor `CUR`, at the
# guest's `ROUND_CURSOR`, and claim `CLAIM`, at `ROUND_CLAIM`, from `Data/Consts.lean`), the forms' window from the call to
# the final claim's check (`WLO`, `WHI`).
import os, re
HERE = os.path.dirname(os.path.abspath(__file__))
IRF = os.environ.get('VT_IR', os.path.join(HERE, 'vt_ir.txt'))


def _ir():
    ir = {}
    for line in open(IRF).read().splitlines():
        k, _, s = line.partition(': ')
        if k == 'params':
            continue
        ir[int(k)] = s.strip().removesuffix(' ::')
    return ir


def _const(name):
    consts = open(os.path.join(HERE, '..', '..', 'LeanVM', 'Guest', 'Data', 'Consts.lean')).read()
    return int(re.search(rf'^def const_{name} : Nat := (\d+)$', consts, re.M).group(1))


def anchors():
    ir = _ir()
    slots = _const('ROUND_SLOTS')
    eqp = [p for p, s in ir.items() if re.match(r'\.call fn_idx% «eq_prefix_chain(_rev)?» \[\.n (\d+),', s)]
    assert len(eqp) == 1, eqp
    eqp = eqp[0]
    peq = int(re.match(r'\.call fn_idx% «eq_prefix_chain(_rev)?» \[\.n (\d+),', ir[eqp]).group(2))
    gzn = int(re.findall(r'\.n (\d+)', ir[eqp])[-1])
    # the record's loads at offsets 0 .. 6, the last ones before the call
    rec = {}
    for p in range(eqp - 1, eqp - 40, -1):
        m = re.match(r'\.atom \(\.load \(\.n (\d+)\) \(\.n (\d+)\) (\d+)\)$', ir[p])
        if m and int(m.group(3)) < slots and int(m.group(3)) not in rec:
            rec[int(m.group(3))] = (int(m.group(1)), int(m.group(2)))
        if len(rec) == slots:
            break
    assert len(rec) == slots and len({r[1] for r in rec.values()}) == 1, rec
    cur, claim = rec[_const('ROUND_CURSOR')][0], rec[_const('ROUND_CLAIM')][0]
    whi = [p for p, s in ir.items() if p > eqp and re.match(r'\.atom \(\.assertEq \(\.n \d+\) \(\.n %d\)\)$' % claim, s)]
    assert len(whi) == 1, whi
    return dict(EQP=eqp, PEQ=peq, GZN=gzn, CUR=cur, CLAIM=claim, WLO=eqp + 1, WHI=whi[0])


A = anchors()
EQP, PEQ, GZN, CUR, CLAIM, WLO, WHI = A['EQP'], A['PEQ'], A['GZN'], A['CUR'], A['CLAIM'], A['WLO'], A['WHI']


def totals():
    """`bus_table_total[s] = acc + gkr_leaves[g^s]`, side by side: the add's value and position."""
    from vtconst import P
    ir = _ir()
    out = []
    for s in range(3):
        ps = [p for p, x in ir.items() if re.match(r'\.atom \(\.load \(\.n \d+\) \(\.n %d\) %d\)$' % (P['gkr_leaves'], s), x)]
        assert len(ps) == 1, (s, ps)
        leaf = int(re.match(r'\.atom \(\.load \(\.n (\d+)\)', ir[ps[0]]).group(1))
        for p in range(ps[0] + 1, ps[0] + 8):
            m = re.match(r'\.atom \(\.add \(\.n (\d+)\) \(\.n \d+\) \(\.n %d\)\)$' % leaf, ir[p])
            if m:
                out.append((int(m.group(1)), p))
                break
        else:
            raise KeyError(s)
    return out
