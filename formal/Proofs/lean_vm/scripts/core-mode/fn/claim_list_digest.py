"""`claim_list_digest`'s rules: its count by its tree's shape (`scripts/count`, `Budget/MvCount.lean`). The guest
specializes it on an entry's cells, `claim_list_digest__L{cells}`: its contracts and its counts are a function of
`cells`, and the counts `main` reads bound every size."""

import fnrules as _fr

_C = _fr.rule('claim_list_chain')
spec, SIZES = _C.spec, _C.SIZES

# the entries' cells written, `[0, n)` (`n_g = g^n`), as `claim_list_chain`'s
CONTRACTS = {spec('claim_list_digest', cc): _C.sig(range(4), None, [4, 5], postR=_C._claims(2, '(.ex (.fr 3) 0)', cc))
             for cc in SIZES}

# ---- its counts (`scripts/count`)

# counted by its tree's shape in the `V` family; its frame weight in `MvCountData`: module, order
COUNT_SHAPE = {spec('claim_list_digest', cc): 'V' for cc in SIZES}
COUNT_OM = {spec('claim_list_digest', cc): ('MvCountData', 2 + 2 * i) for i, cc in enumerate(SIZES)}


# `claim_list_chain`'s loops in the order `_lp` gives them, by their numbers (the core IR's order: the big frames', the
# groups')
LOOPS = (0, 1)


def _lp(cc):
    """Its loops at `cc` cells an entry: per `CLAIM_BIG` entries, per `CLAIM_GROUP` after the big ones."""
    import vscount
    return [vscount.L(spec('claim_list_chain', cc) + '_loop%d' % i) for i in LOOPS]


def _cl(C, k, cc):
    """At `cc` cells an entry: its frame's weight and `claim_list_chain`'s, `list_split`'s, its loops' per iteration,
    its tail's."""
    import vscount
    om = C.om[k]
    return (om[vscount.L(spec('claim_list_digest', cc))], om[vscount.L(spec('claim_list_chain', cc))],
            C.stat(k, 'list_split'), [C.loop(k, n) for n in _lp(cc)], C.stat(k, spec('claim_list_tail', cc)))


def ch_w(C, k, n, cc):
    """`claim_list_chain`'s instructions on `n = 136·bigs + 17·groups + rest` entries of `cc` cells: its frame, the
    loops' iterations and the tail."""
    big, group = _fr.guest_const('CLAIM_BIG'), _fr.guest_const('CLAIM_GROUP')
    _, oc, _, lp, tl = _cl(C, k, cc)
    a, b = n // big, n % big // group
    return oc + a * lp[0] + b * lp[1] + tl


def cl_aff(C, k, cc=None):
    """Its instructions on `n` entries (`136·bigs + 17·groups + rest`, `list_split`, `groups < 8`) within `A + S · n`:
    the loop per `17` entries at most `7` times and the tail in the constant, the loop per `136` entries by the
    entries. At `cc` cells an entry, or, without a size, at every size (`Budget.kcClA`, `kcClS`: the largest)."""
    if cc is None:
        return tuple(max(x) for x in zip(*(cl_aff(C, k, c) for c in SIZES)))
    big, group = _fr.guest_const('CLAIM_BIG'), _fr.guest_const('CLAIM_GROUP')
    om, oc, ls, lp, tl = _cl(C, k, cc)
    return om + ls + oc + (big // group - 1) * lp[1] + tl, -(-lp[0] // big)


def count_parts(g, OPS):
    """`MvCountData`'s tables of its callees, each a list by entry size (`SIZES`' order), and its affine bound."""
    import vscount
    C, lst, opdef, opdefl = vscount.cnt(g, 'V'), vscount.lst, vscount.opdef, vscount.opdefl
    big, group = _fr.guest_const('CLAIM_BIG'), _fr.guest_const('CLAIM_GROUP')
    tails = [spec('claim_list_tail', cc) for cc in SIZES]
    LP = [n for cc in SIZES for n in _lp(cc)]
    om = vscount.om_names('MvCountData')
    for k in range(len(OPS)):
        A, S = cl_aff(C, k)
        for cc in SIZES:
            o, _, ls = _cl(C, k, cc)[:3]
            assert all(o + (0 if n == 0 else ls + ch_w(C, k, n, cc)) <= A + S * n for n in range(0, 2 ** 17))
    return [
        dict(mod='MvCountData', key=1,
             names=['/-- The core indices of `claim_list_tail`, by entry size. -/\ndef clTJ : List ℕ := %s\n'
                    % lst(g.by[n] for n in tails),
                    '/-- Their indices. -/\ndef clTNames : List FnId := %s\n' % _fr.fn_ids(tails),
                    '/-- `claim_list_chain`\'s loops, per `%d` and per `%d` entries, by entry size. -/\n'
                    'def clLpNames : List FnId := %s\n' % (big, group, _fr.fn_ids(LP)),
                    '/-- Their core indices. -/\ndef clLpJ : List ℕ := %s\n' % lst(g.by[n] for n in LP),
                    '/-- Where `mvOmNames` holds `claim_list_digest`, by entry size. -/\ndef clOmAt : List ℕ := %s\n'
                    % lst(om.index(spec('claim_list_digest', cc)) for cc in SIZES),
                    '/-- Where `mvOmNames` holds `claim_list_chain`, by entry size. -/\ndef chOmAt : List ℕ := %s\n'
                    % lst(om.index(spec('claim_list_chain', cc)) for cc in SIZES)],
             tables=[opdefl(OPS, 'kcClT', 'The instructions of `clTNames`.',
                            lambda k: [_cl(C, k, cc)[4] for cc in SIZES]),
                     opdefl(OPS, 'kcClLpT', 'The instructions of `clLpNames` per iteration.',
                            lambda k: [x for cc in SIZES for x in _cl(C, k, cc)[3]])],
             check=['  (List.range %d).all (fun i => kvOkB op (clTJ.getD i 0) (clTNames.getD i 0) &&\n'
                    '    kvSBJ op (clTJ.getD i 0) == (kcClT op).getD i 0)' % len(tails),
                    '  (List.range %d).all (fun i => kvOkK op (clLpJ.getD i 0) (clLpNames.getD i 0) &&\n'
                    '    kvSKJ op (clLpJ.getD i 0) == (kcClLpT op).getD i 0)' % len(LP)]),
        dict(mod='MvCountData', key=4,
             tables=[opdef(OPS, 'kcClA', '`claim_list_digest`\'s instructions on `n` entries within `kcClA + kcClS · n`, '
                           'at every entry size: the constant.', lambda k: cl_aff(C, k)[0]),
                     opdef(OPS, 'kcClS', '`claim_list_digest`\'s instructions: per entry.', lambda k: cl_aff(C, k)[1])])]


# ---- its deployed words (`scripts/count/deployed.py`, `B1.Main.mainWords`)

def _words(W, cc):
    """A list of `n = 136·bigs + 17·groups + rest` entries of `cc` cells (`groups < 8`), as `B1.Main.clCOf`/`clSOf`:
    the constant, its frame, a chain record, `list_split`'s, `claim_list_chain`'s frame, the loops' frames (a run's
    phantom or an untaken call's) and the tail; per entry, a chain record (`KECCAK_STATE` words), a loop iteration
    per `136` entries and the groups' per `17`."""
    big, group = _fr.guest_const('CLAIM_BIG'), _fr.guest_const('CLAIM_GROUP')
    lp = _lp(cc)
    tail = spec('claim_list_tail', cc)
    assert tail in W.g.by, tail
    return (W.fs(W.L(spec('claim_list_digest', cc))) + _fr.guest_const('KECCAK_STATE') + W.SB('list_split')
            + W.fs(W.L(spec('claim_list_chain', cc))) + sum(W.fs(n) for n in lp) + W.SB(tail),
            1 + -(-W.SKt(lp[0]) // big) + -(-W.SKt(lp[1]) // group))


def deployed_value(W, name):
    """`B1.Main.clC` and `clS`: a list's constant words and its words per entry, at every entry size (the
    largest)."""
    if name == 'clC':
        return max(_words(W, cc)[0] for cc in SIZES)
    if name == 'clS':
        return max(_words(W, cc)[1] for cc in SIZES)
    return None


def deployed_parts(W):
    """`DeployedC`'s `clC_eq` and `clS_eq`."""
    return [dict(mod='DeployedC', key=0, items=[W.thm('clC_eq', 'clC Deployed.fs wSB', W.v('clC'))]),
            dict(mod='DeployedC', key=3, items=[W.thm('clS_eq', 'clS Deployed.fs wSK', W.v('clS'))])]

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []
