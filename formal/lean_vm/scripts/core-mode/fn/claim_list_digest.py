"""`claim_list_digest`'s rules: its count by its tree's shape (`scripts/count`, `Budget/MvCount.lean`)."""

import fnrules as _fr

# the claims' cells written, `[0, n)` (`n_g = g^n`), as `claim_list_chain`'s
CONTRACTS = {'claim_list_digest': _fr.rule('claim_list_chain').sig(range(4), None, [4, 5],
                                                                   postR=_fr.rule('claim_list_chain')._claims(2, '(.ex (.fr 3) 0)'))}

# ---- its counts (`scripts/count`)

# counted by its tree's shape in the `V` family; its frame weight in `MvCountData`: module, order
COUNT_SHAPE = {'claim_list_digest': 'V'}
COUNT_OM = {'claim_list_digest': ('MvCountData', 2)}

# its tails, continuing a frame's state (`fresh = 0`) and the whole hash (`fresh = 1`)
_TAILS = ['claim_list_tail__L0', 'claim_list_tail__L1']


# `claim_list_chain`'s loops in the order `_lp` gives them, by their numbers (the core IR's order: the groups' after the
# first, the big frames', the groups' after the big ones)
LOOPS = (1, 2, 0)


def _lp():
    """Its loops: per `CLAIM_BIG` claims after the first, per `CLAIM_GROUP` after the big ones, per `CLAIM_GROUP`
    after the first."""
    import vscount
    return [vscount.L('claim_list_chain_loop%d' % i) for i in LOOPS]


def _cl(C, k):
    """Its frame's weight and `claim_list_chain`'s, `list_split`'s, its loops' per iteration, its tails'."""
    import vscount
    om = C.om[k]
    return (om[vscount.L('claim_list_digest')], om[vscount.L('claim_list_chain')], C.stat(k, 'list_split'),
            [C.loop(k, n) for n in _lp()], [C.stat(k, n) for n in _TAILS])


def ch_w(C, k, n):
    """`claim_list_chain`'s instructions on `n = 136·bigs + 17·groups + rest` claims: its frame (the first frame
    within it), the loops' iterations after it and the tail."""
    import fnrules
    big, group = fnrules.guest_const('CLAIM_BIG'), fnrules.guest_const('CLAIM_GROUP')
    _, oc, _, lp, tl = _cl(C, k)
    a, b = n // big, n % big // group
    if a:
        return oc + (a - 1) * lp[0] + b * lp[1] + tl[0]
    if b:
        return oc + (b - 1) * lp[2] + tl[0]
    return oc + tl[1]


def cl_aff(C, k):
    """Its instructions on `n` claims (`136·bigs + 17·groups + rest`, `list_split`, `groups < 8`) within `A + S · n`:
    a loop per `17` claims at most `7` times and the larger tail in the constant, the loop per `136` claims by the
    claims."""
    import fnrules
    big, group = fnrules.guest_const('CLAIM_BIG'), fnrules.guest_const('CLAIM_GROUP')
    om, oc, ls, lp, tl = _cl(C, k)
    return om + ls + oc + (big // group - 1) * max(lp[1], lp[2]) + max(tl), -(-lp[0] // big)


def count_parts(g, OPS):
    """`MvCountData`'s tables of its callees and its affine bound."""
    import fnrules, vscount
    C, lst, opdef, opdefl = vscount.cnt(g, 'V'), vscount.lst, vscount.opdef, vscount.opdefl
    big, group = fnrules.guest_const('CLAIM_BIG'), fnrules.guest_const('CLAIM_GROUP')
    LP = _lp()
    for k in range(len(OPS)):
        om, _, ls = _cl(C, k)[:3]
        A, S = cl_aff(C, k)
        assert all(om + (0 if n == 0 else ls + ch_w(C, k, n)) <= A + S * n for n in range(0, 2 ** 17))
    return [
        dict(mod='MvCountData', key=1,
             names=['/-- The core indices of `claim_list_tail__L0` and `__L1`. -/\ndef clTJ : List ℕ := %s\n'
                    % lst(g.by[n] for n in _TAILS),
                    '/-- Their indices. -/\ndef clTNames : List FnId := %s\n' % fnrules.fn_ids(_TAILS),
                    '/-- `claim_list_digest`\'s loops, per `%d` and twice per `%d` claims. -/\ndef clLpNames : List FnId := %s\n'
                    % (big, group, fnrules.fn_ids(LP)),
                    '/-- Their core indices. -/\ndef clLpJ : List ℕ := %s\n' % lst(g.by[n] for n in LP)],
             tables=[opdefl(OPS, 'kcClT', 'The instructions of `clTNames`.', lambda k: _cl(C, k)[4]),
                     opdefl(OPS, 'kcClLpT', 'The instructions of `clLpNames` per iteration.', lambda k: _cl(C, k)[3])],
             check=['  (List.range %d).all (fun i => kvOkB op (clTJ.getD i 0) (clTNames.getD i 0) &&\n'
                    '    kvSBJ op (clTJ.getD i 0) == (kcClT op).getD i 0)' % len(_TAILS),
                    '  (List.range %d).all (fun i => kvOkK op (clLpJ.getD i 0) (clLpNames.getD i 0) &&\n'
                    '    kvSKJ op (clLpJ.getD i 0) == (kcClLpT op).getD i 0)' % len(LP)]),
        dict(mod='MvCountData', key=4,
             tables=[opdef(OPS, 'kcClA', '`claim_list_digest`\'s instructions on `n` claims within `kcClA + kcClS · n`: '
                           'the constant.', lambda k: cl_aff(C, k)[0]),
                     opdef(OPS, 'kcClS', '`claim_list_digest`\'s instructions: per claim.', lambda k: cl_aff(C, k)[1])])]


# ---- its deployed words (`scripts/count/deployed.py`, `B1.Main.mainWords`)

def deployed_value(W, name):
    """A list of `n = 136·bigs + 17·groups + rest` claims (`groups < 8`), as `B1.Main.clC`/`clS`: `clC`, its frame, a
    chain record, `list_split`'s, `claim_list_chain`'s frame, the loops' frames (a run's phantom or an untaken call's)
    and the larger tail in the constant; `clS`, per claim a chain record (`KECCAK_STATE` words), a loop iteration per
    `136` claims and the larger of the others' per `17`."""
    import fnrules
    lp = _lp()
    if name == 'cl':
        for n in _TAILS: assert n in W.g.by, n
        return max(W.SB(n) for n in _TAILS)
    if name == 'clC':
        return (W.fs(W.L('claim_list_digest')) + fnrules.guest_const('KECCAK_STATE') + W.SB('list_split')
                + W.fs(W.L('claim_list_chain')) + sum(W.fs(n) for n in lp) + W.v('cl'))
    if name == 'clS':
        big, group = fnrules.guest_const('CLAIM_BIG'), fnrules.guest_const('CLAIM_GROUP')
        return 1 + -(-W.SKt(lp[0]) // big) + max(-(-W.SKt(lp[1]) // group), -(-W.SKt(lp[2]) // group))
    return None


def deployed_parts(W):
    """`DeployedC`'s `clC_eq` and `clS_eq`."""
    return [dict(mod='DeployedC', key=0, items=[W.thm('clC_eq', 'clC B2C.fs wSB', W.v('clC'))]),
            dict(mod='DeployedC', key=3, items=[W.thm('clS_eq', 'clS B2C.fs wSK', W.v('clS'))])]

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []
