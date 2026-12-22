"""`child_claim_list_digest`'s rules: its count by its walks' shapes (`scripts/count`, `Budget/CcCount.lean`). The guest
specializes it on an entry's cells, `child_claim_list_digest__L{cells}`: its contracts and its counts are a function of
`cells`, and the counts `main` reads bound every size."""

import fnrules as _fr
from sigseed import cell, num, ex, run, sig

_C = _fr.rule('claim_list_chain')
spec, SIZES = _C.spec, _C.SIZES


def _contract(cc):
    """The table read, below `limit` (its cell `5`), `cc` cells an entry."""
    own = [run(cell(0, [(2, 1)]), num(0), ex(5), cc, d) for d in range(cc)]
    return sig(range(7), None, [7, 8], preR=own, postR=own)


CONTRACTS = {spec('child_claim_list_digest', cc): _contract(cc) for cc in SIZES}

# ---- its counts (`scripts/count`)

# counted by its tree's shape in the `V` family
COUNT_SHAPE = {spec('child_claim_list_digest', cc): 'V' for cc in SIZES}
# its frame weight's and its walks' places in `VsCountData`'s order: the first size's where they were, the other
# sizes' after the children's loops' (`main`'s rule file's, at `2` and `5`)
_OM = {'child_claim_list_digest': 1, 'child_claim_list_any': 3, 'child_claim_list_mono': 4}


def om(f):
    """`COUNT_OM` of `f`, one of `_OM`: its specializations' places in `VsCountData`."""
    return {spec(f, cc): ('VsCountData', _OM[f] if i == 0 else 3 + 3 * i + sorted(_OM, key=_OM.get).index(f))
            for i, cc in enumerate(SIZES)}


COUNT_OM = om('child_claim_list_digest')


# each walk's loops in the order `_lists` gives them, by their numbers (the core IR's order, `claim_list_digest`'s)
_LOOPS = (0, 1)
_GROUP = _fr.guest_const('CLAIM_GROUP')


def _lists(cc):
    """At `cc` cells an entry, its walks' loops (`child_claim_list_any`'s and `child_claim_list_mono`'s, each per
    `CLAIM_BIG` entries, per `CLAIM_GROUP` after the big ones), and their last digests by the entries left,
    `child_claim_list_last__L{k}_L{cc}` and `child_claim_list_mono_last__L{k}_L{cc}` at `k`."""
    import vscount
    L = vscount.L
    lp = ([L(spec('child_claim_list_any', cc) + '_loop%d' % i) for i in _LOOPS]
          + [L(spec('child_claim_list_mono', cc) + '_loop%d' % i) for i in _LOOPS])
    return (lp, [spec('child_claim_list_last', cc, k) for k in range(_GROUP)],
            [spec('child_claim_list_mono_last', cc, k) for k in range(_GROUP)])


def cc_aff(C, k, cc=None):
    """At the opcode index `k`: the children's claim lists' digests' constant and per-entry slope on either walk, the
    larger of `child_claim_list_any`'s and `child_claim_list_mono`'s (`B1.Main.ccHonest`): the loop per `136` entries
    by the entries, a loop per `17` at most `7` times and the last digest in the constant. At `cc` cells an entry, or,
    without a size, at every size (`Budget.ccA`, `Budget.ccS`: the largest)."""
    if cc is None:
        return tuple(max(x) for x in zip(*(cc_aff(C, k, c) for c in SIZES)))
    import vscount
    L = vscount.L
    big, group = _fr.guest_const('CLAIM_BIG'), _fr.guest_const('CLAIM_GROUP')
    lp, ccl, ccm = _lists(cc)
    om = C.om[k]
    ccA = (om[L(spec('child_claim_list_digest', cc))] + C.stat(k, 'list_split')
           + max(om[L(spec('child_claim_list_any', cc))], om[L(spec('child_claim_list_mono', cc))])
           + (big // group - 1) * max(C.loop(k, lp[1]), C.loop(k, lp[3]))
           + max(max(C.stat(k, n) for n in ccl), max(C.stat(k, n) for n in ccm)))
    return ccA, -(-max(C.loop(k, lp[0]), C.loop(k, lp[2])) // big)


def count_parts(g, OPS):
    """`VsCountData`'s tables of its callees, each a list by entry size (`SIZES`' order)."""
    import vscount
    C, lst, opdef, opdefl = vscount.cnt(g, 'V'), vscount.lst, vscount.opdef, vscount.opdefl
    big, group = _fr.guest_const('CLAIM_BIG'), _fr.guest_const('CLAIM_GROUP')
    lists = [_lists(cc) for cc in SIZES]
    lp = [n for l in lists for n in l[0]]
    ccl = [n for l in lists for n in l[1]]
    ccm = [n for l in lists for n in l[2]]
    om = vscount.om_names('VsCountData')
    at = lambda f: lst(om.index(spec(f, cc)) for cc in SIZES)
    return [
        dict(mod='VsCountData', key=1,
             names=['/-- The core indices of `child_claim_list_last__L{k}_L{cells}`, by entry size, at `k`. -/\n'
                    'def cclJ : List ℕ := %s\n' % lst(g.by[n] for n in ccl),
                    '/-- Their indices. -/\ndef cclNames : List FnId := %s\n' % _fr.fn_ids(ccl),
                    '/-- The core indices of `child_claim_list_mono_last__L{k}_L{cells}`, by entry size, at `k`. -/\n'
                    'def ccmJ : List ℕ := %s\n' % lst(g.by[n] for n in ccm),
                    '/-- Their indices. -/\ndef ccmNames : List FnId := %s\n' % _fr.fn_ids(ccm),
                    '/-- The core index of `list_split`. -/\ndef lsJ : ℕ := %d\n' % g.by['list_split'],
                    '/-- The children\'s claim lists\' loops, by entry size: `child_claim_list_any`\'s per `%d` and per '
                    '`%d` entries, `child_claim_list_mono`\'s. -/\ndef ccLpNames : List FnId := %s\n'
                    % (big, group, _fr.fn_ids(lp)),
                    '/-- Their core indices. -/\ndef ccLpJ : List ℕ := %s\n' % lst(g.by[n] for n in lp),
                    '/-- Where `omNames` holds `child_claim_list_digest`, by entry size. -/\ndef ccOmAt : List ℕ := %s\n'
                    % at('child_claim_list_digest'),
                    '/-- Where `omNames` holds `child_claim_list_any`, by entry size. -/\ndef anyOmAt : List ℕ := %s\n'
                    % at('child_claim_list_any'),
                    '/-- Where `omNames` holds `child_claim_list_mono`, by entry size. -/\ndef monoOmAt : List ℕ := %s\n'
                    % at('child_claim_list_mono')],
             tables=[opdefl(OPS, 'kcCclT', 'The instructions of `cclNames`.', lambda k: [C.stat(k, n) for n in ccl]),
                     opdefl(OPS, 'kcCcmT', 'The instructions of `ccmNames`.', lambda k: [C.stat(k, n) for n in ccm]),
                     opdef(OPS, 'kcLs', '`list_split`\'s instructions.', lambda k: C.stat(k, 'list_split')),
                     opdefl(OPS, 'kcCcLpT', 'The instructions of `ccLpNames` per iteration.',
                            lambda k: [C.loop(k, n) for n in lp])],
             check=['  (List.range %d).all (fun k => kvOkB op (cclJ.getD k 0) (cclNames.getD k 0) &&\n'
                    '    kvSBJ op (cclJ.getD k 0) == (kcCclT op).getD k 0)' % len(ccl),
                    '  (List.range %d).all (fun k => kvOkB op (ccmJ.getD k 0) (ccmNames.getD k 0) &&\n'
                    '    kvSBJ op (ccmJ.getD k 0) == (kcCcmT op).getD k 0)' % len(ccm),
                    '  kvOkB op lsJ %s && kvSBJ op lsJ == kcLs op' % _fr.fn_ids(['list_split'])[1:-1],
                    '  (List.range %d).all (fun i => kvOkK op (ccLpJ.getD i 0) (ccLpNames.getD i 0) &&\n'
                    '    kvSKJ op (ccLpJ.getD i 0) == (kcCcLpT op).getD i 0)' % len(lp)])]


# ---- its deployed words (`scripts/count/deployed.py`, `B1.Main.mainWords`)

def _words(W, cc):
    """A child's list of entries of `cc` cells (`B1.Main.ccCOf`, `ccSOf`), on either walk (the honest prover takes the
    gap walk when the list's slots increase): the constant, the larger walk's frame, its chain's first record
    (`MONO_REC` words at most), the larger loops' frames twice and the last digests' frames; per entry, a record and
    the larger loops' frames per `136` and per `17` entries."""
    L, fs = W.L, W.fs
    big, group = _fr.guest_const('CLAIM_BIG'), _fr.guest_const('CLAIM_GROUP')
    lp, ccl, ccm = _lists(cc)
    for n in ccl + ccm: assert n in W.g.by, n
    return (fs(L(spec('child_claim_list_digest', cc))) + _fr.guest_const('MONO_REC') + W.SB('list_split')
            + max(fs(L(spec('child_claim_list_any', cc))), fs(L(spec('child_claim_list_mono', cc))))
            + sum(2 * max(fs(lp[i]), fs(lp[i + 2])) for i in range(2))
            + max(sum(fs(n) for n in ccl), sum(fs(n) for n in ccm)),
            1 + -(-max(fs(lp[0]), fs(lp[2])) // big) + -(-max(fs(lp[1]), fs(lp[3])) // group))


def deployed_value(W, name):
    """`B1.Main.ccC` and `ccS`: a child's list's constant words and its words per entry, at every entry size (the
    largest)."""
    if name == 'ccC':
        return max(_words(W, cc)[0] for cc in SIZES)
    if name == 'ccS':
        return max(_words(W, cc)[1] for cc in SIZES)
    return None


def deployed_parts(W):
    """`DeployedC`'s `ccC_eq`."""
    return [dict(mod='DeployedC', key=1, items=[W.thm('ccC_eq', 'ccC B2C.fs wSB', W.v('ccC'))])]

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []
