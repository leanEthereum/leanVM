"""`child_claim_list_digest`'s rules: its count by its walks' shapes (`scripts/count`, `CompletenessBounds/L5Count.lean`)."""

from sigseed import cell, num, ex, run, sig
from fnrules import guest_const as _gc

# the table read, below `limit` (its cell `5`), `CLAIM_CELLS` cells a claim
_OWN = [run(cell(0, [(2, 1)]), num(0), ex(5), _gc('CLAIM_CELLS'), d) for d in range(_gc('CLAIM_CELLS'))]
CONTRACTS = {'child_claim_list_digest': sig(range(7), None, [7, 8], preR=_OWN, postR=_OWN)}

# ---- its counts (`scripts/count`)

# counted by its tree's shape in the `V` family; its frame weight in `VsCountData`: module, order
COUNT_SHAPE = {'child_claim_list_digest': 'V'}
COUNT_OM = {'child_claim_list_digest': ('VsCountData', 1)}


# each walk's loops in the order `_lists` gives them, by their numbers (the core IR's order, `claim_list_digest`'s)
_LOOPS = (0, 1)


def _lists():
    """Its walks' loops (`child_claim_list_any`'s and `child_claim_list_mono`'s, each per `CLAIM_BIG` claims, per
    `CLAIM_GROUP` after the big ones), and their last digests by the claims left, `child_claim_list_last__L{k}` at
    `k`."""
    import fnrules, vscount
    L, group = vscount.L, fnrules.guest_const('CLAIM_GROUP')
    lp = ([L('child_claim_list_any_loop%d' % i) for i in _LOOPS]
          + [L('child_claim_list_mono_loop%d' % i) for i in _LOOPS])
    return (lp, ['child_claim_list_last__L%d' % k for k in range(group)],
            ['child_claim_list_mono_last__L%d' % k for k in range(group)])


def cc_aff(C, k):
    """At the opcode index `k`: `Budget.ccA` and `Budget.ccS`, the children's claim lists' digests' constant and
    per-claim slope on either walk, the larger of `child_claim_list_any`'s and `child_claim_list_mono`'s
    (`Functions.Main.ccHonest`): the loop per `136` claims by the claims, a loop per `17` at most `7` times and the last
    digest in the constant."""
    import fnrules, vscount
    L = vscount.L
    big, group = fnrules.guest_const('CLAIM_BIG'), fnrules.guest_const('CLAIM_GROUP')
    lp, ccl, ccm = _lists()
    om = C.om[k]
    ccA = (om[L('child_claim_list_digest')] + C.stat(k, 'list_split')
           + max(om[L('child_claim_list_any')], om[L('child_claim_list_mono')])
           + (big // group - 1) * max(C.loop(k, lp[1]), C.loop(k, lp[3]))
           + max(max(C.stat(k, n) for n in ccl), max(C.stat(k, n) for n in ccm)))
    return ccA, -(-max(C.loop(k, lp[0]), C.loop(k, lp[2])) // big)


def count_parts(g, OPS):
    """`VsCountData`'s tables of its callees."""
    import fnrules, vscount
    C, lst, opdef, opdefl = vscount.cnt(g, 'V'), vscount.lst, vscount.opdef, vscount.opdefl
    big, group = fnrules.guest_const('CLAIM_BIG'), fnrules.guest_const('CLAIM_GROUP')
    lp, ccl, ccm = _lists()
    return [
        dict(mod='VsCountData', key=1,
             names=['/-- The core indices of `child_claim_list_last__L{k}` at `k`. -/\ndef cclJ : List ℕ := %s\n'
                    % lst(g.by[n] for n in ccl),
                    '/-- The core indices of `child_claim_list_mono_last__L{k}` at `k`. -/\ndef ccmJ : List ℕ := %s\n'
                    % lst(g.by[n] for n in ccm),
                    '/-- The core index of `list_split`. -/\ndef lsJ : ℕ := %d\n' % g.by['list_split'],
                    '/-- The children\'s claim lists\' loops: `child_claim_list_any`\'s per `%d` and per `%d` claims, '
                    '`child_claim_list_mono`\'s. -/\ndef ccLpNames : List FnId := %s\n'
                    % (big, group, fnrules.fn_ids(lp)),
                    '/-- Their core indices. -/\ndef ccLpJ : List ℕ := %s\n' % lst(g.by[n] for n in lp)],
             tables=[opdefl(OPS, 'kcCclT', '`child_claim_list_last__L{k}`\'s instructions, at `k`.',
                            lambda k: [C.stat(k, n) for n in ccl]),
                     opdefl(OPS, 'kcCcmT', '`child_claim_list_mono_last__L{k}`\'s instructions, at `k`.',
                            lambda k: [C.stat(k, n) for n in ccm]),
                     opdef(OPS, 'kcLs', '`list_split`\'s instructions.', lambda k: C.stat(k, 'list_split')),
                     opdefl(OPS, 'kcCcLpT', 'The instructions of `ccLpNames` per iteration.',
                            lambda k: [C.loop(k, n) for n in lp])],
             check=['  (List.range %d).all (fun k => kvOkB op (cclJ.getD k 0) (Functions.Digest.cclNames.getD k 0) &&\n'
                    '    kvSBJ op (cclJ.getD k 0) == (kcCclT op).getD k 0)' % len(ccl),
                    '  (List.range %d).all (fun k => kvOkB op (ccmJ.getD k 0) (Functions.Digest.mlNames.getD k 0) &&\n'
                    '    kvSBJ op (ccmJ.getD k 0) == (kcCcmT op).getD k 0)' % len(ccm),
                    '  kvOkB op lsJ %s && kvSBJ op lsJ == kcLs op' % fnrules.fn_ids(['list_split'])[1:-1],
                    '  (List.range %d).all (fun i => kvOkK op (ccLpJ.getD i 0) (ccLpNames.getD i 0) &&\n'
                    '    kvSKJ op (ccLpJ.getD i 0) == (kcCcLpT op).getD i 0)' % len(lp)])]


# ---- its deployed words (`scripts/count/deployed.py`, `Functions.Main.mainWords`)

def deployed_value(W, name):
    """A child's claim list (`Functions.Main.ccC`, `ccS`), on either walk (the honest prover takes the gap walk when the
    list's slots increase): `ccC`, the larger walk's frame, its chain's first record (`MONO_REC` words at most), the
    larger loops' frames twice and the last digests' frames (`ccl`, `ccm`); `ccS`, per claim a record and the larger
    loops' frames per `136` and per `17` claims."""
    import fnrules
    L, fs = W.L, W.fs
    lp, ccl, ccm = _lists()
    if name == 'ccl':
        for n in ccl: assert n in W.g.by, n
        return sum(fs(n) for n in ccl)
    if name == 'ccm':
        return sum(fs(n) for n in ccm)
    if name == 'ccC':
        return (fs(L('child_claim_list_digest')) + fnrules.guest_const('MONO_REC') + W.SB('list_split')
                + max(fs(L('child_claim_list_any')), fs(L('child_claim_list_mono')))
                + sum(2 * max(fs(lp[i]), fs(lp[i + 2])) for i in range(2)) + max(W.v('ccl'), W.v('ccm')))
    if name == 'ccS':
        big, group = fnrules.guest_const('CLAIM_BIG'), fnrules.guest_const('CLAIM_GROUP')
        return (1 + -(-max(fs(lp[0]), fs(lp[2])) // big) + -(-max(fs(lp[1]), fs(lp[3])) // group))
    return None


def deployed_parts(W):
    """`DeployedC`'s `ccC_eq`."""
    return [dict(mod='DeployedC', key=1, items=[W.thm('ccC_eq', 'ccC BytecodeLevel.fs wSB', W.v('ccC'))])]

# its own Lean files beside its function-level proofs' `Functions/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []
