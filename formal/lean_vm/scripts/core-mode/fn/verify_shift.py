"""`verify_shift`'s rules: its contracts (`CONTRACTS`), its loop's included."""
from sigseed import sig, cell, num, ex, run
import fnrules
from fnrules import val

# a round record's words (`SHIFT_SLOTS`), the claims' words it batches (the output, previous and input words), and the
# weights it writes (the output words', then the input words')
SLOTS = fnrules.guest_const('SHIFT_SLOTS')
CLAIMS = sum(fnrules.guest_const(c) for c in ('KECCAK_OUT_WORDS', 'KECCAK_N_PREV', 'KECCAK_IN_WORDS'))
WEIGHTS = fnrules.guest_const('KECCAK_OUT_WORDS') + fnrules.guest_const('KECCAK_IN_WORDS')
# the stream words it reads after its rounds: the input words' value I
WORDS = 1

# `verify_shift(fs0, cursor, tau_g, chi, words, rho, weights, tabs)`, `tau_g = g^τ`: the claims' words, the point `chi`
# (`τ` words), two stream words a round from the cursor, then I, the run `cursor·tau_g^2·[0, WORDS)`; the point `rho`
# and the weights written; it returns the token, the cursor, I and the output words' value
CONTRACTS = {
    'verify_shift': sig(
        range(10), None, [10, 11, 12, 13],
        pre=[cell(k, [(6, 1)]) for k in range(CLAIMS)],
        preR=[run(cell(0, [(5, 1)]), num(0), ex(4), 1, 0), run(cell(0, [(3, 1), (4, 2)]), num(0), num(WORDS), 1, 0)] +
        [run(cell(0, [(3, 1)]), num(0), ex(4), 2, d) for d in range(2)],
        postR=[run(cell(0, [(7, 1)]), num(0), ex(4), 1, 0), run(cell(0, [(8, 1)]), num(0), num(WEIGHTS), 1, 0)]),
    # its loop `(x, N, rounds, chi, rho, tabs)`: the round at `x` from the record `rounds·x^SLOTS`, up to `N`
    'verify_shift_loop0': sig(
        range(8), 8, [],
        pre=[cell(k, [(2, SLOTS), (4, 1)]) for k in range(SLOTS)],
        preR=[run(cell(0, [(5, 1)]), ex(2), ex(3), 1, 0)],
        term=['(%s, %s)' % (ex(2), ex(3))],
        postL=[run(cell(0, [(6, 1)]), ex(2), ex(3), 1, 0)] +
        [run(cell(0, [(4, 1)]), ex(2), ex(3), SLOTS, SLOTS + f) for f in range(SLOTS)]),
}

# ---- its counts (`scripts/count`)

# `τ` at most `vshTauMax` at every honest instance (`EndExec.VshQ`, `verify_keccak`'s bound on the table's height)
TAU_MAX = fnrules.lean_def('verify_shift', 'Fam', 'vshTauMax')

# counted within a ratio of these words (`verify_sub`'s `vsCountT`) and its ratio checked (`Count/RatioV`): order,
# Lean name. Its words at `TAU_MAX`, its words certificate's `633 + 87τ` (`Count/Fn/verify_shift`)
RATIO_WORDS = {'verify_shift': 633 + 87 * TAU_MAX}
RATIOV = {'verify_shift': (5, 'Vsh')}

# ---- its family (`CoreMode.vshQC`, `CoreMode/Fn/verify_shift/Fam.lean`)

# its output words' reads at its last record's cursor, which is `cursor·tau_g^2` (`B1`)
_CUR, _LAST, _TAU = val('verify_shift', 'cursor'), val('verify_shift', 's25#0'), val('verify_shift', 'tau_g')


def sub(k, c):
    """`CoreMode.vshQC`: a read `c < WORDS` words past its last record's cursor, one of the run
    `cursor·tau_g^2·[0, WORDS)`, or None."""
    if k != 'verify_shift' or tuple(c[0]) != ((_LAST, 1),) or not c[1] < WORDS:
        return None
    return ('sub', c, ((((_CUR, 1), (_TAU, 2)), 0), 1, ('num', 0), ('num', WORDS)))


def fam(k, r):
    """`CoreMode.vshQC`: a read past its last record's cursor (`sub`); `e(tau_g) < n`, `TAU_MAX < n`; either under
    branch conditions."""
    if k != 'verify_shift':
        return False
    if r[0] == 'under':
        return fam(k, r[2])
    if r[0] == 'lt' and r[1] == ('val', _TAU) and r[2][0] == 'num':
        return TAU_MAX < r[2][1] < 2 ** 62
    return r[0] == 'sub' and sub(k, r[1]) == r

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []
