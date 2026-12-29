"""`check_opening_terminal`'s rules: its exponent and dimension facts (`Res.TermFront`)."""
import fnrules

_P = fnrules.param

# `tau_keccak_g`'s exponent below `31`; `kappa_base[0] = g^0`, `kappa_base[1..N_TABLES + 1]`'s below `31`; `gmv`'s at most the largest stack's log
# (`Res.expFacts`); the loaded `kappa_base` words against the bounds `g_bus_mu`, `g_zc_n` at the pairs (`Res.dimFacts`:
# function, base parameter, bound parameter, pairs `(k, c)`, a subset of `busPairs`, `tabPairs` suffices here)
EXP_FACTS = fnrules.lean_def('check_opening_terminal', 'Data', 'expFacts')
DIM_FACTS = [('check_opening_terminal', _P('check_opening_terminal', 'kappa_base'), _P('check_opening_terminal', 'g_bus_mu'),
              {(1, 0), (0, 19)}),
             ('check_opening_terminal', _P('check_opening_terminal', 'kappa_base'), _P('check_opening_terminal', 'g_zc_n'),
              {(j, 0) for j in range(2, 2 + fnrules.guest_const('N_TABLES'))})]


from sigseed import sig, cell, num, ex, run

# its contract. Parameter `i` is frame cell `2 + i`: `g_squares` 2, `zeta` 3, `chi` 4, `g_bus_mu` 6, `g_zc_n` 7, `g_log_mem`
# 8, `tau_keccak_g` 9, `kappa_base` 10, `col_offsets` 12, `z_vals` 13, `c_table` 14, `point` 15, `point1` 16, `ood_z` 20,
# `gmv` 21. The slot point `point·tau_keccak_g`, `kappa_base` (`N_TABLES + 2`), `col_offsets` (`N_COMMITTED_COLS`),
# `c_table` (`BASE_FIELD_BITS`), `point`, `point1` (the selectors' `4·SEL_NIBBLES` coordinates) written; the runs it
# reads: `zeta` and `chi` to the bus and table depths, `z_vals` to `τ + QKECCAK_SLOT_LOG`, `point1` to each depth, `ood_z`
# to the stack's log, the exponent tables' `SEL_NIBBLES` nibble rows of `16` at `g_squares·g^SIZE_BITS`
_QS, _NK = fnrules.guest_const('QKECCAK_SLOT_LOG'), fnrules.guest_const('N_TABLES') + 2
_NC, _BF = fnrules.guest_const('N_COMMITTED_COLS'), fnrules.guest_const('BASE_FIELD_BITS')
_SB, _SN = fnrules.guest_const('SIZE_BITS'), fnrules.guest_const('SEL_NIBBLES')
_SP = 4 * _SN
_TAB = [run(cell(_SB, [(2, 1)]), num(0), num(16), 1, 16 * j) for j in range(_SN)]
_DEPTHS = [ex(6), ex(7), ex(9, _QS), ex(21)]


def _hp(i, c):
    """The exponent of `kappa_base[i]` plus `c`."""
    return '(.ex (.hp 10 %d) %d)' % (i, c)


def _pre():
    """Its cells, by offset then base, `point1`'s first `QKECCAK_SLOT_LOG` last."""
    cs = [(k, [(9, 1), (15, 1)]) for k in range(_QS)] + [(k, [(10, 1)]) for k in range(_NK)] + \
        [(k, [(12, 1)]) for k in range(_NC)] + [(k, [(14, 1)]) for k in range(_BF)] + \
        [(k, [(15, 1)]) for k in range(_SP)] + [(k, [(16, 1)]) for k in range(_QS, _SP)]
    cs.sort(key=lambda c: (c[0], c[1][0][0]))
    return [cell(k, bs) for k, bs in cs + [(k, [(16, 1)]) for k in range(_QS)]]


CONTRACTS = {'check_opening_terminal': sig(
    range(22), None, [],
    pre=_pre(),
    preR=[run(cell(0, [(3, 1)]), num(0), ex(6), 1, 0), run(cell(0, [(4, 1)]), num(0), ex(7), 1, 0),
          run(cell(0, [(13, 1)]), num(0), ex(9, _QS), 1, 0)] +
    [run(cell(0, [(16, 1)]), num(0), h, 1, 0) for h in _DEPTHS] +
    [run(cell(0, [(16, 1)]), num(1), ex(8), 1, 0), run(cell(0, [(20, 1)]), num(0), ex(21), 1, 0)] + _TAB,
    post=[cell(k, [(9, 1), (15, 1)]) for k in range(_QS)],
    postR=[run(cell(0, [(3, 1)]), num(0), ex(6), 1, 0), run(cell(0, [(4, 1)]), num(0), ex(7), 1, 0),
           run(cell(0, [(10, 1)]), num(0), num(_NK), 1, 0), run(cell(0, [(12, 1)]), num(0), num(_NC), 1, 0),
           run(cell(0, [(13, 1)]), num(0), ex(9, _QS), 1, 0), run(cell(0, [(14, 1)]), num(0), num(_BF), 1, 0)] +
    [run(cell(0, [(15, 1)]), num(0), _hp(i, 2), 1, 0) for i in range(1, _NK)] +
    [run(cell(0, [(15, 1)]), num(0), num(_SP), 1, 0)] +
    [run(cell(0, [(16, 1)]), num(0), h, 1, 0) for h in _DEPTHS] +
    [run(cell(0, [(16, 1)]), num(0), _hp(i, 2), 1, 0) for i in range(1, _NK)] +
    [run(cell(0, [(16, 1)]), num(0), num(_SP), 1, 0), run(cell(0, [(16, 1)]), num(1), ex(8), 1, 0),
     run(cell(0, [(16, 1)]), num(_QS), num(_SP), 1, 0), run(cell(0, [(20, 1)]), num(0), ex(21), 1, 0)] + _TAB +
    [run(cell(_SB, [(2, 1)]), num(0), num(17), 1, 16 * j + 15) for j in range(_SN - 1)])}

# ---- its counts (`scripts/count`)

# counted by its tree's shape in the `W` family (`kcTermW`); its loop within a ratio of its words (`Count/RatioV`):
# order, Lean name
COUNT_SHAPE = {'check_opening_terminal': 'W'}
RATIOV = {'check_opening_terminal_loop0': (2, 'Vl15')}


def count_walk(C, k, n):
    """Its instructions (`B1.VerifySub.termWB` at `Count.vsWords`): its body, its loop within its ratio of `32 · 38`
    words or its frame."""
    import vscount
    if n != vscount.L('check_opening_terminal'):
        return None
    lp = vscount.L('check_opening_terminal_loop0')

    def call_if(f):
        assert f == lp, f
        return C.ratioA(f)[k] * max(C.fs(f), 32 * 38) // 1000
    return C.walk(k, n, call_if)


def count_parts(g, OPS):
    """`VsCountData`'s `kcTermW`."""
    import vscount
    C = vscount.cnt(g, 'V')
    return [dict(mod='VsCountData', key=4, tables=[vscount.opdef(
        OPS, 'kcTermW', 'The terminal\'s instructions (`B1.VerifySub.termWB Count.vsWords`).',
        lambda k: C.weight(k, vscount.L('check_opening_terminal')))])]

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = [
    'LeanVM/Guest/CoreMode/Fam/TermDefs.lean',
    'LeanVM/Guest/Count/Fn/check_opening_terminal.lean',
]
