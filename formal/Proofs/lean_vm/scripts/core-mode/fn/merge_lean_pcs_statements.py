"""`merge_lean_pcs_statements`' rules: its contracts (`sigc.py`) and its own family's residuals."""

import fnrules
from sigseed import cell, ex, num, run, lt, sig

# `merge_lean_pcs_statements(slot, table, last_g, child_marks, tabs)`: the byte table read at `tabs` (the count bytes
# of the three statements `lean_pcs_statement` hashes), the merged statement's three cells written at `slot`. The two
# merged statements' slots are at hinted offsets into `table`, so no run here names them: their marks are stores of
# hinted words. Its loop over the claims (`xc, n_claims, hl`) writes each claim's five hash cells at `hl·xc^5`.
CONTRACTS = {
    'merge_lean_pcs_statements': sig(range(7), None, [],
                                     preR=[run(cell(0, [(6, 1)]), num(0), num(fnrules.guest_const('BYTE_VALUES')), 1, 0)],
                                     post=[cell(j, [(2, 1)]) for j in range(3)]),
    'merge_lean_pcs_statements_loop0': sig(range(5), 5, [], term=[lt(ex(2), ex(3))],
                                           postL=[run(cell(j, [(4, 1)]), ex(2), ex(3), 5, 0) for j in range(5)]),
}


def arg_bound_mono(k, x):
    """Its top-level range checks' bound of `x`: of a hinted count of claims `g^(a - 1)`, whose exponent plus one bounds
    the strands `lean_pcs_statement` reads."""
    import callcres
    if fnrules.I.callee(k) != 'merge_lean_pcs_statements':
        return None
    return callcres.rc_bound_top(fnrules.I.CORE[k][1], x)


def _res():
    """Its residuals (`CoreMode.Own.merge_lean_pcs_statements.mergeRes`), over the counts `m[0] = g^(a - 1)`,
    `m[1] = g^(b - 1)`: `countLt`, `e(m[0]·g) < e(m[0]·m[1]·g^2)`, and each strand `d`'s `laneSub d`, the run
    `hl·m[0]^5·g^(5 + d)·g^(5 j)`, `j < e(m[1]·g)`, the second statement's lanes, inside the run `hl·g^d·g^(5 j)`,
    `j < e(m[0]·m[1]·g^2)`, those its loop writes."""
    v = lambda n: fnrules.val('merge_lean_pcs_statements', n)
    m0, m1, hl = v('m[0]'), v('m[1]'), v('hl')
    mono = lambda vs, c: (tuple(sorted(vs)), c)
    a, b, ab = mono([(m0, 1)], 1), mono([(m1, 1)], 1), mono([(m0, 1), (m1, 1)], 2)
    return [('lt', ('mono', a), ('mono', ab))] + [
        ('subR', (mono([(m0, 5), (hl, 1)], 5 + d), 5, ('num', 0), ('mono', b)),
         (mono([(hl, 1)], d), 5, ('num', 0), ('mono', ab))) for d in range(5)]


def fact(EM, base):
    """The solver's fact of its family (`fam`): `countLt`."""
    def f(self, st, a, b):
        r = ('lt', ('mono', a), ('mono', b))
        if fnrules.I.callee(self.k) != 'merge_lean_pcs_statements' or r != _res()[0]:
            return None
        return [self.use(('mergelt', a, b), r)]
    return f


def fam(k, r):
    """Its own family (`CoreMode.Own.merge_lean_pcs_statements.fams`), under any branch conditions or none: one of its
    residuals (`_res`)."""
    r = r[2] if r[0] == 'under' else r
    return fnrules.I.callee(k) == 'merge_lean_pcs_statements' and r in _res()


# ---- its counts (`scripts/count`, `Budget/MergeTables.lean`)

def count_roots(g):
    """Its loop over the claims, counted by its certificate per iteration with what it calls: a merge is counted by
    that loop's run and its three statements' shapes (`lean_pcs_statement` a node, `fn/verify_lean_pcs_statement.py`'s
    `SHAPED`)."""
    import vscount
    return [vscount.L('merge_lean_pcs_statements_loop0')]


# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []
