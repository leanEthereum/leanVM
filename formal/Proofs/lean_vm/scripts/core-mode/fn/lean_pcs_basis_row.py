"""`lean_pcs_basis_row`'s contracts (`sigc.py`): the function and its two loops, the count of challenges runtime (`mu_g`,
cell 7)."""
from sigseed import sig, cell, num, ex, run, lt
import fnrules


def _run(o, lo, hi, d=0):
    """The cells `[o]·g^(i + d)`, `lo <= i < hi`."""
    return run(cell(0, [(o, 1)]), lo, hi, 1, d)


CONTRACTS = {
    # `lean_pcs_basis_row(pts, row, invs, scale, mu_g)`: the challenges and the inverses read below `mu_g`'s exponent, the
    # row written below it, three words returned.
    'lean_pcs_basis_row': sig(5, 3, preR=[_run(3, num(0), ex(7)), _run(5, num(0), ex(7))],
                         postR=[_run(4, num(0), ex(7))]),
    # its first loop (`xt, mu_g, ac, pts`): `ac·xt` and `pts·xt` read, `ac·xt·g` written.
    'lean_pcs_basis_row_loop0': sig(4, 0, pre=[cell(0, [(3, 1), (5, 1)])], preR=[_run(6, ex(3), ex(4))],
                               term=[lt(ex(3), ex(4))], postL=[_run(5, ex(3), ex(4), 1)]),
    # its second loop (`xt, mu_g, pts, invs, row, nonzero, zero, sc`): `pts·xt`, `invs·xt` and `sc·xt` read, `row·xt`
    # and `sc·xt·g` written.
    'lean_pcs_basis_row_loop1': sig(8, 0, pre=[cell(0, [(3, 1), (10, 1)])],
                               preR=[_run(5, ex(3), ex(4)), _run(6, ex(3), ex(4))], term=[lt(ex(3), ex(4))],
                               postL=[_run(7, ex(3), ex(4)), _run(10, ex(3), ex(4), 1)]),
}

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []


# its exponent fact (`Res.expFacts`, `ExpOk`): its count of challenges' exponent, carried down from its caller (its
# `expCarry`, `CoreMode.carryExpB`)
EXP_FACTS = fnrules.lean_def('lean_pcs_basis_row', 'Data', 'expFacts')
