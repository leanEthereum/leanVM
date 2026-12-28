"""`lean_pcs_basis_row`'s contracts (`sigc.py`): the function and its two loops, the count of challenges runtime (`mu_g`,
cell 6)."""
from sigseed import sig, cell, num, ex, run, lt
import fnrules


def _run(o, lo, hi, d=0):
    """The cells `[o]·g^(i + d)`, `lo <= i < hi`."""
    return run(cell(0, [(o, 1)]), lo, hi, 1, d)


CONTRACTS = {
    # `lean_pcs_basis_row(pts, row, invs, scale, mu_g)`: the challenges and the inverses read below `mu_g`'s exponent, the
    # row written below it, three words returned.
    'lean_pcs_basis_row': sig(range(7), None, [7, 8, 9], preR=[_run(2, num(0), ex(6)), _run(4, num(0), ex(6))],
                         postR=[_run(3, num(0), ex(6))]),
    # its first loop (`xt, mu_g, ac, pts`): `ac·xt` and `pts·xt` read, `ac·xt·g` written.
    'lean_pcs_basis_row_loop0': sig(range(6), 6, [], pre=[cell(0, [(2, 1), (4, 1)])], preR=[_run(5, ex(2), ex(3))],
                               term=[lt(ex(2), ex(3))], postL=[_run(4, ex(2), ex(3), 1)]),
    # its second loop (`xt, mu_g, pts, invs, row, nonzero, zero, sc`): `pts·xt`, `invs·xt` and `sc·xt` read, `row·xt`
    # and `sc·xt·g` written.
    'lean_pcs_basis_row_loop1': sig(range(10), 10, [], pre=[cell(0, [(2, 1), (9, 1)])],
                               preR=[_run(4, ex(2), ex(3)), _run(5, ex(2), ex(3))], term=[lt(ex(2), ex(3))],
                               postL=[_run(6, ex(2), ex(3)), _run(9, ex(2), ex(3), 1)]),
}

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []


# its exponent fact (`Res.expFacts`, `ExpOk`): its count of challenges' exponent, carried down from its caller (its
# `expCarry`, `CoreMode.carryExpB`)
EXP_FACTS = fnrules.lean_def('lean_pcs_basis_row', 'Data', 'expFacts')
