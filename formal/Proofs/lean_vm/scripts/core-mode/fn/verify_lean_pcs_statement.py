"""`verify_lean_pcs_statement`'s rules: its contracts (`sigc.py`), and the count of a raw leanPCS statement by its
tree's shape (`scripts/count`)."""

import fnrules
from sigseed import cell, ex, run, lt, sig

# what the claims' opening proofs read through `tabs`: the window tables' runs and the split tables (`fn/lean_pcs_level.py`)
_tabs = fnrules.rule('lean_pcs_level').tabs

# `verify_lean_pcs_statement(slot, tabs)` and its loop over the claims (`xc, n_claims, hl, tabs`): the tables read at
# `tabs`, the statement's three cells written at `slot`; the loop writes each claim's five hash cells at `hl·xc^5`.
CONTRACTS = {
    'verify_lean_pcs_statement': sig(range(4), None, [], preR=_tabs(3), post=[cell(j, [(2, 1)]) for j in range(3)]),
    'verify_lean_pcs_statement_loop0': sig(range(6), 6, [], preR=_tabs(5), term=[lt(ex(2), ex(3))],
                                           postL=[run(cell(j, [(4, 1)]), ex(2), ex(3), 5, 0) for j in range(5)]),
}


def arg_bound_mono(k, x):
    """Its top-level range check's bound of `x`: of the hinted `last`, whose exponent plus one bounds the strands
    `lean_pcs_statement` reads."""
    import callcres
    if fnrules.I.callee(k) != 'verify_lean_pcs_statement':
        return None
    return callcres.rc_bound_top(fnrules.I.CORE[k][1], x)


# ---- its counts (`scripts/count`, `Budget/LeanPcsShape.lean`)

def _at(f, base):
    """`f`'s specialization at level `0` (`base` `1`) or at a later level (`0`)."""
    k, = (k for k, s in fnrules.shapes(f).items() if s[0] == base)
    return k


_LEVEL0, _LEVEL, _TREE0, _TREE = _at('lean_pcs_level', 1), _at('lean_pcs_level', 0), _at('lean_pcs_tree', 1), _at('lean_pcs_tree', 0)
# The functions of a raw statement's check that no static certificate bounds as tightly as their trees do: their loops
# end at counts read from the opening proof's shape record or hinted, `lean_pcs_tree`'s certificate sums its window arms,
# and `lean_pcs_statement`'s lengths are its arm's scaled by the hinted periods. They are counted by their trees' shapes
# (`Budget.Shp`), every other callee by its certificate.
SHAPED = ['verify_lean_pcs_statement', 'verify_lean_pcs_statement_loop0', 'lean_pcs_statement',
          'lean_pcs_claim_opening_proof', 'lean_pcs_claim', 'lean_pcs_open',
          'lean_pcs_open_loop0', 'lean_pcs_open_loop1', _LEVEL0, _LEVEL, 'lean_pcs_final', 'lean_pcs_glued', _TREE0, _TREE]

# The dispatches whose arms `Count/LeanPcsCountData.lean` lists, each `(Lean name, function, its arms' source function,
# what the arm's index is)`.
ARMS = [('leanPcsFoldArms', _LEVEL0, 'lean_pcs_fold_rounds', 'the fold grind\'s bits'),
        ('leanPcsSqueezeArms', _LEVEL0, 'squeeze_point_from', 'the variables left less `LEAN_PCS_LEVEL_MU_MIN`'),
        ('leanPcsPositionsArms', _LEVEL0, 'level_positions', 'the pair of the tree\'s depth and its cap\'s'),
        ('leanPcsCapHintsArms', _TREE0, 'lean_pcs_cap_hints', 'the cap\'s depth less `LEAN_PCS_CAP_MIN`'),
        ('leanPcsQueriesArms0', _TREE0, 'lean_pcs_queries', 'the windows less one, at level `0`'),
        ('leanPcsQueriesArms', _TREE, 'lean_pcs_queries', 'the windows less one, at a later level'),
        ('leanPcsMessageArms', 'lean_pcs_final', 'opening_message', 'the final polynomial\'s variables less one'),
        ('leanPcsFinalFoldsArms', 'lean_pcs_final', 'lean_pcs_final_folds', 'the final polynomial\'s variables less one'),
        ('leanPcsClosingArms', 'lean_pcs_final', 'lean_pcs_closing', 'the final polynomial\'s variables less one'),
        ('leanPcsVanishArms', 'lean_pcs_glued', 'lean_pcs_vanish_invs', 'the variables left less `LEAN_PCS_LEVEL_MU_MIN`'),
        ('leanPcsResidualArms', 'lean_pcs_glued', 'level_residual', 'the variables left less `LEAN_PCS_LEVEL_MU_MIN`'),
        ('leanPcsSlowArms', 'lean_pcs_glued', 'lean_pcs_residual_slow', 'the variables left less `LEAN_PCS_LEVEL_MU_MIN`'),
        ('leanPcsShapeArms', 'lean_pcs_open', 'lean_pcs_shape', 'the size less `LEAN_PCS_MIN_VARIABLES`'),
        ('leanPcsPlusOneArms', 'lean_pcs_open', 'plus_one_run', 'the size less `LEAN_PCS_MIN_VARIABLES`')]


def _callees(ss):
    out = []
    for st in ss:
        if st[0] == 'call': out.append(st[1])
        elif st[0] == 'callIf': out.append(st[2])
        elif st[0] == 'dispatch': out += st[2]
        elif st[0] == 'ite': out += _callees(st[2]) + _callees(st[3])
        elif st[0] == 'match': out += [c for a in st[2] for c in _callees(a)]
    return out


def count_roots(g):
    """The callees of the functions counted by shape that are counted by their certificates: the count family covers
    them and what they call."""
    import vscount
    sh = [vscount.L(n) for n in SHAPED]
    return sorted({c for n in sh for c in _callees(g.fns[g.by[n]]['body'])} - set(sh))


def _dispatch(g, f, callee):
    """`(k, arms)`: the place among `f`'s dispatches of its one over `callee`'s specializations, and its arms."""
    import vscount
    ds = [st[2] for st in g.fns[g.by[vscount.L(f)]]['body'] if st[0] == 'dispatch']
    k, = (k for k, arms in enumerate(ds) if fnrules.src(arms[0]) == callee)
    return k, ds[k]


def count_modules(g):
    """`Count/LeanPcsCountData.lean`: the arms of the shaped functions' dispatches, by index."""
    import vscount
    o = []
    for name, f, callee, what in ARMS:
        k, arms = _dispatch(g, f, callee)
        o.append('/-- The arms of `%s`\'s dispatch %d, by %s. -/\ndef %s : List FnId := %s\n'
                 % (f, k, what, name, vscount.lst(g.fid(n) for n in arms)))
    fold = _dispatch(g, _LEVEL0, 'lean_pcs_fold_rounds')[1]
    loops = [next(st[2] for st in g.fns[g.by[a]]['body'] if st[0] == 'callIf') for a in fold]
    o.append('/-- The loops of `leanPcsFoldArms`, a fold round an iteration, in their order. -/\n'
             'def leanPcsFoldLoops : List FnId := %s\n' % vscount.lst(g.fid(n) for n in loops))
    return [('LeanPcsCountData', _HDR + '\n'.join(o) + '\nend\nend LeanVM.Guest.Count\n')]


_HDR = '''/-
  LeanVM.Guest.Count.LeanPcsCountData

  Generated by `scripts/count/gen.py`; do not edit.
  The arms of the dispatches of the leanPCS opening proof's functions counted by their trees' shapes
  (`Budget/LeanPcsShape.lean`).
-/

module

public import LeanVM.Core

namespace LeanVM.Guest.Count

open LeanVM.Core

@[expose] public section

'''


# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = [
    'LeanVM/Guest/Budget/LeanPcsShape.lean',
    'LeanVM/Guest/Budget/LeanPcsCount.lean',
    'LeanVM/Guest/Budget/LeanPcsLeafWords.lean',
]
