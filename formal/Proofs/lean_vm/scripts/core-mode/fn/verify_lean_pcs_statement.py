"""`verify_lean_pcs_statement`'s rules: its contracts (`sigc.py`), and the count of a raw leanPCS statement by its
tree's shape (`scripts/count`)."""

# `verify_lean_pcs_statement(slot, tabs)` and its loop over the claims (`xc, n_claims, hl, tabs`): the window tables'
# runs read at `tabs`, the statement's three cells written at `slot`; the loop writes each claim's five hash cells at
# `hl·xc^5`. Drafted by the inference (`sigdraft.py`) at its callees' contracts, as literals.
CONTRACTS = {
    'verify_lean_pcs_statement':
        '[0, 1, 2, 3], none, [], [⟨⟨0, 0, [((.fr 3), 1)]⟩, (.num 0), (.num 4), 1, 0⟩, ⟨⟨0, 0, [((.fr 3), 1)]⟩, (.num 0), (.num 64), 1, 0⟩, ⟨⟨0, 0, [((.fr 3), 1)]⟩, (.num 0), (.num 2), 1, 0⟩, ⟨⟨0, 0, [((.fr 3), 1)]⟩, (.num 0), (.num 8), 1, 0⟩, ⟨⟨0, 0, [((.fr 3), 1)]⟩, (.num 0), (.num 16), 1, 0⟩, ⟨⟨0, 0, [((.fr 3), 1)]⟩, (.num 0), (.num 32), 1, 0⟩, ⟨⟨0, 0, [((.fr 3), 1)]⟩, (.num 0), (.num 128), 1, 0⟩], [], [4], [⟨0, 0, [((.fr 2), 1)]⟩, ⟨0, 1, [((.fr 2), 1)]⟩, ⟨0, 2, [((.fr 2), 1)]⟩], [], [], [], [], [], [], [], []',
    'verify_lean_pcs_statement_loop0':
        '[0, 1, 2, 3, 4, 5], (some 6), [], [⟨⟨0, 0, [((.fr 5), 1)]⟩, (.num 0), (.num 4), 1, 0⟩, ⟨⟨0, 0, [((.fr 5), 1)]⟩, (.num 0), (.num 64), 1, 0⟩, ⟨⟨0, 0, [((.fr 5), 1)]⟩, (.num 0), (.num 2), 1, 0⟩, ⟨⟨0, 0, [((.fr 5), 1)]⟩, (.num 0), (.num 8), 1, 0⟩, ⟨⟨0, 0, [((.fr 5), 1)]⟩, (.num 0), (.num 16), 1, 0⟩, ⟨⟨0, 0, [((.fr 5), 1)]⟩, (.num 0), (.num 32), 1, 0⟩, ⟨⟨0, 0, [((.fr 5), 1)]⟩, (.num 0), (.num 128), 1, 0⟩], [((.ex (.fr 2) 0), (.ex (.fr 3) 0))], [], [], [], [⟨⟨0, 0, [((.fr 4), 1)]⟩, (.ex (.fr 2) 0), (.ex (.fr 3) 0), 5, 0⟩, ⟨⟨0, 1, [((.fr 4), 1)]⟩, (.ex (.fr 2) 0), (.ex (.fr 3) 0), 5, 0⟩, ⟨⟨0, 2, [((.fr 4), 1)]⟩, (.ex (.fr 2) 0), (.ex (.fr 3) 0), 5, 0⟩, ⟨⟨0, 3, [((.fr 4), 1)]⟩, (.ex (.fr 2) 0), (.ex (.fr 3) 0), 5, 0⟩, ⟨⟨0, 4, [((.fr 4), 1)]⟩, (.ex (.fr 2) 0), (.ex (.fr 3) 0), 5, 0⟩], [], [], [], [], [], []',
}


def arg_bound_mono(k, x):
    """Its top-level range check's bound of `x`: of the hinted `last`, whose exponent plus one bounds the strands
    `pcs_statement` reads."""
    import callcres
    import fnrules
    if fnrules.I.callee(k) != 'verify_lean_pcs_statement':
        return None
    return callcres.rc_bound_top(fnrules.I.CORE[k][1], x)


# ---- its counts (`scripts/count`, `Budget/PcsShape.lean`)

# The functions of a raw statement's check that no static certificate bounds as tightly as their trees do: their loops
# end at counts read from the opening's shape record or hinted, and `pcs_tree`'s certificate sums its window arms. They
# are counted by their trees' shapes (`Budget.Shp`), every other callee by its certificate.
SHAPED = ['verify_lean_pcs_statement', 'verify_lean_pcs_statement_loop0', 'pcs_claim_opening', 'pcs_claim', 'pcs_open',
          'pcs_open_loop0', 'pcs_open_loop1', 'pcs_level__L1_L6', 'pcs_level__L0_L5', 'pcs_final', 'pcs_glued',
          'pcs_tree__L1_L6', 'pcs_tree__L0_L5']

# The dispatches whose arms `Count/PcsCountData.lean` lists, each `(Lean name, function, its dispatch's place among its
# body's, what the arm's index is)`.
ARMS = [('pcsFoldArms', 'pcs_level__L1_L6', 0, 'the fold grind\'s bits'),
        ('pcsSqueezeArms', 'pcs_level__L1_L6', 1, 'the variables left less `PCS_MU_MIN`'),
        ('pcsPositionsArms', 'pcs_level__L1_L6', 2, 'the pair of the tree\'s depth and its cap\'s'),
        ('pcsCapHintsArms', 'pcs_tree__L1_L6', 0, 'the cap\'s depth less `PCS_CAP_MIN`'),
        ('pcsQueriesArms0', 'pcs_tree__L1_L6', 1, 'the windows less one, at level `0`'),
        ('pcsQueriesArms', 'pcs_tree__L0_L5', 1, 'the windows less one, at a later level'),
        ('pcsMessageArms', 'pcs_final', 1, 'the final polynomial\'s variables less one'),
        ('pcsScaledArms', 'pcs_final', 3, 'the final polynomial\'s variables less one'),
        ('pcsFinalFoldsArms', 'pcs_final', 4, 'the final polynomial\'s variables less one'),
        ('pcsClosingArms', 'pcs_final', 5, 'the final polynomial\'s variables less one'),
        ('pcsFoldMsgArms', 'pcs_final', 6, 'the final polynomial\'s variables less one'),
        ('pcsVanishArms', 'pcs_glued', 0, 'the variables left less `PCS_MU_MIN`'),
        ('pcsResidualArms', 'pcs_glued', 1, 'the variables left less `PCS_MU_MIN`'),
        ('pcsSlowArms', 'pcs_glued', 2, 'the variables left less `PCS_MU_MIN`'),
        ('pcsShapeArms', 'pcs_open', 0, 'the size less `PCS_MIN_VARIABLES`'),
        ('pcsPlusOneArms', 'pcs_open', 1, 'the size less `PCS_MIN_VARIABLES`')]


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


def count_modules(g):
    """`Count/PcsCountData.lean`: the arms of the shaped functions' dispatches, by index."""
    import vscount
    o = []
    for name, f, k, what in ARMS:
        ds = [st for st in g.fns[g.by[vscount.L(f)]]['body'] if st[0] == 'dispatch']
        o.append('/-- The arms of `%s`\'s dispatch %d, by %s. -/\ndef %s : List FnId := %s\n'
                 % (f, k, what, name, vscount.lst(g.fid(n) for n in ds[k][2])))
    fold = [st for st in g.fns[g.by[vscount.L('pcs_level__L1_L6')]]['body'] if st[0] == 'dispatch'][0][2]
    loops = [next(st[2] for st in g.fns[g.by[a]]['body'] if st[0] == 'callIf') for a in fold]
    o.append('/-- The loops of `pcsFoldArms`, a fold round an iteration, in their order. -/\n'
             'def pcsFoldLoops : List FnId := %s\n' % vscount.lst(g.fid(n) for n in loops))
    return [('PcsCountData', _HDR + '\n'.join(o) + '\nend\nend LeanVM.Guest.Count\n')]


_HDR = '''/-
  LeanVM.Guest.Count.PcsCountData

  Generated by `scripts/count/gen.py`; do not edit.
  The arms of the dispatches of the leanPCS opening's functions counted by their trees' shapes
  (`Budget/PcsShape.lean`).
-/

module

public import LeanVM.Guest.Core

namespace LeanVM.Guest.Count

open LeanVM.Guest.Core

@[expose] public section

'''


# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = [
    'LeanVM/Guest/Budget/PcsShape.lean',
    'LeanVM/Guest/Budget/PcsCount.lean',
    'LeanVM/Guest/Budget/PcsLeafWords.lean',
]
