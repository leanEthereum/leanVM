"""`main`'s rules: its loops' contracts (`main_loop0` to `main_loop9`)."""
from sigseed import sig, cell, num, ex, run
from fnrules import guest_const, lean_def_at

_CC, _SL = guest_const('CLAIM_CELLS'), guest_const('SLOT_CELLS')
_TABS_LEN = guest_const('SPLIT_TAB') + 2 * guest_const('SPLIT_TAB_LEN')


def _dup(o_tab, o_n):
    """`main_loop0`, `main_loop1`, `main_loop2` `(x, n, table, declared)`: from `x` to `n`, the entries in the slots
    `table·(declared·x)^SLOT_CELLS` hinted, the first `CLAIM_CELLS` cells of each."""
    return sig(range(6), 6, [], term=['(%s, %s)' % (ex(2), ex(3))],
               postL=[run(cell(0, [(o_tab, 1), (o_n, _SL)]), ex(2), ex(3), _SL, d) for d in range(_CC)])


def _bytes(o):
    """`tabs[g^v] = v` for each byte `v`, read at hinted bytes' exponents (`byte_value`), `tabs` the parameter at `o`."""
    return run(cell(0, [(o, 1)]), num(0), num(guest_const('BYTE_VALUES')), 1, 0)


# `main_loop3(xi, bound, lx_last_g, lx_table)`: from `xi` to `bound`
CONTRACTS = {'main_loop0': _dup(4, 5), 'main_loop1': _dup(4, 5), 'main_loop2': _dup(4, 5),
             'main_loop3': sig(range(6), 6, [], term=['(%s, %s)' % (ex(2), ex(3))]),
             # `main_loop4(xj, bound, lean_sphincs_last_g, sp_marks, lean_sphincs_table, tabs)`: the same over the
             # leanSPHINCS table
             'main_loop4': sig(range(8), 8, [], preR=[_bytes(7)], term=['(%s, %s)' % (ex(2), ex(3))])}


def _out(o, s):
    """The `s` cells a child writes at `x^s` into the buffer at parameter `o`, from `xc` to `n`."""
    return [run(cell(0, [(o, 1)]), ex(2), ex(3), s, d) for d in range(s)]


def _raw_lean_pcs():
    """`main_loop5(xp, bound, pc_last_g, pc_marks, pc_table, tabs)`: from `xp` to `bound`, with, through `tabs`, the
    window table and the two split tables past it. A statement's cells in `pc_table` are written at a hinted offset,
    so no run here names them."""
    return sig(range(8), 8, [], preR=[run(cell(0, [(7, 1)]), num(0), num(_TABS_LEN), 1, 0)],
               term=['(%s, %s)' % (ex(2), ex(3))])


def _pin():
    """`main_loop6(xs, bound, pc_table)`: from `xs` to `bound`, the third, fourth and fifth cells of the slots of
    `pc_table`, `SLOT_CELLS` cells a slot."""
    return sig(range(5), 5, [], preR=[run(cell(0, [(4, 1)]), ex(2), ex(3), _SL, d) for d in (2, 3, 4)],
               term=['(%s, %s)' % (ex(2), ex(3))])


def _kids():
    """`main_loop7(xc, n, written, lx_table, lx_slots_g, lean_sphincs_table, lean_sphincs_slots_g, pc_table,
    pc_slots_g, child_carried, da_digests, iv_0, iv_1, child_pi)`: from `xc` to `n`, with `written[xc]` and the entries
    in the three tables' slots; it writes each child's next mark `written[xc·g]`, its `DEFER_STMT_CELLS` carried cells,
    its two DA digest cells and its two statement digest cells."""
    tab = lambda o, hi: [run(cell(0, [(o, 1)]), num(0), ex(hi), _SL, d) for d in range(_CC)]
    return sig(range(16), 16, [], pre=[cell(0, [(2, 1), (4, 1)])], preR=tab(5, 6) + tab(7, 8) + tab(9, 10),
               term=['(%s, %s)' % (ex(2), ex(3))],
               postR=[run(cell(0, [(4, 1)]), ex(2), ex(3), 1, 1)] + _out(11, guest_const('DEFER_STMT_CELLS'))
               + _out(12, 2) + _out(15, 2))


def _proofs():
    """`main_loop8(xc, n, child_pi, iv_0, iv_1, g_squares, child_fresh)`: from `xc` to `n`, with each child's two
    statement digest cells and `verify_sub`'s exponent table at `g_squares`; it writes each child's `DEFER_SIZE` fresh
    cells."""
    g = cell(0, [(7, 1)])
    return sig(range(9), 9, [], pre=[g],
               preR=_out(4, 2) + [run(g, num(0), num(lean_def_at('B1/Bits/Tables.lean', 'expTabN')), 1, 0),
                                  run(g, num(1), num(34), 1, 2 ** 64 - 2)],
               term=['(%s, %s)' % (ex(2), ex(3))], postR=_out(8, guest_const('DEFER_SIZE')))


def _merge():
    """`main_loop9(xm, bound, pc_last_g, merge_marks, child_marks_g, pc_table, tabs)`: from `xm` to `bound`, with,
    through `tabs`, the window table and the two split tables past it. The merged statement's cells and the two it
    merges are at hinted offsets into `pc_table`, so no run here names them."""
    return sig(range(9), 9, [], preR=[run(cell(0, [(8, 1)]), num(0), num(_TABS_LEN), 1, 0)],
               term=['(%s, %s)' % (ex(2), ex(3))])


CONTRACTS['main_loop5'] = _raw_lean_pcs()
CONTRACTS['main_loop6'] = _pin()
CONTRACTS['main_loop7'] = _kids()
CONTRACTS['main_loop8'] = _proofs()
CONTRACTS['main_loop9'] = _merge()


# ---- its counts (`scripts/count`)

# its loops `Count/Static.lean` bounds per iteration: order, kind, Lean name (`gen.py static`)
STATIC = {'main_loop0': (2, 'loop', 'DupX'), 'main_loop1': (3, 'loop', 'DupS'), 'main_loop2': (4, 'loop', 'DupP'),
          'main_loop3': (5, 'loop', 'RawX'), 'main_loop4': (6, 'loop', 'RawS'), 'main_loop6': (7, 'loop', 'LeanPcsPin')}
# the children's loops' frame weights in `VsCountData`: module, order (`vscount.om_names`)
COUNT_OM = {'main_loop7': ('VsCountData', 2), 'main_loop8': ('VsCountData', 5)}


def kid_parts(C, k):
    """At the opcode index `k`: `main_loop7`'s frame weight, `Budget.ccA` and `Budget.ccS` (its children's claim
    lists', `child_claim_list_digest`'s `cc_aff`), `main_loop8`'s frame weight and `vsCountT` (`verify_sub`'s
    `vs_counts`), from the `V` counts."""
    import fnrules, vscount
    R = fnrules.MODS
    return ((C.om[k][vscount.L('main_loop7')],) + R['child_claim_list_digest'].cc_aff(C, k)
            + (C.om[k][vscount.L('main_loop8')], R['verify_sub'].vs_counts(C, k)))


def count_parts(g, OPS):
    """The heads of the modules of `main_loop8`'s callee's counts (`VsCountData`) and of `main_loop7`'s
    `da_verify`'s and `claim_list_digest`'s (`MvCountData`), their frame weights, and the latter's report."""
    import fnrules, vscount
    C, L, lst = vscount.cnt(g, 'V'), vscount.L, vscount.lst
    vs = vscount.om_names('VsCountData')
    vsJ = [L(n) for n in vs]
    mvJ = [L(n) for n in vscount.om_names('MvCountData')]

    def out():
        dv, cl = fnrules.MODS['da_verify'], fnrules.MODS['claim_list_digest']
        rows = dv.da_rows()
        for lop, _, k in OPS:
            A, R, P = dv.dv_aff(C, k); cA, cS = cl.cl_aff(C, k)
            print('mvcount %s: da_verify %d + %d/row + %d/padded row (16 rows: %d of exact %d; 32: %d of %d); '
                  'claim list %d + %d/claim' % (lop, A, R, P, A + 16 * R + rows * P, dv.dvW(C, k, 16),
                                               A + 32 * R + rows * P, dv.dvW(C, k, 32), cA, cS))
    return [
        dict(mod='VsCountData', key=2,
             head=(0, 'The instruction counts of `verify_sub`\'s and `child_claim_list_digest`\'s static callees, per opcode.',
                   'public import LeanVM.Guest.Count.StaticV\npublic import LeanVM.Guest.B1.Common.Spec\n'
                   'public import LeanVM.Guest.B1.Digest.ChildListDefs\npublic import LeanVM.Guest.B1.Digest.MonoDefs\n'),
             names=['/-- The core indices of %s. -/\ndef omJ : List ℕ := %s\n'
                    % (', '.join('`%s`' % n for n in vs), lst(g.by[n] for n in vsJ)),
                    '/-- Their indices. -/\ndef omNames : List FnId := %s\n' % fnrules.fn_ids(vsJ)],
             tables=[vscount.opdefl(OPS, 'omT', 'The frame weights of `omNames`.', lambda k: [C.om[k][n] for n in vsJ])],
             check=['  (List.range %d).all (fun i => decide ((coreProgram[omJ.getD i 0]?).map Fn.id = some (omNames.getD i 0)) &&\n'
                    '    (Deployed.pmaxOf (omJ.getD i 0 + 1)).getD (LeanVM.Compiler.Complete.opIx op) 0 == (omT op).getD i 0)' % len(vsJ)]),
        dict(mod='MvCountData', key=2, out=out,
             head=(1, 'The instruction counts of `main`\'s `da_verify`\'s and `claim_list_digest`\'s callees, per opcode.',
                   'public import LeanVM.Guest.Count.StaticV\npublic import LeanVM.Guest.B1.Da.VerifyDefs\n'),
             names=['/-- The functions whose frames the counts weigh. -/\ndef mvOmNames : List FnId := %s\n'
                    % fnrules.fn_ids(mvJ),
                    '/-- Their core indices. -/\ndef mvOmJ : List ℕ := %s\n' % lst(g.by[n] for n in mvJ)],
             tables=[vscount.opdefl(OPS, 'mvOmT', 'The frame weights of `mvOmNames`.', lambda k: [C.om[k][n] for n in mvJ])],
             check=['  (List.range %d).all (fun i => decide ((coreProgram[mvOmJ.getD i 0]?).map Fn.id = some (mvOmNames.getD i 0)) &&\n'
                    '    (Deployed.pmaxOf (mvOmJ.getD i 0 + 1)).getD (LeanVM.Compiler.Complete.opIx op) 0 == (mvOmT op).getD i 0)' % len(mvJ)])]


# ---- its deployed words and instructions (`scripts/count/deployed.py`, `B1.Main.mainWords`, `Budget.mainInstrs`)

def tail_words(W, stable):
    """`Deployed.tailN` of `stable`: the words the back end's skipped call reserves, its header, parameters and
    self cell."""
    return 2 + len(W.g.fns[W.g.by[W.L(stable)]]['params']) + 1


def deployed_value(W, name):
    """The parts of the raw leanPCS statement's loop and of the children's loops (`B1.Main.rawPA0`, `kidStA0`, `kidStA1`,
    `kidStA2`, `kidPfA0`): the untaken tails' words of `main_loop5`, `main_loop7` and `main_loop8`, per child
    `main_loop7`'s frame, three claim lists' constants and the statement's digest, and the claim lists' slope."""
    if name == 'rawPA0':
        return tail_words(W, 'main_loop5')
    if name == 'kidStA0':
        return tail_words(W, 'main_loop7')
    if name == 'kidPfA0':
        return tail_words(W, 'main_loop8')
    if name == 'kidStA1':
        return W.fs(W.L('main_loop7')) + 3 * W.v('ccC') + W.SB('statement_digest')
    if name == 'kidStA2':
        return W.v('ccS')
    return None


def _deployed(W):
    """`mainWords`' fields and, per opcode, `mainInstrs`' with `verify_sub`'s at each opening arm. A raw leanPCS
    statement's and opening proof's parts and a merge's are Lean's kernel literals (`Count.leanPcsStmtW`, `leanPcsClaimW`,
    `mergeW`, `leanPcsStmtC`, `leanPcsClaimC`, `mergeC`), written by name."""
    import fnrules
    L, SB, SKt, v = W.L, W.SB, W.SKt, W.v

    def fs(n):
        assert L(n) in W.g.by, 'main.py: no function %s' % n
        return W.fs(L(n))
    lp = [L('main_loop%d' % i) for i in range(10)]
    frame = [fs('main_loop%d' % i) for i in range(10)]
    # `main`'s frame and buffers (`27` words), the three claim lists' digests and each callee's frame and bound
    base = (fs('main') + 27 + fs('exponent_tables') + 3 * (v('clC') + fs('claim_list_digest'))
            + sum(frame[:5]) + (v('rawPA0') + frame[5]) + frame[6] + (v('kidStA0') + frame[7]) + (v('kidPfA0') + frame[8])
            + (v('agA0') + fs('aggregate_claims')) + SB('statement_digest') + fs('statement_digest')
            + tail_words(W, 'main_loop9'))
    # a slot's words
    slot = fnrules.guest_const('SLOT_CELLS')
    # its loops at `B1.Main.iterK`, their runs' phantoms in the base: a duplicate's slot runs one of the three
    # duplicates' loops, and a leanPCS slot the loop that pins its zero cells
    words = [base, v('clS'), slot + max(SKt(lp[0]), SKt(lp[1]), SKt(lp[2])) + SKt(lp[6]), SKt(lp[3]), SKt(lp[4]),
             '%d + Count.leanPcsStmtW' % frame[5], 'Count.leanPcsClaimW', '%d + Count.mergeW' % frame[9],
             v('dvC') + fs('da_verify'), v('dvS'), v('dvP'),
             53 + v('kidStA1') + frame[8] + v('agA1'), v('kidStA2')]
    R = fnrules.MODS
    instrs = {}
    for lop, P, k in W.OPS:
        c = W.certs[P]
        st = lambda n: c[n][2][0]
        lpc = lambda n: c[n][3][0]
        agg = c['aggregate_claims']
        aggC, aggD = agg[2][0], sum(a for _, a in agg[2][1])
        jt = W.jt_sets if lop == 'setConstant' else 0
        clA, clS = R['claim_list_digest'].cl_aff(W.C, k)
        dvA, dvR, dvP = R['da_verify'].dv_aff(W.C, k)
        omSt, ccA, ccS, omPf, vst = kid_parts(W.C, k)
        # `Budget.kidStC`: `main_loop7`'s frame, three claim lists' constants, the statement's digest.
        kidStC = omSt + 3 * ccA + st('statement_digest')
        # A coverage slot's instructions are the costliest of the three duplicates' loops', not their sum: a slot is
        # a claim or one loop's duplicate, so at most one of the three runs it (`Budget.mainCount_le`, by
        # `B1.Main.coverage_eq`). A leanPCS slot also runs the loop that pins its zero cells.
        instrs[lop] = ([W.g.pm[1][k] + st('exponent_tables') + st('statement_digest') + jt + 3 * clA, clS,
                        max(lpc(lp[0]), lpc(lp[1]), lpc(lp[2])) + lpc(lp[6]), lpc(lp[3]), lpc(lp[4]),
                        '%d + Count.leanPcsStmtC .%s' % (W.C.om[k][lp[5]], lop), 'Count.leanPcsClaimC .%s' % lop,
                        '%d + Count.mergeC .%s' % (W.C.om[k][lp[9]], lop),
                        dvA, dvR, dvP, kidStC + aggC + aggD, ccS], omPf, vst)
    return words, instrs


def deployed_parts(W):
    """`DeployedC`'s head, `main_loop5`'s, `main_loop7`'s, `main_loop8`'s and `main_loop9`'s parts, and `Deployed`:
    `deployedBudget`'s words and instructions."""
    import fnrules
    g = W.g
    words, instrs = _deployed(W)
    wlit = '⟨%s, Bvf⟩' % ', '.join(str(x) for x in words)
    body = '''/-- **The deployed budget's words**, `Bvf μ r` for `verify_sub` on a child of announced stack log
`μ` and rate `r`. -/
noncomputable def deployedWords (Bvf : ℕ → ℕ → ℕ) : End.Linear := %s

/-- **The deployed budget's instructions of each opcode**, per child of announced stack log `μ`
`main_loop8`'s frame and `verify_sub`'s at its arm `μ - %d` (`Budget.kidPfV`). -/
noncomputable def deployedInstrs : Opcode → End.Linear
''' % (wlit, g.min_open_log())
    for lop, P, k in W.OPS:
        f, omPf, vst = instrs[lop]
        body += '  | .%s => ⟨%s,\n    fun μ _ => %d + [%s].getD (μ - %d) 0⟩\n' % (
            lop, ', '.join(str(x) for x in f), omPf, ', '.join(str(x) for x in vst), g.min_open_log())
    body += '''
set_option maxRecDepth 100000 in
/-- **`deployedBudget`'s words.** -/
theorem deployedBudget_words (Bvf : ℕ → ℕ → ℕ) :
    (Budget.deployedBudget Bvf).words = deployedWords Bvf := by
  simp only [Budget.deployedBudget, Budget.mainBudget, B1.Main.mainWords, B1.Main.iterK, deployedWords]
  rw [clC_eq, clS_eq, dvC_eq, dvS_eq, dvP_eq, rawPA0_eq, kidStA0_eq, kidStA1_eq, kidStA2_eq, kidPfA0_eq, agA0_eq, agA1_eq,
    mgTail_eq]
  congr 1

set_option maxRecDepth 100000 in
/-- **`deployedBudget`'s instructions.** -/
theorem deployedBudget_instrs (Bvf : ℕ → ℕ → ℕ) (op : Opcode) :
    (Budget.deployedBudget Bvf).instrs op = deployedInstrs op := by
  simp only [Budget.deployedBudget, Budget.mainBudget, Budget.mainInstrs]
  cases op <;> simp only [deployedInstrs, mainCounts, kcExp, kcSd, kcDupX, kcDupS, kcDupP, kcRawX, kcRawS, kcLeanPcsPin, kcAggC, kcAggD, kcClA, kcClS, kcDvA, kcDvR, kcDvP, Deployed.jtSets] <;> congr 1
'''

    def out():
        print('deployed: words', words, 'kidStA1', W.v('kidStA1'))
        for lop, _, _ in W.OPS: print('  ', lop, instrs[lop])
    tail = lambda d, f: ('theorem %s_eq : %s Deployed.fs = %d := by\n  unfold %s\n'
                         '  rw [Deployed.fs_tailKey (j := %d) (f := %s) (by decide +kernel)]\n  decide +kernel\n'
                         % (d, d, W.v(d), d, g.by[W.L(f)] + 1, fnrules.fn_ids([W.L(f)])[1:-1]))
    return [
        dict(mod='DeployedC', key=2,
             head=(3, 'The words of the claim lists, of the raw leanPCS and children\'s loops and of `aggregate_claims`.',
                   'public import LeanVM.Guest.Count.Fast\npublic import LeanVM.Guest.B1.Main.WordsDefs\n'),
             items=[tail('rawPA0', 'main_loop5'), tail('kidStA0', 'main_loop7'), tail('kidPfA0', 'main_loop8'),
                    ('/-- The words of `main_loop9`\'s untaken tail, which `B1.Main.mainWords`\' base holds. -/\n'
                     'theorem mgTail_eq : Deployed.fs (tailKey %s) = %d := by\n'
                     '  rw [Deployed.fs_tailKey (j := %d) (f := %s) (by decide +kernel)]\n  decide +kernel\n'
                     % (fnrules.fn_ids([W.L('main_loop9')])[1:-1], tail_words(W, 'main_loop9'),
                        g.by[W.L('main_loop9')] + 1, fnrules.fn_ids([W.L('main_loop9')])[1:-1]))]),
        dict(mod='DeployedC', key=4, items=[W.thm('kidStA1_eq', 'kidStA1 Deployed.fs wSB', W.v('kidStA1'))]),
        dict(mod='DeployedC', key=5, items=[W.thm('kidStA2_eq', 'kidStA2 Deployed.fs', W.v('kidStA2'))]),
        dict(mod='Deployed', key=0, out=out,
             head=(4, 'The numbers of the deployed budget: `deployedBudget_words`, `deployedBudget_instrs`.',
                   'public import LeanVM.Guest.Budget.DeployedBudget\npublic import LeanVM.Guest.Count.DeployedB\n'
                   'public import LeanVM.Guest.Count.DeployedC\n'),
             items=[body])]

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = [
    'LeanVM/Guest/B1/Main/**',
    'LeanVM/Guest/Budget/MainCount.lean',
    'LeanVM/Guest/Budget/MainExact.lean',
    'LeanVM/Guest/Budget/Instrs.lean',
    'LeanVM/Guest/Budget/ClosedN.lean',
    'LeanVM/Guest/Budget/ClosedDefs.lean',
    'LeanVM/Guest/Budget/ClosedP.lean',
    'LeanVM/Guest/Budget/ClosedPE.lean',
    'LeanVM/Guest/Budget/Final.lean',
    'LeanVM/Guest/Budget/FinalP.lean',
    'LeanVM/Guest/Budget/DeployedBudget.lean',
    'LeanVM/Guest/Budget/KidLoopsCount.lean',
    'LeanVM/Guest/Budget/MvCount.lean',
    'LeanVM/Guest/Count/Instances.lean',
]
