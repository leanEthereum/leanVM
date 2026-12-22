"""`main`'s rules: its loops' contracts (`main_loop0` to `main_loop7`), and its checks in windows of its own sizes (`windows.py`)."""
from sigseed import sig, cell, num, ex, run
from fnrules import guest_const, lean_def_at

# instructions per code window (`core.py`), per pairing window (`pair.py`), per frame walk window (`frame_gen.py`)
CORE_WIN = {'main_loop3': 6144}
PAIR_WIN = {'main_loop3': 16384}
FRAME_WIN = {'main_loop3': 4000}

_CC = guest_const('CLAIM_CELLS')
_PC = guest_const('PCS_CELLS')
_TABS_LEN = guest_const('SPLIT_TAB') + 2 * guest_const('SPLIT_TAB_LEN')


def _dup(o_tab, o_cov, cells):
    """`main_loop0`, `main_loop1`, `main_loop2` `(x, n, table, cover)`: from `x` to `n`, the claims
    `table·(cover·x)^cells` hinted, `cells` cells each (`CLAIM_CELLS`, for leanPCS `PCS_CELLS`)."""
    return sig(range(6), 6, [], term=['(%s, %s)' % (ex(2), ex(3))],
               postL=[run(cell(0, [(o_tab, 1), (o_cov, cells)]), ex(2), ex(3), cells, d) for d in range(cells)])


def _bytes(o):
    """`tabs[g^v] = v` for each byte `v`, read at hinted bytes' exponents (`byte_value`), `tabs` the parameter at `o`."""
    return run(cell(0, [(o, 1)]), num(0), num(guest_const('BYTE_VALUES')), 1, 0)


# `main_loop3(xi, bound, lx_slots_g, cover, lx_table)`: from `xi` to `bound`, the claims below `lx_slots_g` in
# `lx_table`, `CLAIM_CELLS` cells each
CONTRACTS = {'main_loop0': _dup(4, 5, _CC), 'main_loop1': _dup(4, 5, _CC), 'main_loop2': _dup(4, 5, _PC),
             'main_loop3': sig(range(7), 7, [],
                               preR=[run(cell(0, [(6, 1)]), num(0), ex(4), _CC, d) for d in range(_CC)],
                               term=['(%s, %s)' % (ex(2), ex(3))]),
             # `main_loop4(xj, bound, lean_sphincs_slots_g, sp_cover, n_raw_x, lean_sphincs_table, tabs)`: the same
             # over the leanSPHINCS table
             'main_loop4': sig(range(9), 9, [],
                               preR=[run(cell(0, [(7, 1)]), num(0), ex(4), _CC, d) for d in range(_CC)] + [_bytes(8)],
                               term=['(%s, %s)' % (ex(2), ex(3))])}


def _out(o, s):
    """The `s` cells a child writes at `x^s` into the buffer at parameter `o`, from `xc` to `n`."""
    return [run(cell(0, [(o, 1)]), ex(2), ex(3), s, d) for d in range(s)]


def _raw_pcs():
    """`main_loop5(xp, bound, pc_slots_g, pc_cover, n_raw_x, n_raw_s, pc_table, tabs, pcs_opened)`: from `xp` to
    `bound`, with `pcs_opened[xp]` and, through `tabs`, the window table and the two split tables past it; it writes
    `pcs_opened[xp·g]`, one cell each. A statement's `PCS_CELLS` cells in `pc_table` are written by
    `verify_lean_pcs_statement` at a hinted slot, so no run here names them."""
    return sig(range(11), 11, [], pre=[cell(0, [(2, 1), (10, 1)])],
               preR=[run(cell(0, [(9, 1)]), num(0), num(_TABS_LEN), 1, 0)],
               term=['(%s, %s)' % (ex(2), ex(3))], postR=[run(cell(0, [(10, 1)]), ex(2), ex(3), 1, 1)])


def _kids():
    """`main_loop6(xc, n, written, lx_table, cover, lx_slots_g, lean_sphincs_table, sp_cover, lean_sphincs_slots_g,
    pc_table, pc_cover, pc_slots_g, child_carried, da_digests, iv_0, iv_1, child_pi)`: from `xc` to `n`, with
    `written[xc]` and the three tables' claims below their slots, `CLAIM_CELLS` cells each (`PCS_CELLS` for leanPCS);
    it writes each child's count `written[xc·g]`, its `DEFER_STMT_CELLS` carried cells, its two DA digest cells and
    its two statement digest cells."""
    tab = lambda o, hi, s: [run(cell(0, [(o, 1)]), num(0), ex(hi), s, d) for d in range(s)]
    return sig(range(19), 19, [], pre=[cell(0, [(2, 1), (4, 1)])],
               preR=tab(5, 7, _CC) + tab(8, 10, _CC) + tab(11, 13, _PC), term=['(%s, %s)' % (ex(2), ex(3))],
               postR=[run(cell(0, [(4, 1)]), ex(2), ex(3), 1, 1)] + _out(14, guest_const('DEFER_STMT_CELLS'))
               + _out(15, 2) + _out(18, 2))


def _proofs():
    """`main_loop7(xc, n, child_pi, iv_0, iv_1, g_squares, child_fresh)`: from `xc` to `n`, with each child's two
    statement digest cells and `verify_sub`'s exponent table at `g_squares`; it writes each child's `DEFER_SIZE` fresh
    cells."""
    g = cell(0, [(7, 1)])
    return sig(range(9), 9, [], pre=[g],
               preR=_out(4, 2) + [run(g, num(0), num(lean_def_at('B1/Bits/Tables.lean', 'expTabN')), 1, 0),
                                  run(g, num(1), num(34), 1, 2 ** 64 - 2)],
               term=['(%s, %s)' % (ex(2), ex(3))], postR=_out(8, guest_const('DEFER_SIZE')))


CONTRACTS['main_loop5'] = _raw_pcs()
CONTRACTS['main_loop6'] = _kids()
CONTRACTS['main_loop7'] = _proofs()


# ---- its counts (`scripts/count`)

# its loops `Count/Static.lean` bounds per iteration: order, kind, Lean name (`gen.py static`)
STATIC = {'main_loop0': (2, 'loop', 'L1'), 'main_loop1': (3, 'loop', 'L2'), 'main_loop2': (3, 'loop', 'Lp'),
          'main_loop3': (4, 'loop', 'L3'), 'main_loop4': (5, 'loop', 'L4')}
# the children's loops' frame weights in `VsCountData`: module, order (`vscount.om_names`)
COUNT_OM = {'main_loop6': ('VsCountData', 2), 'main_loop7': ('VsCountData', 5)}


def l5_parts(C, k):
    """At the opcode index `k`: `main_loop6`'s frame weight, `Budget.ccA` and `Budget.ccS` (its children's claim
    lists', `child_claim_list_digest`'s `cc_aff`), `main_loop7`'s frame weight and `vsCountT` (`verify_sub`'s
    `vs_counts`), from the `V` counts."""
    import fnrules, vscount
    R = fnrules.MODS
    return ((C.om[k][vscount.L('main_loop6')],) + R['child_claim_list_digest'].cc_aff(C, k)
            + (C.om[k][vscount.L('main_loop7')], R['verify_sub'].vs_counts(C, k)))


def count_parts(g, OPS):
    """The heads of the modules of `main_loop7`'s callee's counts (`VsCountData`) and of `main_loop6`'s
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
                   'public import LeanVM.Guest.Count.StaticV\npublic import LeanVM.Guest.B1.Common.Spec\n'),
             names=['/-- The core indices of %s. -/\ndef omJ : List ℕ := %s\n'
                    % (', '.join('`%s`' % n for n in vs), lst(g.by[n] for n in vsJ)),
                    '/-- Their indices. -/\ndef omNames : List FnId := %s\n' % fnrules.fn_ids(vsJ)],
             tables=[vscount.opdefl(OPS, 'omT', 'The frame weights of `omNames`.', lambda k: [C.om[k][n] for n in vsJ])],
             check=['  (List.range %d).all (fun i => decide ((coreProgram[omJ.getD i 0]?).map Fn.id = some (omNames.getD i 0)) &&\n'
                    '    (B2C.plumbOf (omJ.getD i 0 + 1)).pmax.getD (B2C.opIdx op) 0 == (omT op).getD i 0)' % len(vsJ)]),
        dict(mod='MvCountData', key=2, out=out,
             head=(1, 'The instruction counts of `main`\'s `da_verify`\'s and `claim_list_digest`\'s callees, per opcode.',
                   'public import LeanVM.Guest.Count.StaticV\npublic import LeanVM.Guest.B1.Da.VerifyDefs\n'),
             names=['/-- The functions whose frames the counts weigh. -/\ndef mvOmNames : List FnId := %s\n'
                    % fnrules.fn_ids(mvJ),
                    '/-- Their core indices. -/\ndef mvOmJ : List ℕ := %s\n' % lst(g.by[n] for n in mvJ)],
             tables=[vscount.opdefl(OPS, 'mvOmT', 'The frame weights of `mvOmNames`.', lambda k: [C.om[k][n] for n in mvJ])],
             check=['  (List.range %d).all (fun i => decide ((coreProgram[mvOmJ.getD i 0]?).map Fn.id = some (mvOmNames.getD i 0)) &&\n'
                    '    (B2C.plumbOf (mvOmJ.getD i 0 + 1)).pmax.getD (B2C.opIdx op) 0 == (mvOmT op).getD i 0)' % len(mvJ)])]


# ---- its deployed words and instructions (`scripts/count/deployed.py`, `B1.Main.mainWords`, `Budget.mainInstrs`)

def tail_words(W, stable):
    """`B2C.tailN` of `stable`: its header, parameters and self cell and its self frame pointer cells (its bundle's
    `env`), within its frame."""
    import glob, os, re
    n = W.L(stable)
    np_ = len(W.g.fns[W.g.by[n]]['params'])
    for b in sorted(glob.glob(os.path.join(W.g.lv, 'LeanVM', 'Guest', 'Pack', '*', 'Bundle.lean'))):
        t = re.sub(r'^(  \w+ := )data% ', r'\1', open(b, encoding='utf-8').read(), flags=re.M)  # `GuestCert.dataList`
        parts = re.sub(r'\(nat_lit (\w+)\)', r'\1', t).split('\nnamespace LeanVM.Guest.Fn.')
        for blk in parts[1:]:
            if blk.split('\n', 1)[0].strip().strip('«»') == stable:
                env = re.search(r'env := \[(.*?)\], fpOne', blk).group(1)
                offs = [int(x) for x in re.findall(r'\((\d+), \(', env)]
                return min(W.fs(n), max([np_ + 3] + [o + 1 for o in offs]))
    raise SystemExit('main.py: no bundle of %s' % stable)


def deployed_value(W, name):
    """The parts of the raw leanPCS statements' loop and of the children's loops (`B1.Main.lpA0`, `l5A0`, `l5A1`,
    `l5A2`, `l6A0`): the untaken tails' words of `main_loop5`, `main_loop6` and `main_loop7`, per child
    `main_loop6`'s frame, three claim lists' constants and the statement's digest, and the claim lists' slope."""
    if name == 'lpA0':
        return tail_words(W, 'main_loop5')
    if name == 'l5A0':
        return tail_words(W, 'main_loop6')
    if name == 'l6A0':
        return tail_words(W, 'main_loop7')
    if name == 'l5A1':
        return W.fs(W.L('main_loop6')) + 3 * W.v('ccC') + W.SB('statement_digest')
    if name == 'l5A2':
        return W.v('ccS')
    return None


def _deployed(W):
    """`mainWords`' fields and, per opcode, `mainInstrs`' with `verify_sub`'s at each opening arm. A raw leanPCS
    statement's and opening's parts are Lean's kernel literals (`Count.pcsStmtW`, `pcsClaimW`, `pcsStmtC`,
    `pcsClaimC`), written by name."""
    import fnrules
    L, SB, SKt, v = W.L, W.SB, W.SKt, W.v

    def fs(n):
        assert L(n) in W.g.by, 'main.py: no function %s' % n
        return W.fs(L(n))
    lp = [L('main_loop%d' % i) for i in range(8)]
    frame = [fs('main_loop%d' % i) for i in range(8)]
    # `main`'s frame and buffers (`28` words), `exponent_tables`' (its table's size its own, `B1.expTabN`), the three
    # claim lists' digests (two at `claim_list_digest__L5`, one at `__L3`) and each callee's frame and bound
    base = (fs('main') + 28 + fs('exponent_tables') + fnrules.lean_def_at('B1/Bits/Tables.lean', 'expTabN')
            + 2 * (v('clC') + fs('claim_list_digest__L5')) + (v('clC') + fs('claim_list_digest__L3'))
            + sum(frame[:5]) + (v('lpA0') + frame[5]) + (v('l5A0') + frame[6]) + (v('l6A0') + frame[7])
            + (v('agA0') + fs('aggregate_claims')) + SB('statement_digest') + fs('statement_digest'))
    # a coverage slot's words: its claim's cells and its coverage mark
    slot = fnrules.guest_const('CLAIM_CELLS') + 1
    # its own loops at `B1.Main.iterK`, their runs' phantoms in the base
    words = [base, v('clS'), slot + SKt(lp[0]) + SKt(lp[1]) + SKt(lp[2]), SKt(lp[3]), SKt(lp[4]),
             '%d + Count.pcsStmtW' % (1 + frame[5]), 'Count.pcsClaimW', v('dvC') + fs('da_verify'), v('dvS'), v('dvP'),
             53 + v('l5A1') + frame[7] + v('agA1'), v('l5A2')]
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
        om5, ccA, ccS, om6, vst = l5_parts(W.C, k)
        # `Budget.l5C`: `main_loop6`'s frame, three claim lists' constants, the statement's digest.
        l5C = om5 + 3 * ccA + st('statement_digest')
        instrs[lop] = ([W.g.pm[1][k] + st('exponent_tables') + st('statement_digest') + jt + 3 * clA, clS,
                        lpc(lp[0]) + lpc(lp[1]) + lpc(lp[2]), lpc(lp[3]), lpc(lp[4]),
                        '%d + Count.pcsStmtC .%s' % (W.C.om[k][lp[5]], lop), 'Count.pcsClaimC .%s' % lop,
                        dvA, dvR, dvP, l5C + aggC + aggD, ccS], om6, vst)
    return words, instrs


def deployed_parts(W):
    """`DeployedC`'s head, `main_loop5`'s, `main_loop6`'s and `main_loop7`'s parts, and `Deployed`: `deployedBudget`'s words and
    instructions."""
    import fnrules
    g = W.g
    words, instrs = _deployed(W)
    wlit = '⟨%s, Bvf⟩' % ', '.join(str(x) for x in words)
    body = '''/-- **The deployed budget's words**, `Bvf μ r` for `verify_sub` on a child of announced stack log
`μ` and rate `r`. -/
noncomputable def deployedWords (Bvf : ℕ → ℕ → ℕ) : End.Linear := %s

/-- **The deployed budget's instructions of each opcode**, per child of announced stack log `μ`
`main_loop7`'s frame and `verify_sub`'s at its arm `μ - %d` (`Budget.l6V`). -/
noncomputable def deployedInstrs : Opcode → End.Linear
''' % (wlit, g.min_open_log())
    for lop, P, k in W.OPS:
        f, om6, vst = instrs[lop]
        body += '  | .%s => ⟨%s,\n    fun μ _ => %d + [%s].getD (μ - %d) 0⟩\n' % (
            lop, ', '.join(str(x) for x in f), om6, ', '.join(str(x) for x in vst), g.min_open_log())
    body += '''
set_option maxRecDepth 100000 in
/-- **`deployedBudget`'s words.** -/
theorem deployedBudget_words (Bvf : ℕ → ℕ → ℕ) :
    (Budget.deployedBudget Bvf).words = deployedWords Bvf := by
  simp only [Budget.deployedBudget, Budget.mainBudget, B1.Main.mainWords, B1.Main.iterK, deployedWords]
  rw [clC_eq, clS_eq, dvC_eq, dvS_eq, dvP_eq, lpA0_eq, l5A0_eq, l5A1_eq, l5A2_eq, l6A0_eq, agA0_eq, agA1_eq]
  congr 1

set_option maxRecDepth 100000 in
/-- **`deployedBudget`'s instructions.** -/
theorem deployedBudget_instrs (Bvf : ℕ → ℕ → ℕ) (op : Opcode) :
    (Budget.deployedBudget Bvf).instrs op = deployedInstrs op := by
  simp only [Budget.deployedBudget, Budget.mainBudget, Budget.mainInstrs]
  cases op <;> simp only [deployedInstrs, mainCounts, kcExp, kcSd, kcL1, kcL2, kcLp, kcL3, kcL4, kcAggC, kcAggD, kcClA, kcClS, kcDvA, kcDvR, kcDvP, B2C.jtSets] <;> congr 1
'''

    def out():
        print('deployed: words', words, 'l5A1', W.v('l5A1'))
        for lop, _, _ in W.OPS: print('  ', lop, instrs[lop])
    tail = lambda d, f: ('theorem %s_eq : %s B2C.fs = %d := by\n  unfold %s\n'
                         '  rw [B2C.fs_tailKey (j := %d) (f := %s) (by decide +kernel)]\n  decide +kernel\n'
                         % (d, d, W.v(d), d, g.by[W.L(f)] + 1, fnrules.fn_ids([W.L(f)])[1:-1]))
    return [
        dict(mod='DeployedC', key=2,
             head=(3, 'The words of the claim lists, of the raw leanPCS and children\'s loops and of `aggregate_claims`.',
                   'public import LeanVM.Guest.Count.Fast\npublic import LeanVM.Guest.B1.Main.WordsDefs\n'),
             items=[tail('lpA0', 'main_loop5'), tail('l5A0', 'main_loop6'), tail('l6A0', 'main_loop7')]),
        dict(mod='DeployedC', key=4, items=[W.thm('l5A1_eq', 'l5A1 B2C.fs wSB', W.v('l5A1'))]),
        dict(mod='DeployedC', key=5, items=[W.thm('l5A2_eq', 'l5A2 B2C.fs', W.v('l5A2'))]),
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
    'LeanVM/Guest/Budget/L5Count.lean',
    'LeanVM/Guest/Budget/MvCount.lean',
    'LeanVM/Guest/Count/Instances.lean',
]
