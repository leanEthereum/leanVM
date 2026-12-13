"""`aggregate_claims`' rules: its loop's sponge pointers (`sigc.PTRS`), its count, affine in its children
(`scripts/count`)."""
from sigseed import cell, num, ex, run, prun
import fnrules as _F

# a pending record's words (`PEND_SLOTS`: a pointer to the sponge, then the waiting rate), the sponge's cells past its
# pointer (`sigc.SPONGE_CELLS`)
_PS, _SP = _F.guest_const('PEND_SLOTS'), range(8, _F.guest_const('KECCAK_STATE'))
# its absorbing loop (`xc, n_children_g, absorb, ...`): the record `absorb·xc^PEND_SLOTS` read, the next one written, each
# one's sponge pointer with the sponge's cells past it
PTRS = {'aggregate_claims_loop0': (
    [prun(run(cell(0, [(2, _PS), (4, 1)]), num(0), num(1), 1, 0), _SP)], [],
    [prun(run(cell(0, [(4, 1)]), ex(2), ex(3), _PS, _PS), _SP)])}

# its bound in `Count/Static.lean`, a constant and a slope in `n` (`count_static`): order, kind, Lean name
STATIC = {'aggregate_claims': (6, 'agg', 'Agg')}


def count_static(n, kind, N, certs, OPS, opdef, hcf):
    """`Count/Static.lean`'s `kcAggC`, `kcAggD` and `kcAgg_le`: its instructions on `g^n` within `C + D · n`, from its
    certificates (`certs`, by opcode letter) on the precondition `(0, 0)`."""
    if n != 'aggregate_claims':
        return None
    cv, dv = {}, {}
    for lop, P, k in OPS:
        c = certs[P][n]
        assert c[0] == 'stat' and c[1] == [(0, 0)] and all(q == 0 for q, _ in c[2][1]), c
        cv[k] = c[2][0]; dv[k] = sum(a for _, a in c[2][1])
    o = [opdef('kcAggC', '`aggregate_claims`\' instructions: the constant.', cv),
         opdef('kcAggD', '`aggregate_claims`\' instructions: per unit of `n`.', dv)]
    import fnrules
    s = '''/-- **`aggregate_claims`' instructions** on `g^n`. -/
theorem kcAgg_le (op : Opcode) : ∀ (rd : Reader) (t : Tree) (args rets : List E) (n : ℕ),
    t.name = ''' + fnrules.fn_ids([n])[1:-1] + ''' → t.Valid coreProgram rd args rets → t.BufsOk coreProgram →
      args.getD 0 0 = ofK (addressOfIndex n) → 0 < n → n < 2 ^ 64 - 1 →
        t.weight (BytecodeLevel.ωArm BytecodeLevel.xmssArmC op) ≤ kcAggC op + kcAggD op * n := by
  intro rd t args rets n hn hv hb ha h0 h1
  have hpre : ArgsPre [(0, 0)] args := by
    intro q hq
    simp only [List.mem_singleton] at hq
    subst hq
    exact ⟨n, preLt_of_lt (by unfold gT; omega) h0, h1, ha⟩
  have hx : argExp args 0 = n := by rw [argExp, ha, logG_spec h1]
  cases op
'''
    for lop, P, k in OPS:
        s += '  · have := cnt_weight_le_of_stat %s hn hv hb hpre\n' % hcf(P, n, certs[P][n])
        s += '    simp only [Aff.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hx] at this\n'
        s += '    simp only [kcAggC, kcAggD]; omega\n'
    return o + [s]


# ---- its deployed words (`scripts/count/deployed.py`, `Functions.Main.mainWords`)

def _lps():
    import vscount
    return [vscount.L('aggregate_claims_loop%d' % i) for i in range(3)]


def deployed_value(W, name):
    """`agA0`: its frame, `109` words and its callees' words, without a child; `agA1`: per child its absorbing loop's
    frame, its other loops' iterations (`SKt`) and each loop's phantom, as the base is charged without a child."""
    if name == 'agA0':
        return W.fs(W.L('aggregate_claims')) + 109 + W.SB('batch_sumcheck__L23')
    if name == 'agA1':
        l0, l1, l2 = _lps()
        return 18 + 2 * W.fs(l0) + W.SK(l1) + W.SK(l2)
    return None


def deployed_parts(W):
    """`DeployedC`'s `agA0_eq` and `agA1_eq`."""
    return [dict(mod='DeployedC', key=6, items=[
        W.thm('agA0_eq', 'agA0 BytecodeLevel.fs wSB', W.v('agA0')), W.thm('agA1_eq', 'agA1 BytecodeLevel.fs wSK', W.v('agA1'))])]

# its own Lean files beside its function-level proofs' `Functions/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []
