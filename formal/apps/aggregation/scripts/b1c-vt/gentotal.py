import os, sys
# usage: python3 -I gentotal.py  writes Tables/VerifyTables/{PushPad,PushFw,PullTotal,CountTotal}.lean: the three
# sides' totals (`bus_table_total`) from verify_tables' second loop over the sides.
# First run: python3 -I dump.py ../../Guest/Data vt_ir.txt (from this directory).
import re
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from symev import IR, parse_atom, VT_LEAN
from vtconst import P, NT, arr, const

W_BASE = P['fp_w']           # fp_w
BETA = P['beta']
NO_TABLE, COUNT_SIDE = const('NO_TABLE'), const('COUNT_SIDE')
SBS, BT = arr('SIDE_BLOCK_START'), arr('BLOCK_TABLE')


def _beta1():
    """`beta_1 = beta + 1`: its position (the constant's) and value."""
    for p in sorted(IR):
        a = parse_atom(IR[p])
        if a and a[0] == 'add' and a[1][1] == BETA:
            c = parse_atom(IR[p - 1])
            if c and c[0] == 'const' and c[1] == [a[1][2], (1, 0)]:
                return p - 1, a[1][0]
    raise KeyError('beta_1')


LO, LEAF_BETA1 = _beta1()    # the totals' loop starts at `beta_1`
# pad_weight[t] (`vtPadV`): the first value `padding_weight`'s dispatch returns, table by table
PW = [int(re.findall(r'\.n (\d+)', IR[p])[-3]) for p in sorted(IR) if IR[p].startswith('.dispatch') and 'vtPadNames' in IR[p]]
assert len(PW) == NT, PW


from vtanchor import totals
TOTALS = totals()
HI = TOTALS[2][1]            # the totals' loop ends at the count side's total
def defs(lo, hi):
    d = {}
    for p in range(lo, hi + 1):
        a = parse_atom(IR[p])
        if a is None: continue
        op, args = a
        if op in ('add', 'mul', 'copy'): d.setdefault(args[0], (p, op, args[1:]))
        elif op == 'const': d.setdefault(args[0], (p, 'const', args[1]))
        elif op == 'load': d.setdefault(args[0], (p, 'load', args[1:]))
    return d

D = defs(LO, HI)

def cone(v, leaves, acc, d=None):
    d = D if d is None else d
    if v in leaves or v not in d: return acc
    p, op, args = d[v]
    if p in acc: return acc
    acc.add(p)
    if op in ('add', 'mul', 'copy'):
        for a in args: cone(a, leaves, acc, d)
    return acc

def atom_text(p):
    s = IR[p]
    assert s.startswith('.atom '), s
    return s[len('.atom '):]

def wrap(items, first, indent, width=98):
    out, cur = [], first
    for it in items:
        add = it if cur.endswith('[') or cur.endswith(' ') else ' ' + it
        if len(cur) + len(add) > width:
            out.append(cur); cur = indent + it
        else:
            cur += add
    out.append(cur)
    return '\n'.join(out)

def haves(ps):
    """`have` lines for the atoms at positions ps, and the names of their equations."""
    L, eqs, holds = [], [], []
    for p in sorted(ps):
        L.append(f'  have a{p} := h.atomAt {p} {atom_text(p)} (by decide +kernel)')
        op, args = parse_atom(IR[p])
        if op == 'load':
            assert args[1] == W_BASE, (p, args)
            L.append(f'  have e{p} := loadHolds_unique a{p} (hw {args[2]} (by norm_num))')
            eqs.append(f'e{p}')
        else:
            holds.append(f'a{p}'); eqs.append(f'a{p}')
    for i in range(0, len(holds), 10):
        L.append('  simp only [Atom.Holds] at ' + ' '.join(holds[i:i + 10]))
    return L, eqs

def flat(v, op, stop=frozenset({LEAF_BETA1})):
    """the operands of a chain of `op` from v (inside the region), not past `stop`."""
    if v not in stop and v in D and D[v][1] == op:
        _, _, (a, b) = D[v]
        return flat(a, op, stop) + flat(b, op, stop)
    return [v]

def inner_terms(v):
    """`β1 + Σ w_i·pad_i` (or `1 + …` on the count side, which adds nothing): the padding terms."""
    terms = flat(v, 'add')
    pads = []
    for x in terms:
        if x == LEAF_BETA1: continue
        p, op, args = D[x]
        if op == 'load':
            pads.append((args[1], 1))
        else:
            assert op == 'mul', (x, op)
            a, b = args
            pa, oa, aa = D[a]; pb, ob, ab = D[b]
            assert oa == 'load' and ob == 'const' and ab[1] == 0, (x, IR[pa], IR[pb])
            pads.append((aa[1], ab[0]))
    return pads

def pad_data(total, first_block, count_side):
    """the side's padding sum `Σ_t pw_t·Σ_b eq_b·(…)`: per block (block, table, copy, pads), the
    tables' subtotal cells."""
    data, subs = [], {}
    b = first_block
    for x in flat(total, 'add'):
        _, op, (pw, tsum) = D[x]
        assert op == 'mul' and pw in PW, (x, op)
        t = PW.index(pw)
        subs[t] = tsum
        for y in flat(tsum, 'add'):
            if count_side:
                data.append((b, t, y, [])); b += 1
                continue
            _, op2, (cp, inner) = D[y]
            assert op2 == 'mul'
            data.append((b, t, cp, inner_terms(inner))); b += 1
    return data, subs

def data_lit(data):
    items = [f'({b}, {t}, {c}, [{", ".join(f"({i}, {v})" for i, v in pads)}])' for b, t, c, pads in data]
    items = [x + ',' for x in items[:-1]] + [items[-1] + ']']
    return wrap(items, '  [', '    ')

HDR = '''/-
  Guest.Functions.Tables.VerifyTables.%(mod)s

  %(doc)s
-/

module

public import %(imp)s
%(tactics)s
/-!
%(body_doc)s
-/

namespace LeanVM.Guest.Functions.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core Common.Parameters
open LeanVM.Protocol LeanVM.Protocol.Verifier Common.Parameters

@[expose] public section

'''
FTR = '''
end
end LeanVM.Guest.Functions.Tables
'''

def write(mod, doc, imp, body_doc, body, tactics):
    """Module `mod`, importing the `Mathlib.Tactic` modules `tactics` its proofs run."""
    open(os.path.join(VT_LEAN, f'{mod}.lean'), 'w').write(
        HDR % dict(mod=mod, doc=doc, imp=imp, body_doc=body_doc,
                   tactics=''.join(f'import Mathlib.Tactic.{t}\n' for t in tactics)) + body + FTR)

HYP = '{rd : Reader} {σ : Val} (h : VtP rd σ) {W : ℕ → E}\n    (hw : ∀ i < 16, LoadHolds rd (σ (.n %d)) i (W i))' % W_BASE

def subtotal_lemmas(name, data, subs, beta1, leaves, Wname='W', hyp=HYP):
    """per table: the subtotal cell is `vtPadTable`'s value."""
    out = []
    for t in range(NT):
        ps = cone(subs[t], leaves, set())
        L, eqs = haves(ps)
        body = '\n'.join(L)
        s = f'''set_option maxRecDepth 100000 in
theorem {name}{t} {hyp} :
    σ (.n {subs[t]}) = vtPadTable (fun c ↦ σ (.n c)) {Wname} {beta1} {DATA_NAME[name]} {t} := by
{body}
  simp (config := {{ decide := true }}) only [vtPadTable, {DATA_NAME[name]}, List.filter_cons,
    List.filter_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ↓reduceIte,
    {'' if beta1 == '1' else 'word_one, '}mul_one, add_zero]
''' + wrap([e + ',' for e in eqs[:-1]] + [eqs[-1] + ']'], '  simp only [', '    ') + ('\n' if beta1 == '1' and sum(1 for x in data if x[1] == t) <= 2 else '\n  ring\n')
        out.append(s)
    return out

DATA_NAME = {'vt_pushPadT': 'vtPushPadData', 'vt_countPadT': 'vtCountPadData'}

def total_lemma(name, statement, target, leaves, extra_rw='', extra=(), d=None, close='  ring\n',
                hyp=HYP):
    ps = cone(target, leaves, set(), d) | set(extra)
    L, eqs = haves(ps)
    return (f'set_option maxRecDepth 100000 in\n/-- **{statement[0]}** -/\ntheorem {name} {hyp} :\n'
            f'    {statement[1]} := by\n' + '\n'.join(L) + '\n' +
            wrap([e + ',' for e in eqs[:-1]] + [eqs[-1] + ']'], '  simp only [', '    ') +
            # the simp may close the goal itself: `<;>` runs the closing `ring` on what remains
            (' <;> ring\n' if not extra_rw and close == '  ring\n' else '\n' + extra_rw + close))

# ---- the push side ----
(push_total, _), (pull_total, _), (count_total, _) = TOTALS
FIRST_PUSH = min(b for b in range(SBS[0], SBS[1]) if BT[b] != NO_TABLE)
FIRST_COUNT = min(b for b in range(SBS[COUNT_SIDE], SBS[COUNT_SIDE + 1]) if BT[b] != NO_TABLE)
def the_add(v):
    _, op, (a, b) = D[v]; assert op == 'add'; return a, b
# bus_table_total[PUSH] = ((acc + padding) + (1 + selector_sum)) + leaf
x, leaf0 = the_add(push_total)
x, one_sel0 = the_add(x)
fw0, pad0 = the_add(x)
_, sel0 = the_add(one_sel0)
push_data, push_subs = pad_data(pad0, FIRST_PUSH, False)
x, leaf1 = the_add(pull_total)
x, one_sel1 = the_add(x)
fw1, pad1 = the_add(x)
assert pad1 == pad0
_, sel1 = the_add(one_sel1)
x, leaf2 = the_add(count_total)
pad2, one_sel2 = the_add(x)
_, sel2 = the_add(one_sel2)
count_data, count_subs = pad_data(pad2, FIRST_COUNT, True)

def def_pos(v, op=None):
    """the position of the statement writing v (first), anywhere in the body."""
    for p in sorted(IR):
        a = parse_atom(IR[p])
        if a and a[0] in ('add', 'mul', 'copy', 'const') and a[1][0] == v and (op is None or a[0] == op):
            return p
    raise KeyError(v)

SEL0_POS = def_pos(sel0, 'copy'); SEL0_SRC = parse_atom(IR[SEL0_POS])[1][1]
SEL1_POS = def_pos(sel1, 'copy'); SEL1_SRC = parse_atom(IR[SEL1_POS])[1][1]
SEL2_POS = def_pos(sel2, 'copy'); SEL2_SRC = parse_atom(IR[SEL2_POS])[1][1]

if __name__ == '__main__':
    print('push', fw0, pad0, sel0, leaf0, len(push_data))
    print('pull', fw1, sel1, leaf1)
    print('count', pad2, sel2, leaf2, len(count_data))
    leavesP = {LEAF_BETA1} | {c for _, _, c, _ in push_data} | set(PW)
    body = ['''/-- A table's part of a side's padding sum: its blocks' eq weights (by their copies' values)
times `β + 1 + Σ w_i·pad_i` (`β1` the side's `β + 1`). -/
def vtPadTable (eqc W : ℕ → E) (β1 : E) (data : List (ℕ × ℕ × ℕ × List (ℕ × ℕ))) (t : ℕ) : E :=
  ((data.filter fun x ↦ x.2.1 = t).map fun x ↦
    eqc x.2.2.1 * (β1 + (x.2.2.2.map fun ic ↦ W ic.1 * word ic.2 0).sum)).sum

/-- A side's padding sum: per table, its padding weight times its part. -/
def vtPadSum (eqc pw W : ℕ → E) (β1 : E) (data : List (ℕ × ℕ × ℕ × List (ℕ × ℕ))) : E :=
''' + wrap([f'pw {t} * vtPadTable eqc W β1 data {t}' + (' +' if t + 1 < NT else '') for t in range(NT)], '  ', '    ') + '''

/-- The push side's table blocks: block, table, copy value, padding terms. -/
def vtPushPadData : List (ℕ × ℕ × ℕ × List (ℕ × ℕ)) :=
''' + data_lit(push_data) + '\n']
    body += subtotal_lemmas('vt_pushPadT', push_data, push_subs, f'(σ (.n {LEAF_BETA1}))', leavesP)
    subsP = {push_subs[t] for t in range(NT)}
    body.append(total_lemma('vt_push_pad', ('The push side\'s padding sum.',
        f'σ (.n {pad0}) = vtPadSum (fun c ↦ σ (.n c)) (fun t ↦ σ (.n (vtPadV t))) W (σ (.n {LEAF_BETA1}))\n'
        f'      vtPushPadData'), pad0, subsP | set(PW),
        extra_rw='  simp only [vtPadSum, vtPadV]\n' + wrap(
            [f'← vt_pushPadT{t} h hw,' for t in range(NT - 1)] + [f'← vt_pushPadT{NT - 1} h hw]'],
            '  rw [', '    ') + '\n', close=''))
    body.append(f'''/-- **The push side's total.** -/
theorem vt_push_total {{rd : Reader}} {{σ : Val}} (h : VtP rd σ) :
    σ (.n {push_total}) = σ (.n {fw0}) + σ (.n {pad0}) + (1 + σ (.n {sel0})) + σ (.n {leaf0}) := by
''' + '\n'.join(f'  have a{p} := h.atomAt {p} {atom_text(p)} (by decide +kernel)'
        for p in sorted(cone(push_total, {fw0, pad0, sel0, leaf0}, set()))) + '\n' +
        '  simp only [Atom.Holds] at ' + ' '.join(f'a{p}' for p in sorted(cone(push_total, {fw0, pad0, sel0, leaf0}, set()))) +
        '\n  rw [' + ', '.join(f'a{p}' for p in sorted(cone(push_total, {fw0, pad0, sel0, leaf0}, set()), reverse=True)) + ', word_one]\n')
    body.append(f'''/-- `push_padding`'s selector sum is the running sum's copy. -/
theorem vt_push_sel {{rd : Reader}} {{σ : Val}} (h : VtP rd σ) : σ (.n {sel0}) = σ (.n {SEL0_SRC}) := by
  have a := h.atomAt {SEL0_POS} {atom_text(SEL0_POS)} (by decide +kernel)
  simpa only [Atom.Holds] using a
''')
    write('PushPad', "`verify_tables`' push side's padding sum and total: the tables' blocks' padding terms, the\n  selector sum and the GKR leaf value.",
          'Guest.Functions.Tables.VerifyTables.SelFw',
          "# The push side's padding and total\n\n`vtPushPadData` lists the push side's table blocks with their table, the value of their eq weight's\ncopy (`block_eq_hi[b]`) and their nonzero `COORD_PADDING` terms (slot, value). `vt_push_pad`: the\npadding sum is `Σ_t pad_weight[t]·Σ_b eq_b·(β + 1 + Σ w_i·pad_i)`; `vt_push_total`:\n`bus_table_total[PUSH]` is the framework accumulator, the padding sum, `1 + selector_sum` and the\nGKR push leaf value.",
          '\n'.join(body), ('NormNum', 'Ring'))

FW_NOTE = "The framework blocks' coordinate values are the first loop's (`coord_vals`): constants, the index\nextensions, `RANGE16`'s word and the stream words."


def def_any(v):
    """The statement defining `v` anywhere in the body: its position and atom."""
    for p in sorted(IR):
        a = parse_atom(IR[p])
        if a and a[0] in ('add', 'mul', 'copy', 'const', 'load') and a[1][0] == v:
            return p, a
    return None, None


def fw_blocks(fw):
    """The framework accumulator `fw`: its blocks `(eq, [(i, c)])`, `Σ_b eq_b·(β + Σ_i w_i·c_i)`, and its public
    term `(public_eq, S)`, in the body's order."""
    blocks, pub = [], None
    for x in flat(fw, 'add'):
        _, op, (a, b) = D[x]
        assert op == 'mul', (x, op)
        if b in D and D[b][1] == 'add' and D[b][2][0] == BETA:
            coords = []
            for y in flat(D[b][2][1], 'add'):
                _, op2, (w, c) = D[y]
                assert op2 == 'mul' and D[w][1] == 'load' and D[w][2][0] == W_BASE, (y, IR[D[y][0]])
                coords.append((D[w][2][1], c))
            blocks.append((a, coords))
        else:
            assert pub is None, x
            pub = (a, b)
    return blocks, pub


def coord_text(c):
    p, a = def_any(c)
    if a and a[0] == 'const' and not (LO <= p <= HI):
        return f'word {a[1][1][0]} {a[1][1][1]}', p
    return f'σ (.n {c})', None


def fw_lemma(name, doc, fw):
    """`name`: the framework accumulator `fw` of a side, as its blocks' fingerprints and the public term."""
    blocks, pub = fw_blocks(fw)
    leaves, extra, parts = {BETA}, [], []
    for eq, coords in blocks:
        leaves.add(eq)
        ts = []
        for i, c in coords:
            txt, p = coord_text(c)
            leaves.add(c)
            if p is not None:
                extra.append(p)
            ts.append(f'W {i} * {txt}')
        parts.append(f'σ (.n {eq}) * (σ (.n {BETA}) + (' + ' + '.join(ts) + '))')
    if pub:
        leaves |= set(pub)
        parts.append(f'σ (.n {pub[0]}) * σ (.n {pub[1]})')
    stmt = wrap([x + ' +' for x in parts[:-1]] + [parts[-1]], f'σ (.n {fw}) = ', '      ')
    return total_lemma(name, (doc, stmt), fw, leaves, extra=extra), blocks


def gen_rest():
    # ---- PushFw: the push side's framework accumulator ----
    fwP, blocksP = fw_lemma('vt_push_fw', "The push side's framework accumulator.", fw0)
    write('PushFw', "`verify_tables`' push side's framework blocks: their fingerprints' accumulator and the\n  bytecode share's public term.",
          'Guest.Functions.Tables.VerifyTables.PushPad',
          "# The push side's framework blocks\n\n`vt_push_fw`: the accumulator after the framework blocks is\n`Σ_f eq_f·(β + Σ_i w_i·coord_i)`, the bytecode block's public slots left out, plus\n`public_eq·S`. " + FW_NOTE,
          fwP, ('NormNum', 'Ring'))
    # ---- PullTotal ----
    fwQ, _ = fw_lemma('vt_pull_fw', "The pull side's framework accumulator.", fw1)
    # the pull side's running selector sum, over the push side's copies
    D2 = defs(def_pos(sel1, 'copy') - 200, def_pos(sel1, 'copy'))
    fweqs = [eq for eq, _ in blocksP]
    copies = fweqs + [c for _, _, c, _ in push_data]
    sumQ = total_lemma('vt_pull_sel', ("The pull side's selector sum: the push blocks' copies.",
        f'σ (.n {sel1}) = ' + ' + '.join(f'σ (.n {e})' for e in fweqs) + ' +\n'
        '      (vtPushPadData.map fun x ↦ σ (.n x.2.2.1)).sum'), sel1, set(copies), d=D2,
        extra_rw='  simp only [vtPushPadData, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]\n',
        hyp='{rd : Reader} {σ : Val} (h : VtP rd σ)')
    tot = cone(pull_total, {fw1, pad0, sel1, leaf1}, set())
    totQ = (f'''/-- **The pull side's total.** -/
theorem vt_pull_total {{rd : Reader}} {{σ : Val}} (h : VtP rd σ) :
    σ (.n {pull_total}) = σ (.n {fw1}) + σ (.n {pad0}) + (1 + σ (.n {sel1})) + σ (.n {leaf1}) := by
''' + '\n'.join(f'  have a{p} := h.atomAt {p} {atom_text(p)} (by decide +kernel)' for p in sorted(tot)) +
        '\n  simp only [Atom.Holds] at ' + ' '.join(f'a{p}' for p in sorted(tot)) +
        '\n  rw [' + ', '.join(f'a{p}' for p in sorted(tot, reverse=True)) + ', word_one]\n')
    write('PullTotal', "`verify_tables`' pull side total: its framework blocks' fingerprints (with the final memory and\n  bytecode counts), the push side's padding sum, the selector sum and the GKR pull value.",
          'Guest.Functions.Tables.VerifyTables.PushFw',
          "# The pull side's total\n\nThe pull side's blocks mirror the push side's: their eq weights are the push blocks' copies, and\ntheir padding sum is the push side's. `vt_pull_total`: `bus_table_total[PULL]`. " + FW_NOTE,
          '\n'.join([fwQ, sumQ, totQ]), ('NormNum', 'Ring'))
    # ---- CountTotal ----
    leavesC = {c for _, _, c, _ in count_data} | set(PW)
    body = ['/-- The count side\'s blocks: block, table, copy value, no padding terms. -/\ndef vtCountPadData : List (ℕ × ℕ × ℕ × List (ℕ × ℕ)) :=\n' + data_lit(count_data) + '\n']
    HC = '{rd : Reader} {σ : Val} (h : VtP rd σ) (W : ℕ → E)'
    body += subtotal_lemmas('vt_countPadT', count_data, count_subs, '1', leavesC, hyp=HC)
    subsC = {count_subs[t] for t in range(NT)}
    body.append(total_lemma('vt_count_pad', ("The count side's padding sum.",
        f'σ (.n {pad2}) = vtPadSum (fun c ↦ σ (.n c)) (fun t ↦ σ (.n (vtPadV t))) W 1 vtCountPadData'),
        pad2, subsC | set(PW),
        extra_rw='  simp only [vtPadSum, vtPadV]\n' + wrap(
            [f'← vt_countPadT{t} h W,' for t in range(NT - 1)] + [f'← vt_countPadT{NT - 1} h W]'],
            '  rw [', '    ') + '\n', close='', hyp=HC))
    tot = cone(count_total, {pad2, sel2, leaf2}, set())
    body.append(f'''/-- **The count side's total.** -/
theorem vt_count_total {{rd : Reader}} {{σ : Val}} (h : VtP rd σ) :
    σ (.n {count_total}) = σ (.n {pad2}) + (1 + σ (.n {sel2})) + σ (.n {leaf2}) := by
''' + '\n'.join(f'  have a{p} := h.atomAt {p} {atom_text(p)} (by decide +kernel)' for p in sorted(tot)) +
        '\n  simp only [Atom.Holds] at ' + ' '.join(f'a{p}' for p in sorted(tot)) +
        '\n  rw [' + ', '.join(f'a{p}' for p in sorted(tot, reverse=True)) + ', word_one]\n')
    body.append(f'''/-- The count side's selector sum is the running sum's copy. -/
theorem vt_count_sel {{rd : Reader}} {{σ : Val}} (h : VtP rd σ) : σ (.n {sel2}) = σ (.n {SEL2_SRC}) := by
  have a := h.atomAt {SEL2_POS} {atom_text(SEL2_POS)} (by decide +kernel)
  simpa only [Atom.Holds] using a
''')
    write('CountTotal', "`verify_tables`' count side total: the padding sum over its blocks (counts alone, at `β = 0`),\n  the selector sum and the GKR count value.",
          'Guest.Functions.Tables.VerifyTables.PullTotal',
          "# The count side's total\n\n`vtCountPadData` lists the count side's blocks with their table and copy. `vt_count_total`:\n`bus_table_total[COUNT]` is the padding sum, `1 + selector_sum` and the GKR count value.",
          '\n'.join(body), ('Ring',))

if __name__ == '__main__':
    gen_rest()
