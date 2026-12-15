# usage: python3 -I gensort.py  — writes Tables/Vt/SortT.lean (verify_tables' block-group
# certification) from vt_ir.txt (dump.py).
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import re
from symev import IR, parse_atom, VT_LEAN, wtxt
from vtconst import KB, P, arr, const

def atom(p): return parse_atom(IR[p])

GSTART = arr('BLOCK_GROUP_START')
SGS = arr('SIDE_GROUP_START')
SQ = P['g_squares']
COUNT_SIDE = const('COUNT_SIDE')
SIDES = (0, COUNT_SIDE)  # the sides with offsets: push, count
# the four buffers the body allocates first: `group_key`, `group_size`, `group_base`, `group_order`
GK, GS, GB, GO = [int(m.group(1)) for p in sorted(IR)[:20]
                  for m in [re.match(r'\.atom \(\.hint \(\.alloc \(\.n (\d+)\) \d+\)\)$', IR[p])] if m][:4]
RKAT, STAT = const('RANK_KEYS_AT'), const('SIDE_TAB_AT')
NGRP, RKB = const('N_BLOCK_GROUPS'), const('RANK_KEY_BOUND')
GIS = [gi for s in SIDES for gi in range(SGS[s], SGS[s + 1])]  # the groups with offsets, in order
NPUSH = SGS[1] - SGS[0]


def rank0(s):
    """Side `s`'s first rank: its position and first value (the load of `group_order[SGS[s]]`)."""
    ps = [p for p in sorted(IR) if re.match(r'\.atom \(\.load \(\.n \d+\) \(\.n %d\) %d\)$' % (GO, SGS[s]), IR[p])]
    assert len(ps) == 1, (s, ps)
    return ps[0], atom(ps[0])[1][0]


# The groups' key and size statements, from `lo` to `hi`, each ending in its store into `group_key` or `group_size`.
def group_segs(lo, hi):
    out = []; cur = []
    for p in range(lo, hi + 1):
        a = atom(p); cur.append((p, a))
        if a and a[0] == 'load' and a[1][1] in (GK, GS):
            out.append(cur); cur = []
    assert not cur
    return out

def lean_atom(a):
    op, args = a
    if op in ('mul', 'add'): return f'.{op} (.n {args[0]}) (.n {args[1]}) (.n {args[2]})'
    if op == 'load': return f'.load (.n {args[0]}) (.n {args[1]}) {args[2]}'
    if op == 'const': return f'.const (.n {args[0]}) ({wtxt(args[1])})'
    raise ValueError(a)

def group_lemma(gi, key, size):
    b0 = GSTART[gi]; ln = GSTART[gi + 1] - b0
    L = []
    hs = []
    def have(name, p, a):
        L.append(f'  have {name} := h.atomAt {p} ({lean_atom(a)}) (by decide +kernel)'); hs.append(name)
    for i, (p, a) in enumerate(key): have(f'k{i}', p, a)
    for i, (p, a) in enumerate(size): have(f's{i}', p, a)
    L.append(f'  simp only [Atom.Holds] at {" ".join(hs)}')
    adj = key[0][1][0] == 'const'
    if adj:
        # const c g^adj; mul kv kb c; mul a g_squares kv; load rk a RANK_KEYS_AT; const w W; mul key rk w; load key GK gi
        (_, c), (_, mkv), (_, ma), (_, lrk), (_, cw), (_, mk), (_, lk) = key
        b0 = GSTART[gi]; src, adj_ = arr('BLOCK_KAPPA_SRC')[b0], arr('BLOCK_KAPPA_ADJ')[b0]
        assert mkv[1][1:] == [KB[src], c[1][0]] and c[1][1] == (2 ** adj_, 0), (gi, key)
        kx = f'σ (.n {KB[src]}) * gen ^ {adj_}'; kv = mkv[1][0]
        rkv = lrk[1][0]; keyv = mk[1][0]
        L.append(f'  have hkv : σ (.n {kv}) = {kx} := by rw [k1, k0, show ({c[1][1][0]} : ℕ) = 2 ^ {adj_} by norm_num, word_two_pow (by norm_num)]')
        rkfact = f'by rw [← hkv, ← k2]; exact k3'
        keyeq = f'by rw [k5, k4, mul_assoc, vt_wInv (by decide +kernel), mul_one]'
        keyst = 'k6'
    else:
        kv = key[0][1][1][2]; kx = f'σ (.n {kv}) * gen ^ 0'
        rkv = key[1][1][1][0]
        if len(key) == 3:
            keyv = rkv; keyeq = 'by rw [pow_zero, mul_one]'; keyst = 'k2'
        else:
            keyv = key[3][1][1][0]
            keyeq = 'by rw [k3, k2, mul_assoc, vt_wInv (by decide +kernel), mul_one]'; keyst = 'k4'
        rkfact = 'by rw [pow_zero, mul_one, ← k0]; exact k1'
    # size: mul a 12 kv; load sq a 0; chain; load last 34 gi
    sqv = size[1][1][1][0]
    chain = size[2:-1]
    szv = size[-1][1][1][0]
    sqfact = 'by rw [pow_zero, mul_one, ← s0]; exact s1' if not adj else 'by rw [← hkv, ← s0]; exact s1'
    rws = ', '.join(f's{i}' for i in range(len(size) - 2, 1, -1))
    szeq = f'by rw [{rws}]; ring' if chain else 'by rw [pow_one]'
    L.append(f'  exact ⟨σ (.n {keyv}), σ (.n {rkv}), σ (.n {szv}), σ (.n {sqv}), {keyst}, {rkfact},\n'
             f'    {keyeq}, s{len(size) - 1}, {sqfact}, {szeq}⟩')
    head = (f'theorem vt_grp{gi} {{rd : Reader}} {{σ : Val}} (h : VtH rd σ) :\n'
            f'    VtGrpFacts rd σ {gi} ({kx}) {b0} {ln} := by')
    return head + '\n' + '\n'.join(L), kx

def block_segs(lo, n):
    """`n` groups' block-offset statements from `lo`, and the position after them."""
    out = []; p = lo
    while len(out) < n:
        a0, a1, a2 = atom(p), atom(p + 1), atom(p + 2)
        assert a0[0] == 'mul' and a0[1][1] == SQ and a1[0] == 'load' and a2[0] == 'load' and a2[1][1] == GB, (p, IR[p])
        kv = a0[1][2]; off = a1[1][2]; bv = a2[1][0]; gi = a2[1][2]
        assert a0[1][0] == bv - 2 and a1[1][0] == bv - 1 and a1[1][1] == bv - 2
        ln = GSTART[gi + 1] - GSTART[gi]
        for i in range(ln - 1):
            m = atom(p + 3 + i); assert m == ('mul', [bv + 1 + i, bv + i, bv - 1]), (p, i, m)
        out.append((p, gi, kv, off, bv, ln)); p += 2 + ln
    return out, p

HDR = '''/-
  LeanVM.Guest.B1.Tables.Vt.SortT

  The templates of `verify_tables`' block-group certification, checked against the body by kernel
  evaluation. Generated by `scripts/b1c-vt/gensort.py`.
-/

module

public import LeanVM.Guest.B1.Tables.Vt.Base
public import LeanVM.Guest.B1.Tables.InterfaceP
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The block certification's statements

* `vt_grp{gi}`: block group `gi`'s rank key and size (`VtGrpFacts`), push groups `@PG@` and
  count groups `@CG@`;
* `vtRank0T v R s`, `vtRankT v R s pk gin`: rank `R` of side `s`'s certification, its values from
  `v`; a side's first rank (no comparison), the others comparing their key with the previous
  rank's `pk` and writing the running offset `gin` as the group's base;
* `vtBoffT kv off gi bv len`: group `gi`'s blocks' offsets, `block_off[b0] = group_base[gi]` then
  one step `g_squares[κ]` a block.

The push side's ranks sit at statement `@PP0@` (values from `@PV0@`), the count side's at `@CP0@` (from
`@CV0@`); rank `r ≥ 1` is `13 + 18 (r - 1)` statements on and its values `13 + 20 (r - 1)` on.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.Verifier

@[expose] public section

/-- `g^(-1)`, as the data writes it. -/
abbrev vtWInvGen : E := word 9223372036854775821 0

/-- `g^(N_BLOCK_GROUPS - 1)` and `g^(RANK_KEY_BOUND - 1)`, the ranks' range checks' bounds, as the data writes them. -/
abbrev vtWGrp : E := word @WG@ 0
abbrev vtWRank : E := word @WR@ 0

/-- The sides' first ranks: the push side's statement and first value, the count side's. -/
abbrev vtPushP0 : ℕ := @PP0@
abbrev vtPushV0 : ℕ := @PV0@
abbrev vtCountP0 : ℕ := @CP0@
abbrev vtCountV0 : ℕ := @CV0@

/-- A word inverting `g^b`. -/
theorem vt_wInv {W b : ℕ} (hW : K.ofBits W * Parameters.addressOfIndex b = 1) :
    word W 0 * gen ^ b = 1 := by
  rw [word_eOfNat, eOfNat, gen_pow_eq_ofK, ← ofK_mul, hW, ofK_one]

/-- Block group `gi` (first block `b0`, `len` blocks, log-size `κ` with `g^κ = kx`): its key
`rank_keys[κ]·g^(-b0)` and its size `g_squares[κ]^len`, stored at `g^gi`. -/
def VtGrpFacts (rd : Reader) (σ : Val) (gi : ℕ) (kx : E) (b0 len : ℕ) : Prop :=
  ∃ key rk sz sq : E, LoadHolds rd (σ (.n @GK@)) gi key ∧ LoadHolds rd (σ (.n @SQ@) * kx) @RKAT@ rk ∧
    key * gen ^ b0 = rk ∧ LoadHolds rd (σ (.n @GS@)) gi sz ∧ LoadHolds rd (σ (.n @SQ@) * kx) 0 sq ∧
    sz = sq ^ len

/-- Group index `k < @NG@`: the push side's groups `@PG@`, then the count side's `@CG@`. -/
def vtGi (k : ℕ) : ℕ := if k < @NPUSH@ then k else k + @CSHIFT@

/-- Group `k`'s first block, its length, its `kappa_base` variable and adjustment. -/
def vtB0 (k : ℕ) : ℕ := blockGroupStart.getD (vtGi k) 0
def vtLen (k : ℕ) : ℕ := blockGroupStart.getD (vtGi k + 1) 0 - vtB0 k
def vtKv (k : ℕ) : ℕ := @KB0@ + blockKappaSrc.getD (vtB0 k) 0
def vtAdj (k : ℕ) : ℕ := blockKappaAdj (vtB0 k)

/-- A side's first rank. -/
def vtRank0T (v R s : ℕ) : List Stmt :=
  [.atom (.load (.n v) (.n @GO@) R), .atom (.const (.n (v + 1)) vtWGrp),
    .atom (.rangeCheck (.n v) (.n (v + 2)) (.n (v + 3)) (.n (v + 4)) (.n (v + 1))),
    .atom (.const (.n (v + 5)) (word s 0)), .atom (.mul (.n (v + 6)) (.n @SQ@) (.n v)),
    .atom (.load (.n (v + 5)) (.n (v + 6)) @STAT@), .atom (.mul (.n (v + 7)) (.n @GK@) (.n v)),
    .atom (.load (.n (v + 8)) (.n (v + 7)) 0), .atom (.const (.n (v + 9)) (word 1 0)),
    .atom (.mul (.n (v + 10)) (.n @GB@) (.n v)), .atom (.load (.n (v + 9)) (.n (v + 10)) 0),
    .atom (.mul (.n (v + 11)) (.n @GS@) (.n v)), .atom (.load (.n (v + 12)) (.n (v + 11)) 0)]

/-- A later rank. -/
def vtRankT (v R s pk gin : ℕ) : List Stmt :=
  [.atom (.load (.n v) (.n @GO@) R), .atom (.const (.n (v + 1)) vtWGrp),
    .atom (.rangeCheck (.n v) (.n (v + 2)) (.n (v + 3)) (.n (v + 4)) (.n (v + 1))),
    .atom (.const (.n (v + 5)) (word s 0)), .atom (.mul (.n (v + 6)) (.n @SQ@) (.n v)),
    .atom (.load (.n (v + 5)) (.n (v + 6)) @STAT@), .atom (.mul (.n (v + 7)) (.n @GK@) (.n v)),
    .atom (.load (.n (v + 8)) (.n (v + 7)) 0), .atom (.const (.n (v + 9)) vtWRank),
    .atom (.mul (.n pk) (.n (v + 10)) (.n (v + 8))), .atom (.const (.n (v + 11)) vtWInvGen),
    .atom (.mul (.n (v + 12)) (.n (v + 10)) (.n (v + 11))),
    .atom (.rangeCheck (.n (v + 12)) (.n (v + 13)) (.n (v + 14)) (.n (v + 15)) (.n (v + 9))),
    .atom (.mul (.n (v + 16)) (.n @GB@) (.n v)), .atom (.load (.n gin) (.n (v + 16)) 0),
    .atom (.mul (.n (v + 17)) (.n @GS@) (.n v)), .atom (.load (.n (v + 18)) (.n (v + 17)) 0),
    .atom (.mul (.n (v + 19)) (.n gin) (.n (v + 18)))]

/-- Rank `r`'s values, from the side's `v0`. -/
def vtRv (v0 r : ℕ) : ℕ := if r = 0 then v0 else v0 + 13 + 20 * (r - 1)

/-- The running offset rank `r` writes as its group's base. -/
def vtGin (v0 r : ℕ) : ℕ := if r = 0 then v0 + 9 else if r = 1 then v0 + 12 else vtRv v0 (r - 1) + 19

/-- Rank `r`'s template, `r ≥ 1`. -/
def vtRankAt (v0 R0 s r : ℕ) : List Stmt :=
  vtRankT (vtRv v0 r) (R0 + r) s (vtRv v0 (r - 1) + 8) (vtGin v0 r)

/-- Rank `r`'s first statement, from the side's `p0`. -/
def vtRp (p0 r : ℕ) : ℕ := if r = 0 then p0 else p0 + 13 + 18 * (r - 1)

/-- Group `gi`'s blocks' offsets: the step `g_squares[κ]` read through `kappa_g` at `off`, the
first block's offset the group's base, then one step a block. -/
def vtBoffT (kv off gi bv len : ℕ) : List Stmt :=
  [.atom (.mul (.n (bv - 2)) (.n @SQ@) (.n kv)), .atom (.load (.n (bv - 1)) (.n (bv - 2)) off),
    .atom (.load (.n bv) (.n @GB@) gi)] ++
  (List.range (len - 1)).map fun i ↦ .atom (.mul (.n (bv + 1 + i)) (.n (bv + i)) (.n (bv - 1)))

'''

def word_of(p):
    """The literal of the constant at statement `p`."""
    a = atom(p)
    assert a[0] == 'const' and a[1][1][1] == 0, (p, a)
    return a[1][1][0]


def layout(R):
    """The groups' key and size statements (`group_segs`) and block offsets (`block_segs`), push then count: the
    key and size statements end right before the side's ranks, the push side's start after the four allocations,
    the count side's after the push side's block offsets, which follow its ranks."""
    first = max(p for p in sorted(IR)[:20] if IR[p].startswith('.atom (.hint')) + 1
    push_bo = R[0][0] + 13 + 18 * (R[0][2] - 1)
    bs_push, nxt = block_segs(push_bo, NPUSH)
    gs = group_segs(first, R[0][0] - 1) + group_segs(nxt, R[COUNT_SIDE][0] - 1)
    cnt_bo = R[COUNT_SIDE][0] + 13 + 18 * (R[COUNT_SIDE][2] - 1)
    bs_count, _ = block_segs(cnt_bo, len(GIS) - NPUSH)
    return gs, bs_push + bs_count


def ranks():
    """Each side's ranks: their first position and value, and count."""
    R = {}
    for s in SIDES:
        p0, v0 = rank0(s)
        n = SGS[s + 1] - SGS[s]
        assert atom(p0) == ('load', [v0, GO, SGS[s]])
        for r in range(1, n):
            p = p0 + 13 + 18 * (r - 1); v = v0 + 13 + 20 * (r - 1)
            assert atom(p) == ('load', [v, GO, SGS[s] + r]), (p, atom(p))
        R[s] = (p0, v0, n)
    return R


def main():
    R = ranks()
    wg = word_of(R[0][0] + 1)
    wr = word_of(R[0][0] + 13 + 8)
    gs, bs = layout(R)
    out = [HDR]
    kxs = {}
    for k, gi in enumerate(GIS):
        key, size = gs[2 * k], gs[2 * k + 1]
        assert key[-1][1] == ('load', [key[-1][1][1][0], GK, gi]) and size[-1][1][1][1:] == [GS, gi], (gi, key[-1], size[-1])
        txt, kx = group_lemma(gi, key, size); kxs[gi] = kx
        out.append(txt)
    assert [b[1] for b in bs] == GIS, [b[1] for b in bs]
    for k, (p, gi, kv, off, bv, ln) in enumerate(bs):
        assert ln == GSTART[gi + 1] - GSTART[gi]
    ng = len(GIS)
    rg = lambda lo, hi: f'{lo} .. {hi - 1}'
    sub = {'PG': rg(SGS[0], SGS[1]), 'CG': rg(SGS[COUNT_SIDE], SGS[COUNT_SIDE + 1]), 'NG': ng, 'NPUSH': NPUSH,
           'CSHIFT': SGS[COUNT_SIDE] - NPUSH, 'KB0': KB[0], 'GK': GK, 'GS': GS, 'GB': GB, 'GO': GO, 'SQ': SQ,
           'RKAT': RKAT, 'STAT': STAT, 'WG': wg, 'WR': wr, 'PP0': R[0][0], 'PV0': R[0][1],
           'CP0': R[COUNT_SIDE][0], 'CV0': R[COUNT_SIDE][1]}
    for k, v in sub.items():
        out[0] = out[0].replace(f'@{k}@', str(v))
    assert not re.search(r'@[A-Z0-9]+@', out[0]), re.findall(r'@[A-Z0-9]+@', out[0])
    pn, cn = R[0][2], R[COUNT_SIDE][2]
    out[0] += f"""theorem vtPush0_check :
    stmtsEqb (vtRank0T vtPushV0 {SGS[0]} 0) ((vtAt vtPushP0).take (vtRank0T vtPushV0 {SGS[0]} 0).length) = true := by
  decide +kernel

theorem vtCount0_check :
    stmtsEqb (vtRank0T vtCountV0 {SGS[COUNT_SIDE]} {COUNT_SIDE})
      ((vtAt vtCountP0).take (vtRank0T vtCountV0 {SGS[COUNT_SIDE]} {COUNT_SIDE}).length) = true := by
  decide +kernel

theorem vtPush_check : ∀ r < {pn}, 1 ≤ r →
    stmtsEqb (vtRankAt vtPushV0 {SGS[0]} 0 r) ((vtAt (vtRp vtPushP0 r)).take (vtRankAt vtPushV0 {SGS[0]} 0 r).length) =
      true := by
  decide +kernel

theorem vtCount_check : ∀ r < {cn}, 1 ≤ r →
    stmtsEqb (vtRankAt vtCountV0 {SGS[COUNT_SIDE]} {COUNT_SIDE} r)
      ((vtAt (vtRp vtCountP0 r)).take (vtRankAt vtCountV0 {SGS[COUNT_SIDE]} {COUNT_SIDE} r).length) = true := by
  decide +kernel"""
    out.append('/-- Each group\'s block-offset statements: position, `kappa_g`\'s variable, its load '
               'offset, the first block\'s variable. -/\n'
               'def vtBoffData : List (ℕ × ℕ × ℕ × ℕ) :=\n  [' +
               ', '.join(f'({p}, {kv}, {off}, {bv})' for (p, gi, kv, off, bv, ln) in bs) + ']')
    out.append(f'theorem vtBoff_check : ∀ k < {ng},\n'
               '    stmtsEqb (vtBoffT (vtBoffData.getD k default).2.1 (vtBoffData.getD k default).2.2.1 (vtGi k)\n'
               '      (vtBoffData.getD k default).2.2.2 (vtLen k))\n'
               '      ((vtAt (vtBoffData.getD k default).1).take (vtBoffT (vtBoffData.getD k default).2.1\n'
               '        (vtBoffData.getD k default).2.2.1 (vtGi k) (vtBoffData.getD k default).2.2.2 (vtLen k)).length) =\n'
               '      true := by\n  decide +kernel')
    out.append(f'theorem vtBoffData_kv : ∀ k < {ng}, (vtBoffData.getD k default).2.1 = vtKv k ∧\n'
               '    (vtBoffData.getD k default).2.2.1 = vtAdj k ∧ 2 ≤ (vtBoffData.getD k default).2.2.2 := by\n  decide')
    out.append(f'theorem vt_grps {{rd : Reader}} {{σ : Val}} (h : VtH rd σ) : ∀ k < {ng},\n'
               '    VtGrpFacts rd σ (vtGi k) (σ (.n (vtKv k)) * gen ^ vtAdj k) (vtB0 k) (vtLen k) := by\n'
               '  intro k hk\n  interval_cases k\n' +
               '\n'.join(f'  · exact vt_grp{gi} h' for gi in GIS))
    out.append('end\nend LeanVM.Guest.B1.Tables\n')
    open(os.path.join(VT_LEAN, 'SortT.lean'), 'w').write('\n\n'.join(out))
    print('groups', len(gs) // 2, 'block segs', [(b[1], b[4]) for b in bs])

if __name__ == '__main__':
    main()
