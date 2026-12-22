"""Drafts the contracts of functions that have none (`sigc.py`'s list), by the inference (`infer.py`): a tool for
writing a rule file's `CONTRACTS`, outside the regeneration. Nothing it prints is trusted: `sigc.py` takes a contract
from a rule file or `CoreMode/Sig/`, and the core route's checks decide it.

Bottom-up over the call graph, each function without a contract is inferred at its callees' contracts (those given, or
the drafts before it, each translated as `callc.py` translates a callee's, `fitB`), its signature re-inferred until
stable, and rendered as the fields of a `Mode.Sig` past its entry (`sigseed.py`'s literals). What the inference states
that a `Mode.Sig` cannot (a ghost slot, a word known at a cell, an equation at return) is dropped and listed, with the
reads no rule witnesses and the residuals used: a function with any needs its rule file written by hand.

usage (from formal/Proofs/lean_vm): python3 -I scripts/core-mode/sigdraft.py [--only NAME,..] [--write FILE] [--why]
  --only   draft these functions (stable names) and the functions without a contract they call
  --write  the drafts as a Python literal `{stable name: fields}`, for a rule file to load or a person to read
  --why    each function's dropped facts, uncovered reads and residuals"""
import collections, os, pprint, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.append(os.path.join(HERE, '..'))
sys.setrecursionlimit(100000)
import infer as I  # noqa: E402
sys.modules.setdefault('infer', I)
import compiled as C  # noqa: E402
import callc  # noqa: E402
import route  # noqa: E402
import sigc  # noqa: E402
import sigseed as SS  # noqa: E402

CORE, STABLE = I.CORE, I.STABLE
# the features the drafts are inferred under: the pass's own format and what a `Mode.Sig` states
FEATS = {'dup', 'join', 'hv', 'cond', 'retM', 'ptr', 'callIfR', 'idx', 'ptsrun', 'armblock', 'chain', 'armsub',
         'hintrun', 'div', 'fa', 'lts', 'pfr', 'armx', 'retP', 'ptsread', 'ptsrun-long', 'asm', 'wrap'}


def need():
    """The functions without a contract: neither in a rule file nor written with the frame layout's cells and some
    fact (a keep-going placeholder states none)."""
    D = C.code()
    old = sigc.written()
    out = []
    for n, f in D['fns'].items():
        k = f['ns']
        if k in sigc.SEEDS:
            continue
        if k in old and sigc.layout_ok(old[k], D['fsig'][f['entry']]):
            parts = C.split_top(old[k])
            if any(p != '[]' for i, p in enumerate(parts) if i not in (0, 1, 5)):
                continue
        out.append(k)
    return sorted(out)


def calls_of(body):
    out = []
    for s in I.stmts(body):
        if s[0] == 'call':
            out.append((s[1], len(s[2]), len(s[3])))
        elif s[0] == 'callIf':
            out.append((s[2], len(s[3]), 0))
        elif s[0] == 'dispatch':
            out += [(f, len(s[3]), len(s[4])) for f in s[2]]
    return out


class Drop(Exception):
    pass


def cell_lit(c, np, rets, ent):
    """A cell `(bases, off)` over parameters (and returned words, slots `np + j`) as a mode product."""
    bs = []
    for b, e in c[0]:
        if b < np:
            bs.append((2 + b, e))
        elif rets is not None and b - np < len(rets):
            bs.append((rets[b - np], e))
        else:
            raise Drop('base %r' % (b,))
    if not 0 <= c[1] < 2 ** 62:
        raise Drop('offset %d' % c[1])
    return SS.cell(c[1], bs)


def bound_lit(b, np):
    if not b[0]:
        return SS.num(b[1])
    if len(b[0]) == 1 and b[0][0][1] == 1 and b[0][0][0] < np and 0 <= b[1] < 2 ** 28:
        return SS.ex(2 + b[0][0][0], b[1])
    raise Drop('bound %r' % (b,))


def run_lit(r, np, rets, ent):
    Q, S, lo, hi = r
    return SS.run(cell_lit(Q, np, rets, ent), bound_lit(lo, np), bound_lit(hi, np), S, 0)


def render(k, G, P):
    """The fields of `k`'s `Mode.Sig` past its entry from its inferred signature, and what was dropped."""
    D = C.code()
    f = next(f for f in D['fns'].values() if f['ns'] == k)
    ent, slf, rets = D['fsig'][f['entry']]
    np = len(CORE[STABLE.get(k, k)][0])
    loop = STABLE.get(k, k) in I.IS_LOOP
    dropped = []

    def each(xs, fn, what):
        out = []
        for x in xs:
            try:
                out.append(fn(x))
            except Drop as e:
                dropped.append('%s %s' % (what, e))
        return out
    pre = each(G.pre, lambda c: cell_lit(c, np, None, ent), 'pre')
    # a pointer fact at entry: the cells past the word at a parameter's cell (`CoreMode.hpOf`)
    for c, offs in G.preP:
        if len(c[0]) == 1 and c[0][0][1] == 1 and c[0][0][0] < np:
            pre += ['⟨0, %d, [((.hp %d %d), 1)]⟩' % (o, 2 + c[0][0][0], c[1]) for o in sorted(offs)]
        else:
            dropped.append('preP %r' % (c,))
    preR = each(G.preR, lambda r: run_lit(r, np, None, ent), 'preR')
    term = each(G.term, lambda t: SS.lt(bound_lit(t[0], np), bound_lit(t[1], np)), 'term')
    post = each(G.post, lambda c: cell_lit(c, np, rets, ent), 'post')
    for c, offs in G.postP:
        if len(c[0]) == 1 and c[0][0][1] == 1 and c[0][0][0] < np:
            post += ['⟨0, %d, [((.hp %d %d), 1)]⟩' % (o, 2 + c[0][0][0], c[1]) for o in sorted(offs)]
        else:
            dropped.append('postP %r' % (c,))
    # a returned pointer's cells
    for j, offs in sorted(G.retP.items()):
        if j < len(rets):
            post += [SS.cell(o, [(rets[j], 1)]) for o in sorted(offs) if SS.cell(o, [(rets[j], 1)]) not in post]
    runs = each(G.postR, lambda r: run_lit(r, np, rets, ent), 'postR')
    preP = each(G.prePR, lambda p: SS.prun(run_lit(p[0], np, None, ent), p[1]), 'prePR')
    postP = each(G.postPR, lambda p: SS.prun(run_lit(p[0], np, rets, ent), p[1]), 'postPR')
    retV = []
    for j, m in sorted(G.retM.items()):
        try:
            if j < len(rets) and rets[j] == 2 + np + j:
                retV.append('(%d, %s)' % (rets[j], cell_lit(m, np, None, ent)))
        except Drop as e:
            dropped.append('retM %s' % e)
    for name in ('ghosts', 'postV', 'postIn', 'retEq', 'postQ'):
        if getattr(G, name):
            dropped.append('%s x%d' % (name, len(getattr(G, name))))
    text = SS.sig(ent, slf, rets, pre=pre, preR=preR, term=term, post=post,
                  postR=[] if loop else runs, postL=runs if loop else [],
                  preP=preP, postP=[] if loop else postP, postLP=postP if loop else [], retV=retV)
    return text, dropped


def draft(only=None):
    I.F.clear()
    I.F.update(FEATS)
    S = dict(route.sigs())
    todo = set(need())
    if only:
        want, seen = list(only), set()
        while want:
            k = want.pop()
            if k in seen:
                continue
            seen.add(k)
            want += [STABLE.get(f, f) for f, _, _ in calls_of(CORE[STABLE.get(k, k)][1])
                     if STABLE.get(f, f) in todo and STABLE.get(f, f) != k]
        todo &= seen
    order = [k for k in I.ORDER if k in todo]
    out, notes = {}, {}
    for k in order:
        params, body = CORE[k]
        I.SIGS.clear()
        bad = []
        for f, na, nr in calls_of(body):
            g = STABLE.get(f, f)
            if g == k:
                continue
            Gf = S.get(g) or S.get(f)
            try:
                I.SIGS[I.callee(f)] = callc.callee_sig(Gf, na, nr, postq=True, ext=g not in I.IS_LOOP)
            except Exception as e:  # a callee whose contract does not translate: its facts are not the caller's
                bad.append('callee %s: %s' % (g, e))
                I.SIGS[I.callee(f)] = I.Sig(na)
        callc.CORE_BODY['body'] = body
        callc.CORE_BODY['k'] = k
        try:
            P = I.infer(k)
        except Exception as e:
            notes[k] = bad + ['inference fails: %r' % (e,)]
            continue
        G = I.SIGS[k]
        text, dropped = render(k, G, P)
        out[k] = text
        res = sorted(map(str, getattr(P, 'res', ())))
        unc = [str(u)[:160] for u in getattr(P, 'unc', ())]
        notes[k] = bad + dropped + ['uncovered ' + u for u in unc[:4]] + ['residual ' + r[:160] for r in res[:6]]
        # the callers read the draft as `sigc.py` would write it
        parts = C.split_top(text)
        S[k] = dict(pc=0, **{n: C.parse(v) for n, v in zip(route.FIELDS[1:], parts)})
    return out, notes


def main(argv):
    only = set(argv[argv.index('--only') + 1].split(',')) if '--only' in argv else None
    out, notes = draft(only)
    clean = sorted(k for k in out if not notes.get(k))
    print('sigdraft: %d functions drafted, %d with nothing dropped, uncovered or residual' % (len(out), len(clean)))
    if '--why' in argv:
        for k in sorted(notes):
            if notes[k]:
                print(k)
                for n in notes[k]:
                    print('   ', n)
    if '--write' in argv:
        path = argv[argv.index('--write') + 1]
        with open(path, 'w', encoding='utf-8') as f:
            f.write('DRAFTS = ' + pprint.pformat(out, width=120000) + '\nNOTES = ' + pprint.pformat(notes, width=200)
                    + '\n')
        print('wrote', path)


if __name__ == '__main__':
    main(sys.argv[1:])
