"""The verified emitter's conformance on the guest: for every compiled function, the choices `gen.py` reads off its
code, replayed through the transcription of the Lean emitter (`emit.py`), against the code (`Emit.emitOk`), with the
jump-table slots (`tablesOk`) and freshness (`freshOk`). Prints the first mismatch of each function that fails and the
totals; exits non-zero on a failure. `regen-guest.sh` runs it within `packs.py`, which shares its checks.
A function with a `match` or dispatch selector whose bound neither its precondition nor a dominating range check gives
(`Emit.selOk`, tests 46 and 73), or a call whose callee's bound its arguments do not show (`Emit.preCallOk`), is
counted apart as uncovered: its code is still compared, the test set aside. `packs.py` fails on such a function.

Usage: python3 -I scripts/emit/conform.py [--quiet] [--fresh] [--only F ...] [--ctx N]"""
import collections
import os
import sys
import traceback

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import emit as E  # noqa: E402
import gen as G  # noqa: E402


def fmt_code(ins):
    return '%s %s' % (ins[0], ' '.join(str(x) for x in ins[1]))


def check(prog, k):
    """`(ok, instrs matched, detail)` for function `k`, computed once (`Prog.memo`)."""
    if ('check', k) not in prog.memo:
        prog.memo['check', k] = _check(prog, k)
    return prog.memo['check', k]


def _check(prog, k):
    D = prog.D
    params, body = D['core'][k]
    c = D['comp'][k]
    X = prog.ctx(k)
    code = c['code']
    try:
        sites, fp0 = G.choices(prog, k)
    except Exception as e:  # a site the generator cannot read: report where
        return False, 0, 'generator: %r\n%s' % (e, traceback.format_exc()[-1500:])
    st = E.run(X, params, body, c['locs'], sites, D['fs'][k], fp0, soft=True)
    out = st.out
    i = E.first_mismatch(X, code, out)
    tbl_bad = [(s, t) for s, t in st.tbl
               if (X.entry + t[1] if t[0] == 'pc' else X.entries.get(t[1])) != D['jt'].get(X.tbl_base + s)]
    if i is None and not tbl_bad:
        return True, len(code), (st.bad, st.local)
    if i is None:
        return False, len(code), 'tables: %s' % tbl_bad[:3]
    return False, i, (i, out, code)


def report(prog, names, quiet=False, ctxn=4):
    """Checks functions `names`, prints the first mismatch of each that fails (unless `quiet`) and the totals; `0` when
    every one conforms, else `1`."""
    D = prog.D
    nok = ninstr = nmatch = 0
    why = collections.Counter()
    fresh_bad = local = 0
    for k in names:
        ok, m, det = check(prog, k)
        n = D['comp'][k]['count']
        ninstr += n
        if ok:
            nok += 1
            nmatch += n
            fresh_bad += det[0] > 0
            local += det[1] > 0
            continue
        nmatch += m
        if isinstance(det, str):
            why[det.split(':')[0]] += 1
            if not quiet:
                print('== %s: %s' % (k, det))
            continue
        i, out, code = det
        e = out[i] if i < len(out) else 'END'
        cc = code[i] if i < len(code) else ('END', [])
        key = '%s/%s' % (e[0] if isinstance(e, tuple) else e, cc[0])
        if isinstance(e, tuple) and e[0] == 'fail':
            key = 'fail %d' % e[1]
        why[key] += 1
        if not quiet:
            print('== %s: first mismatch at %d of %d (%s)' % (k, i, n, key))
            for j in range(max(0, i - ctxn), min(max(len(out), len(code)), i + ctxn)):
                print('   %s %5d  code %-40s emit %s' % ('>' if j == i else ' ', j,
                                                         fmt_code(code[j]) if j < len(code) else '-',
                                                         out[j] if j < len(out) else '-'))
    print('functions %d of %d (%.1f%%), instructions before the first mismatch %d of %d (%.1f%%), '
          'fresh violations in %d, uncovered (selector or callee bound) %d'
          % (nok, len(names), 100 * nok / len(names), nmatch, ninstr, 100 * nmatch / ninstr, fresh_bad, local))
    for r, n in why.most_common():
        print('  %5d %s' % (n, r))
    return 0 if nok == len(names) else 1


def main(argv):
    quiet = '--quiet' in argv
    only = argv[argv.index('--only') + 1:] if '--only' in argv else None
    ctxn = int(argv[argv.index('--ctx') + 1]) if '--ctx' in argv else 4
    prog = G.Prog(G.load())
    return report(prog, only or order(prog), quiet, ctxn)


def order(prog):
    """Every compiled function, by entry."""
    D = prog.D
    return sorted(D['core'], key=lambda k: D['comp'][k]['entry'])


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
