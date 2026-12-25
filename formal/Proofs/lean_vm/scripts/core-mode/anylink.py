"""The callees that read a `child_claim_list_any`'s entries table (`fams`), over its specializations (`ANY_ORIGIN`, one an
entry size): each callee with the positions of the caller's entries parameter and bound quotient among its call's
arguments. They are those every call site of the caller passes both, read off its core IR (`Pack/*/Core.lean`) alone;
`callc.gl_of` links their caller's cells."""
import sys, os

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.append(os.path.join(HERE, '..'))
import genfiles  # noqa: E402
import coreir
import coredata

ROOT = os.path.normpath(os.path.join(HERE, '..', '..', 'LeanVM', 'Guest'))
import fnrules  # noqa: E402


def names():
    """Each compiler name's stable name (`Data/NameStrings.lean`)."""
    return {c: s for s, c in coredata.name_strings(os.path.join(ROOT, 'Data'))[0]}


def sites(ss, out):
    """Every call site of a body, nested ones included: `(callee, args)`."""
    for s in ss:
        if s[0] == 'call': out.append((s[1], s[2]))
        elif s[0] == 'callIf': out.append((s[2], s[3]))
        elif s[0] == 'dispatch': out.extend((f, s[3]) for f in s[2])
        elif s[0] == 'ite': sites(s[2], out); sites(s[3], out)
        elif s[0] == 'match':
            for a in s[2]: sites(a, out)
    return out


def atoms(ss, out):
    for s in ss:
        if s[0] == 'a': out.append(s[1])
        elif s[0] == 'ite': atoms(s[2], out); atoms(s[3], out)
        elif s[0] == 'match':
            for a in s[2]: atoms(a, out)
    return out


def link(origin):
    """The callees `(stable name, kE, kL)` of the caller `origin` (its entries and bound parameters `ANY_PARAMS`)."""
    e, l = (fnrules.param(fnrules.src(origin), p) for p in fnrules.table('ANY_PARAMS')[origin])
    stable = names()
    params, body, _ = coreir.BD.core_fn(coreir.BD.core_texts()[origin])
    uE, uL = params[e], params[l]
    w, = {a[2] for a in atoms(body, []) if a[0] == 'mul' and a[1] == uL}
    by = {}
    for f, args in sites(body, []): by.setdefault(f, []).append(args)
    out = []
    for f in sorted(by, key=lambda f: stable.get(f, f)):
        if not all(uE in a and w in a for a in by[f]): continue
        ks = {(a.index(uE), a.index(w)) for a in by[f]}
        assert len(ks) == 1, (f, ks)
        out.append((stable.get(f, f),) + ks.pop())
    return out


def fams():
    """The callees `(stable name, kE, kL)` of every caller (`ANY_ORIGIN`)."""
    origins = sorted(fnrules.table('ANY_ORIGIN') or ())
    if not origins:
        genfiles.keep_going('anylink: no caller (ANY_ORIGIN)')
    out = [F for o in origins for F in link(o)]
    # `callc.gl_of` holds one link a callee
    assert len({f for f, _, _ in out}) == len(set(out)), out
    return sorted(set(out))
