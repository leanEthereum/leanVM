"""Writes `Guest/CoreMode/Gen/AnyLink.lean` and `AnyLinkOk.lean`: the callees of
`child_claim_list_any` that read its entries table (`Res.anyLink`: each callee with the positions of the
caller's entries parameter and bound quotient among its call's arguments), the callers' check over the whole
program (from the ranges `down.py` checks, `Gen/Down{k}.lean`), and the link's checks (`EndExec.LinkOk`, `anyLink_ok`). The callees are those every call
site of the caller passes both its entries parameter and its bound's quotient, read off its core IR
(`Pack/*/Core.lean`) alone: the core route's `glOk` links their caller's cells.
`--check` writes nothing and fails when a file differs.
Usage: python3 -I scripts/core-mode/anylink.py [--check]"""
import sys, os, re

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.append(os.path.join(HERE, '..'))
import genfiles  # noqa: E402
import coreir
import resgen
import coredata
from compiled import BD  # noqa: E402

ROOT = os.path.normpath(os.path.join(HERE, '..', '..', 'LeanVM', 'Guest'))
OUT = os.path.join(ROOT, 'CoreMode', 'Gen')
# the caller: its stable name, its entries and bound parameters
import fnrules  # noqa: E402
_ORIGINS = sorted(fnrules.table('ANY_ORIGIN') or ())
if len(_ORIGINS) != 1:
    genfiles.keep_going('anylink: not one caller (ANY_ORIGIN) but %r' % _ORIGINS)
    sys.exit(0)
ORIGIN, = _ORIGINS
UE, UL = (fnrules.param(ORIGIN, p) for p in fnrules.table('ANY_PARAMS')[ORIGIN])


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


def link():
    """The callees `(stable name, kE, kL)`, the bound quotient `w` and the constant `c`."""
    stable = names()
    params, body, _ = coreir.BD.core_fn(coreir.BD.core_texts()[ORIGIN])
    uE, uL = params[UE], params[UL]
    (w, c), = {(a[2], a[3]) for a in atoms(body, []) if a[0] == 'mul' and a[1] == uL}
    by = {}
    for f, args in sites(body, []): by.setdefault(f, []).append(args)
    fams = []
    for f in sorted(by, key=lambda f: stable.get(f, f)):
        if not all(uE in a and w in a for a in by[f]): continue
        ks = {(a.index(uE), a.index(w)) for a in by[f]}
        assert len(ks) == 1, (f, ks)
        fams.append((stable.get(f, f),) + ks.pop())
    return fams, w, c


header = genfiles.header('core-mode/anylink.py')


def render():
    fams, w, c = link(); files = {}
    ranges = resgen.down_ranges()
    mod = 'LeanVM.Guest.CoreMode.Gen.AnyLink'
    t = [header(mod, 'The callees reading `child_claim_list_any`\'s entries table.')]
    t.append('public import LeanVM.Guest.CoreMode.Fam.LinkDefs\n\nnamespace LeanVM.Guest.Res\n\nopen LeanVM.Core LeanVM.Guest\n\n'
             '@[expose] public section\n\n/-- **The callees reading `child_claim_list_any`\'s entries table.** -/\n'
             'noncomputable def anyLink : Link := ⟨[\n  %s],\n  fn_idx%% «%s», .n %d, .n %d, .n %d, .n %d⟩\n\n'
             'end\n\nend LeanVM.Guest.Res\n' % (',\n  '.join('(fn_idx%% «%s», %d, %d)' % F for F in fams),
                                                ORIGIN, UE, UL, w, c))
    files[mod] = ''.join(t)
    mod = 'LeanVM.Guest.CoreMode.Gen.AnyLinkOk'
    t = [header(mod, '`anyLink`\'s checks.')]
    t.append(''.join('public import %s\n' % m for m in resgen.down_mods()))
    t.append('public import LeanVM.Guest.CoreMode.Fam.ResA\n\n'
             'namespace LeanVM.Guest.EndExec\n\nopen LeanVM.Core LeanVM.Guest LeanVM.Guest.Res LeanVM.Core.Memory LeanVM.Guest.Memory\n\n'
             'public section\n\n')
    app = 'anyCallers_0'
    for a, m in ranges[1:]: app = '(%s.append anyCallers_%d)' % (app, a)
    t.append('/-- **The callers\' check of `anyLink`, every function.** -/\n'
             'theorem anyCallers_all : RangeOk (fun _ fn => callersB anyLink fn) 0 coreProgram.length := by\n'
             '  have h := %s\n  rw [coreProgram_length]\n  exact h\n\n' % app)
    t.append('/-- **`anyLink`\'s checks.** -/\n'
             'theorem anyLink_ok : LinkOk anyLink where\n'
             '  idx := by decide +kernel\n'
             '  origin := by decide +kernel\n'
             '  fams := List.all_eq_true.mp (show anyLink.fams.all calleeB = true by decide +kernel)\n'
             '  callers := rangeOk_all anyCallers_all\n'
             '  main := fun F hF ↦ of_decide_eq_true (List.all_eq_true.mp\n'
             '    (show anyLink.fams.all (fun F ↦ decide (F.1 ≠ %d)) = true by decide +kernel) F hF)\n\n'
             'end\n\nend LeanVM.Guest.EndExec\n' % BD.fn_id('main'))
    files[mod] = ''.join(t)
    return files


def path(mod):
    return os.path.join(ROOT, *mod.split('.')[2:]) + '.lean'


def main(argv):
    check = '--check' in argv
    files = {path(m): text for m, text in render().items()}
    stale = genfiles.sync(files, (), check)
    print('anylink: %d files, %d stale%s' % (len(files), len(stale), (': ' + ', '.join(stale)) if stale else ''))
    return 1 if check and stale else 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
