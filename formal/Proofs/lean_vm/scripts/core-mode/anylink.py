"""Writes `Guest/CoreMode/Gen/AnyLink.lean` and `AnyLinkOk.lean`: for each specialization of `child_claim_list_any`
(its rule file's `ANY_ORIGIN`, one an entry size), its callees that read its entries table (a link of `Res.anyLinks`:
each callee with the positions of the caller's entries parameter and bound quotient among its call's arguments), the
callers' check over the whole program (from the ranges `down.py` checks, `Gen/Down{k}.lean`), and the links' checks
(`EndExec.LinkOk`, `anyLinks_ok`). A link's callees are those every call site of its caller passes both its entries
parameter and its bound's quotient, read off its core IR (`Pack/*/Core.lean`) alone: the core route's `glOk` links
their caller's cells.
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
# the callers, by stable name, the larger entry size first
import fnrules  # noqa: E402
ORIGINS = sorted(fnrules.table('ANY_ORIGIN') or (), key=lambda k: [-x for x in fnrules.shapes(fnrules.src(k))[k]])
if not ORIGINS:
    genfiles.keep_going('anylink: no caller (ANY_ORIGIN)')
    sys.exit(0)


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
    """The link of the caller `origin`: the positions `UE`, `UL` of its entries and bound parameters, its callees
    `(stable name, kE, kL)`, the bound quotient `w` and the constant `c`."""
    stable = names()
    UE, UL = (fnrules.param(fnrules.src(origin), p) for p in fnrules.table('ANY_PARAMS')[origin])
    params, body, _ = coreir.BD.core_fn(coreir.BD.core_texts()[origin])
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
    return UE, UL, fams, w, c


header = genfiles.header('core-mode/anylink.py')


def render():
    links = [link(o) for o in ORIGINS]
    files = {}
    ranges = resgen.down_ranges()
    mod = 'LeanVM.Guest.CoreMode.Gen.AnyLink'
    t = [header(mod, 'The callees reading the entries table of `child_claim_list_any`, at each entry size.')]
    t.append('public import LeanVM.Guest.CoreMode.Fam.LinkDefs\n\nnamespace LeanVM.Guest.Res\n\n'
             'open LeanVM.Guest LeanVM.Guest.Core\n\n@[expose] public section\n\n')
    for i, (o, (UE, UL, fams, w, c)) in enumerate(zip(ORIGINS, links)):
        t.append('/-- **The callees reading `%s`\'s entries table.** -/\n'
                 'noncomputable def anyLink%d : Link := ⟨[\n  %s],\n  fn_idx%% «%s», .n %d, .n %d, .n %d, .n %d⟩\n\n'
                 % (o, i, ',\n  '.join('(fn_idx%% «%s», %d, %d)' % F for F in fams), o, UE, UL, w, c))
    t.append('/-- **The links of the callees reading an entries table**, one a specialization of '
             '`child_claim_list_any`. -/\n'
             'noncomputable def anyLinks : List Link := [%s]\n\nend\n\nend LeanVM.Guest.Res\n'
             % ', '.join('anyLink%d' % i for i in range(len(ORIGINS))))
    files[mod] = ''.join(t)
    mod = 'LeanVM.Guest.CoreMode.Gen.AnyLinkOk'
    t = [header(mod, '`anyLinks`\' checks.')]
    t.append(''.join('public import %s\n' % m for m in resgen.down_mods()))
    t.append('public import LeanVM.Guest.CoreMode.Fam.ResA\n\n'
             'namespace LeanVM.Guest.EndExec\n\nopen LeanVM.Guest LeanVM.Guest.Res LeanVM.Guest.Memory\n\n'
             'public section\n\n')
    app = 'anyCallers_0'
    for a, m in ranges[1:]: app = '(%s.append anyCallers_%d)' % (app, a)
    t.append('/-- **The callers\' check of `anyLinks`, every function.** -/\n'
             'theorem anyCallers_all : RangeOk (fun _ fn => callersL anyLinks fn) 0 coreProgram.length := by\n'
             '  have h := %s\n  rw [coreProgram_length]\n  exact h\n\n' % app)
    for i, o in enumerate(ORIGINS):
        t.append('/-- **The checks of `%s`\'s link.** -/\n'
                 'theorem anyLink%d_ok : LinkOk anyLink%d where\n'
                 '  idx := by decide +kernel\n'
                 '  origin := by decide +kernel\n'
                 '  fams := List.all_eq_true.mp (show anyLink%d.fams.all calleeB = true by decide +kernel)\n'
                 '  callers := fun fn hfn ↦ List.all_eq_true.mp (rangeOk_all anyCallers_all fn hfn) anyLink%d\n'
                 '    (by simp [anyLinks])\n'
                 '  main := fun F hF ↦ of_decide_eq_true (List.all_eq_true.mp\n'
                 '    (show anyLink%d.fams.all (fun F ↦ decide (F.1 ≠ %d)) = true by decide +kernel) F hF)\n\n'
                 % (o, i, i, i, i, i, BD.fn_id('main')))
    all_ok = 'fun _ h ↦ absurd h List.not_mem_nil'
    for i in reversed(range(len(ORIGINS))):
        all_ok = 'List.forall_mem_cons.mpr ⟨anyLink%d_ok, %s⟩' % (i, all_ok)
    t.append('/-- **`anyLinks`\' checks.** -/\ntheorem anyLinks_ok : ∀ L ∈ anyLinks, LinkOk L :=\n  %s\n\n'
             'end\n\nend LeanVM.Guest.EndExec\n' % all_ok)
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
