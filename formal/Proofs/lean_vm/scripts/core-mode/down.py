"""Writes the facts carried to callees, every family checked over the whole program in one walk of each function's
body (`Res.downH`, `CoreMode/Fam/DownDefs.lean`) at its hints (`carrywit.py`): the nonzero facts' lists
(`Gen/CarryNzList.lean`, derived by `carry.py`), the tables of the families' lists (`CarryTab.lean`, `ExpCarryTab.lean`,
`DownTab.lean`), each range's walk (`Down{k}.lean`, `resgen.DOWN_RANGES`), which imports only definitions, and each
family's range theorems (`DownOk.lean`): the carried and nonzero facts (`Res.carryG`, `Res.carryNzG`), the exponent
bounds (`CoreMode.carryExpB`, its list from `termcall.py`), and the callers' checks of `termCallers`, `glCallers`,
`monoCallers` and `anyLinks`, which the families' aggregates (`CarryOk`, `ExpCarry`, `TermCallers`, `GlCallers`,
`MonoWalkOk`, `AnyLinkOk`) chain.
`--check` writes nothing and fails when a file differs.
Usage: python3 -I scripts/core-mode/down.py [--check]"""
import sys, os, glob

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import resgen
import carry
import carrywit
import termcall
import loopcheck
sys.path.append(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import genfiles  # noqa: E402
import coredata  # noqa: E402
import packed  # noqa: E402
from compiled import BD  # noqa: E402

OUT = resgen.OUT

header = genfiles.header('core-mode/down.py')

# each family's range theorem: its name, the check of one function, the theorem of `ResDown.lean` giving it
FAMS = [('carry', 'carryG', 'downH_carryG (D := downT) (tabOk.all carriedT_ok)'),
        ('carryNz', 'carryNzG', 'downH_carryNz (D := downT) carriedNzT_ok (tabOk.all nzUpT_ok) ownNzT_ok'),
        ('expCarry', 'CoreMode.carryExpB CoreMode.FnReg.expCarry', 'downH_carryExp (D := downT) expCarryT_ok'),
        ('termCallers', 'callersG termCallers', 'downH_term (D := downT) termT_ok'),
        ('glCallers', 'callersM glCallers', 'downH_gl (D := downT) glT_ok'),
        ('monoCallers', 'callersG monoCallers',
         'downH_mono (D := downT) (tabIn_of_subset (fun _ h ↦ List.mem_append_left _ h) monoT_ok)'),
        ('anyCallers', 'callersL anyLinks', 'downH_links (D := downT) anyPairs_ok')]


def ntab(entries, val):
    """An `NTab` literal of `(compiler name, payload)` entries: the payloads by the function's index (`FnId`)."""
    by = {}
    for f, p in entries:
        ps = by.setdefault(BD.fn_id(f), [])
        if p not in ps:
            ps.append(p)
    return packed.ntree(sorted(by.items()), lambda ps: '[%s]' % ', '.join(map(val, ps)))


def tables(carried, up, own, kc, exp_by):
    """`CarryNzList.lean`, `CarryTab.lean`, `ExpCarryTab.lean`."""
    files = {}
    mod = 'LeanVM.Guest.CoreMode.Gen.CarryNzList'
    t = [header(mod, 'The nonzero facts\' carried parameters, callee words and own values (`Res.carryNzG`).')]
    t.append('public import LeanVM.Guest.Core\n\nnamespace LeanVM.Guest.Res\n\n@[expose] public section\n\n')
    t.append('/-- **The parameters carried nonzero in `K`**: callee, parameter position. -/\n'
             'def carriedNz : List (FnId × Nat) := [\n%s]\n\n' % ',\n'.join(
                 '  (%d, %d)' % (BD.fn_id(f), p) for f in sorted(carried) for p in sorted(carried[f])))
    t.append('/-- **The callee words nonzero in `K`**: callee, position among its parameters then its returns. -/\n'
             'def nzUp : List (FnId × Nat) := [\n%s]\n\n' % ',\n'.join('  (%d, %d)' % (BD.fn_id(f), p) for f, p in up))
    t.append('/-- **The own values pinned nonzero in `K`** by their function\'s body (`Res.ownChk`): function, value number. -/\n'
             'def ownNz : List (FnId × Nat) := [\n%s]\n\nend\n\nend LeanVM.Guest.Res\n' % ',\n'.join(
                 '  (%d, %d)' % (BD.fn_id(f), v) for f, v in own))
    files[mod] = ''.join(t)
    mod = 'LeanVM.Guest.CoreMode.Gen.CarryTab'
    t = [header(mod, 'The tables of the carried and nonzero facts\' lists (`Res.tabOk`).')]
    t.append('public import LeanVM.Guest.CoreMode.Fam.DownDefs\n\nnamespace LeanVM.Guest.Res\n\n@[expose] public section\n\n')
    tabs = (('carriedT', 'carried', 'NTab (ℕ × Kd)', [(f, (p, k)) for f, p, k in kc], lambda c: '(%d, .%s)' % c),
            ('carriedNzT', 'carriedNz', 'NTab ℕ', [(f, p) for f in carried for p in carried[f]], str),
            ('nzUpT', 'nzUp', 'NTab ℕ', up, str), ('ownNzT', 'ownNz', 'NTab ℕ', own, str))
    for d, l, ty, es, val in tabs:
        t.append('/-- `%s` by function index. -/\nnoncomputable def %s : %s :=\n  %s\n\n' % (l, d, ty, ntab(es, val)))
    t.append('end\n\npublic section\n\n')
    for d, l, _, _, _ in tabs:
        t.append('theorem %s_ok : tabOk %s %s id = true := by decide +kernel\n\n' % (d, l, d))
    t.append('end\n\nend LeanVM.Guest.Res\n')
    files[mod] = ''.join(t)
    mod = 'LeanVM.Guest.CoreMode.Gen.ExpCarryTab'
    t = [header(mod, 'The table of `CoreMode.FnReg.expCarry` (`Res.tabOk`).')]
    t.append('public import LeanVM.Guest.CoreMode.Fam.DownDefs\npublic import LeanVM.Guest.CoreMode.Gen.FnData\n\n'
             'namespace LeanVM.Guest.Res\n\n@[expose] public section\n\n'
             '/-- `CoreMode.FnReg.expCarry` by function index. -/\nnoncomputable def expCarryT : NTab (ℕ × ℕ × ℕ) :=\n  %s\n\n'
             'end\n\npublic section\n\ntheorem expCarryT_ok : tabOk CoreMode.FnReg.expCarry expCarryT id = true := by\n'
             '  decide +kernel\n\nend\n\nend LeanVM.Guest.Res\n'
             % ntab([(f, c) for f, cs in exp_by.items() for c in cs], lambda c: '(%d, %d, %d)' % c))
    files[mod] = ''.join(t)
    return files


def windows(F, f, k):
    """The lengths of `k` windows of `f`'s top-level statements, of about equal numbers of statements, nested ones
    counted, the last to the end."""
    def size(s):
        if s[0] == 'ite':
            return 1 + sum(map(size, s[2])) + sum(map(size, s[3]))
        if s[0] == 'match':
            return 1 + sum(size(x) for arm in s[2] for x in arm)
        return 1
    ws = [size(s) for s in F[f]['body']]
    ns, cur, acc = [], 0, 0
    for w in ws:
        cur += 1
        acc += w
        if acc >= sum(ws) * (len(ns) + 1) / k and len(ns) < k - 1:
            ns.append(cur)
            cur = 0
    return ns + [cur]


# a range of at least `PIECE_BYTES` bytes of core IR and `2 * PIECE` functions has its walk checked by pieces of `PIECE`
# functions: the kernel's cost of one evaluation grows faster than its length (its caches), while each piece pays the
# tables and the range's start once, which costs a range of small functions more than it saves
PIECE, PIECE_BYTES = 30, 3_000_000


def render():
    F, carried, up, own, kc = carry.lists()
    gbits, nzbits = carrywit.carry_hints(F, carried, up, own, kc)
    expw, exp_by = carrywit.exp_hints(termcall.carry_list())
    keys = coredata.keys(os.path.join(resgen.ROOT, 'Data'))
    names = dict(coredata.name_strings(os.path.join(resgen.ROOT, 'Data'))[0])
    sizes = loopcheck.sizes()
    files = tables(carried, up, own, kc, exp_by)
    mod = 'LeanVM.Guest.CoreMode.Gen.DownTab'
    t = [header(mod, 'The tables of the facts carried to callees (`Res.DownT`).')]
    t.append('public import LeanVM.Guest.CoreMode.Gen.CarryTab\npublic import LeanVM.Guest.CoreMode.Gen.ExpCarryTab\n'
             'public import LeanVM.Guest.CoreMode.Fam.TermDefs\n'
             'public import LeanVM.Guest.CoreMode.Fn.child_claim_list_mono.MonoDefs\n'
             'public import LeanVM.Guest.CoreMode.Gen.AnyLink\npublic meta import LeanVM.Guest.KernelLit\n\n'
             'namespace LeanVM.Guest.Res\n\n@[expose] public section\n\n'
             '/-- `termCallers` by function index. -/\nkernel_lit termT : NTab ℕ := NTab.ofNamedK id termCallers\n\n'
             '/-- `glCallers` by function index. -/\nkernel_lit glT : NTab (List ℕ) := NTab.ofNamedK id glCallers\n\n'
             '/-- The claim lists\' callees with their callers: the gap walks\' (`monoCallers`) and the links\' of\n'
             '`anyLinks`. -/\n'
             'noncomputable def listCallers : List (FnId × FnId) := monoCallers ++ anyLinks.flatMap Link.callerPairs\n\n'
             '/-- `listCallers` by function index. -/\nkernel_lit monoT : NTab ℕ := NTab.ofNamedK id listCallers\n\n'
             '/-- **The tables of the facts carried to callees**: the generator\'s, pinned to their lists by `tabOk`, and\n'
             'the callers\' lists\' built from them by the kernel once (`kernel_lit`). -/\n'
             'noncomputable def downT : DownT :=\n'
             '  ⟨carriedT, carriedNzT, nzUpT, ownNzT, expCarryT, termT, glT, monoT⟩\n\n'
             'end\n\nend LeanVM.Guest.Res\n')
    files[mod] = ''.join(t)
    ok = [header('LeanVM.Guest.CoreMode.Gen.DownOk', 'Each family carried to callees, by range, from its walk.')]
    ok.append(''.join('public import LeanVM.Guest.CoreMode.Gen.Down%d\n' % k for k in range(len(resgen.DOWN_RANGES))))
    ok.append('public import LeanVM.Guest.CoreMode.Fam.ResDown\n\nnamespace LeanVM.Guest.Res\n\n'
              'open LeanVM.Guest.Memory\n\npublic section\n\n'
              '/-! The callers\' tables hold their lists, stated of `downT`\'s fields (the unifier would evaluate a\n'
              'table to meet the field). -/\n\n' +
              ''.join('theorem %sT_ok : tabIn %s downT.%s %s = true := by\n'
                      '  rw [show downT.%s = %sT by rw [downT], ← %sT_eq, NTab.ofNamedK_eq]; exact ofNamed_all _ _\n\n'
                      % (f, l, f, phi, f, f, f)
                      for f, l, phi in (('term', 'termCallers', 'id'), ('gl', 'glCallers', 'id'),
                                        ('mono', 'listCallers', 'id'))) +
              '/-- The table of the claim lists\' callers holds each link\'s pairs. -/\n'
              'theorem anyPairs_ok : ∀ L ∈ anyLinks, tabIn L.callerPairs downT.mono id = true := fun L hL ↦\n'
              '  tabIn_of_subset (fun _ h ↦ List.mem_append_right _ (List.mem_flatMap.mpr ⟨L, hL, h⟩)) monoT_ok\n\n')
    wins = resgen.down_windows()
    for k, (a, m) in enumerate(resgen.down_ranges()):
        mod = 'LeanVM.Guest.CoreMode.Gen.Down%d' % k
        t = [header(mod, 'The facts carried to callees, every family, functions %d to %d.' % (a, a + m - 1))]
        t.append('public import LeanVM.Guest.CoreMode.Gen.DownTab\nmeta import LeanVM.Guest.Packed.NatLit\n\n'
                 'namespace LeanVM.Guest.Res\n\nopen LeanVM.Guest.Memory\n\npublic section\n\n')
        for w, bits, what in (('gW', lambda j: gbits[names[keys[j]]], '`Bridge.spine` the carried facts\''),
                              ('nzW', lambda j: nzbits[names[keys[j]]], '`Memory.spineE` the nonzero facts\''),
                              ('expW', lambda j: expw[j], '`Memory.spineE` the exponent bounds\'')):
            items = [(j, bits(j)) for j in range(a, a + m) if bits(j)]
            t.append('/-- The sub-spines of %s searches use, by function index. -/\nnoncomputable def %s%d : NTree ℕ :=\n'
                     '  %s\n\n' % (what, w, a, packed.ntree(items, packed.bits)))
        hints = '⟨witAt gW%d j, witAt nzW%d j, witAt expW%d j⟩' % (a, a, a)
        ns = windows(F, names[keys[a]], wins[a]) if a in wins else None
        heavy = m >= 2 * PIECE and sum(sizes.get(names[keys[j]], 0) for j in range(a, a + m)) >= PIECE_BYTES
        if ns is None and not heavy:
            t.append('/-- Every family\'s check, one walk of each function\'s body. -/\n'
                     'theorem down_%d : RangeOk (fun j fn ↦ downH downT fn %s) %d %d := by\n'
                     '  unfold RangeOk; simp only [downH_eq_K]; decide +kernel\n\n' % (a, hints, a, m))
        elif ns is None:
            # the range's walk by pieces of `PIECE` functions, each its own kernel check, chained
            cuts = list(range(a, a + m, PIECE))
            for b in cuts:
                n = min(PIECE, a + m - b)
                t.append('/-- Every family\'s check, one walk of each function\'s body, functions %d to %d. -/\n'
                         'theorem down_%d_%d : RangeOk (fun j fn ↦ downH downT fn %s) %d %d := by\n'
                         '  unfold RangeOk; simp only [downH_eq_K]; decide +kernel\n\n'
                         % (b, b + n - 1, a, b, hints, b, n))
            chain = 'down_%d_%d' % (a, a)
            for b in cuts[1:]:
                chain = '(%s.append (m := %d) down_%d_%d)' % (chain, min(PIECE, a + m - b), a, b)
            t.append('/-- Every family\'s check, one walk of each function\'s body. -/\n'
                     'theorem down_%d : RangeOk (fun j fn ↦ downH downT fn %s) %d %d :=\n  %s\n\n'
                     % (a, hints, a, m, chain))
        else:
            # one function's walk in windows (`Res.downWins`), joined in `DownOk`
            assert m == 1, (a, m)
            rest = 'fn.body'
            for i, n in enumerate(ns):
                t.append('/-- Every family\'s check, window %d of the walk. -/\n'
                         'theorem down_%d_w%d : RangeOk (fun j fn ↦ downWalk downT fn %s (%s.take %d)) %d 1 := by\n'
                         '  unfold RangeOk; simp only [← downWalkK_eq]; decide +kernel\n\n'
                         % (i, a, i, hints, rest, n, a))
                rest = '(%s.drop %d)' % (rest, n)
            t.append('/-- Every family\'s check, the walk\'s windows covering the body, the other checks. -/\n'
                     'theorem down_%d_w%d : RangeOk (fun j fn ↦ %s.isEmpty && downRest downT fn %s) %d 1 := by\n'
                     '  unfold RangeOk; simp only [← downRestK_eq]; decide +kernel\n\n' % (a, len(ns), rest, hints, a))
            join = 'down_%d_w%d' % (a, len(ns))
            for i in reversed(range(len(ns))):
                join = '(RangeOk.and down_%d_w%d %s)' % (a, i, join)
            ok.append('theorem down_%d : RangeOk (fun j fn ↦ downH downT fn %s) %d 1 :=\n'
                      '  RangeOk.imp (fun _ _ h ↦ downH_of_wins (ns := [%s]) h) %s\n\n'
                      % (a, hints, a, ', '.join(map(str, ns)), join))
        t.append('end\n\nend LeanVM.Guest.Res\n')
        files[mod] = ''.join(t)
        for name, chk, of in FAMS:
            ok.append('theorem %s_%d : RangeOk (fun _ fn => %s fn) %d %d :=\n  RangeOk.imp (fun _ _ h ↦ %s h) down_%d\n\n'
                      % (name, a, chk, a, m, of, a))
    ok.append('end\n\nend LeanVM.Guest.Res\n')
    files['LeanVM.Guest.CoreMode.Gen.DownOk'] = ''.join(ok)
    return {os.path.join(OUT, m.split('.')[-1] + '.lean'): v for m, v in files.items()}


def main(argv):
    files = render()
    mine = [os.path.join(OUT, f) for f in ('CarryNzList.lean', 'CarryTab.lean', 'ExpCarryTab.lean')]
    bad = genfiles.sync(files, glob.glob(os.path.join(OUT, 'Down*.lean')) + [p for p in mine if os.path.exists(p)],
                        '--check' in argv)
    genfiles.fail_if_stale(bad, '--check' in argv)
    print('Down: %d files, %s' % (len(files), 'unchanged' if not bad else ('stale' if '--check' in argv else 'written')))


if __name__ == '__main__':
    main(sys.argv[1:])
