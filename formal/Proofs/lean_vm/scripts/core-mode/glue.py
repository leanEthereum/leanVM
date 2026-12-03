"""The core route's ties to the global function index `j`, by pack: everything else of the core route
names a function by its stable key (`Fn.«k»`).

By groups of packs (`genfiles.pack_module`):

* `CoreMode/GlueA/`: for each function whose core the pack holds, `Fn.«k».advice`, its entry, length and
  hints by pc (`Data.adviceFn{j}`, the statement's advice), `idx`, its index `j`, and with table jumps `jt0`, its first
  jump-table slot (the pairing's states name their tables from it).
  Each also `Fn.«k».advAt`, its entry of `Data.adviceFns`, found past its block's start (`GlueA/Drop.lean`,
  `CoreMode.AdvDrop.d<b>`, the list from block `b` on), not by a walk from the list's head in each of its checks.
* `CoreMode/GlueC/`: for each function of the pack with a link (`Checked.code{j}`),
  `Fn.«k».code_mem`, that its code is the program's, and with its alignment tables' entries too
  (`Bridge.ProgAl.tab{j}`) `Fn.«k».tie`, the tables at its index its data (`CoreMode.cfOk_of_tie`, `Gen/*/Route`), and
  `Fn.«k».fsEq`, its frame size (`Checked.fsEq{j}`, `CoreMode.FnV.of_tie`).

An added or removed function renumbers `j` and moves the jump table's slots here only.

usage (from formal/Proofs/lean_vm): python3 -I scripts/core-mode/glue.py [--check]
"""
import sys, os, re, glob
sys.path.append(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import genfiles  # noqa: E402
import coredata  # noqa: E402
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import compiled as C  # noqa: E402

LV = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..'))
GUEST = os.path.join(LV, 'LeanVM', 'Guest')
STMT = os.path.join(LV, '..', '..', 'Functional', 'Data')


header = genfiles.header('core-mode/glue.py')

# `Data.adviceFns` in blocks of `ADV_S` (`GlueA/Drop.lean`): a function's entry found past its block's start, not by a
# walk of the list from its head
ADV_S = 32


def drop_module(n):
    """`CoreMode.AdvDrop.d<b>`: the advice list from block `b` on, its block's entries then the next block's drop."""
    out = [header('LeanVM.Guest.CoreMode.GlueA.Drop', 'The advice list by blocks, each block\'s entries named.'),
           'public import Functional.Data.AdviceHints\nimport all Functional.Data.AdviceHints\nmeta import '
           'LeanVM.KernelRfl\n',
           '\nnamespace LeanVM.Guest.CoreMode.AdvDrop\n\npublic section\n\n']
    for b in range((n + ADV_S - 1) // ADV_S):
        ents = ''.join(f'Data.adviceFn{j} :: ' for j in range(ADV_S * b, min(n, ADV_S * (b + 1))))
        out.append(f'theorem d{b} : Data.adviceFns.drop {ADV_S * b} =\n'
                   f'    {ents}Data.adviceFns.drop {ADV_S * (b + 1)} := by\n'
                   '  kernel_rfl\n')
    out.append('\nend\n\nend LeanVM.Guest.CoreMode.AdvDrop\n')
    return ''.join(out)


def main(check=False):
    name = dict(coredata.name_strings(os.path.join(GUEST, 'Data'))[0])
    t = ''.join(open(f, encoding='utf-8').read() for f in sorted(glob.glob(os.path.join(STMT, 'AdviceHints*.lean'))))
    adv = {m.group(1): int(m.group(2)) for m in
           re.finditer(r'/-- `([^`]*)`: its entry, length and hints by pc\. -/\ndef adviceFn(\d+)', t)}
    # each function's plumbing equation: `Checked`'s, or for a long one `Bridge.ProgAl`'s; its namespace and module
    link, plumb, fseq = {}, {}, set()
    for f in glob.glob(os.path.join(GUEST, 'Checked', 'Link*.lean')):
        mod = 'LeanVM.Guest.Checked.' + os.path.basename(f)[:-5]
        t = open(f, encoding='utf-8').read()
        for j in re.findall(r'^kernel_rfl code(\d+) :', t, re.M):
            link[int(j)] = mod
        plumb.update((int(j), ('Checked', mod)) for j in re.findall(r'^kernel_rfl plumbEq(\d+) :', t, re.M))
        fseq.update(int(j) for j in re.findall(r'^kernel_rfl fsEq(\d+) :', t, re.M))
    # each function's alignment tables' entries (`Bridge.ProgAl.tab{j}`): their module, the entries
    tab = {}
    for f in glob.glob(os.path.join(GUEST, 'Bridge', 'ProgAl', 'Tab*.lean')):
        mod = 'LeanVM.Guest.Bridge.ProgAl.' + os.path.basename(f)[:-5]
        for j, ex, en in re.findall(r'^theorem tab(\d+) : \(Bridge\.extraOf \1, Bridge\.entsOf \1, Bridge\.adviceOf \1\) = '
                                    r'\((\[[^\]]*\]), (\[.*?\]), Data\.adviceFn\1\) :=$', open(f, encoding='utf-8').read(),
                                    re.M | re.S):  # the entries a line each (`progal.py`)
            tab[int(j)] = (mod, ex, en)
        for j in re.findall(r'^kernel_rfl plumbEq(\d+) :', open(f, encoding='utf-8').read(), re.M):
            plumb.setdefault(int(j), ('Bridge.ProgAl', mod))
    tied = lambda j: j in link and j in plumb and j in tab
    # each function in the pack holding its core (as `heap.pack_of`), its code in its bundle's pack
    home, bpack = {}, {}
    home = {k: bs[0][0] for k, bs in C.BD.core_blocks().items()}
    # each function's first jump-table slot: its plumbing's table jumps' least (`armsOf`'s)
    jt0 = {}
    for k, (pack, blk) in C.BD.bundle_blocks().items():
        bpack[k] = pack
        bs = [int(m.group(1)) for m in re.finditer(r'\(\d+, \d+, (\d+)\)', (re.findall(r'^  arms := (.*)$', blk, re.M) or [''])[0])]
        bs += [int(m.group(1)) for m in re.finditer(r'\(\d+, \d+, \[[^\]]*\], \d+, (\d+)\)',
                                                    (re.findall(r'^  chains := (.*)$', blk, re.M) or [''])[0])]
        if bs:
            jt0[k] = min(bs)
    packs = {}
    for k, pack in home.items():
        if name.get(k) in adv and k in bpack:
            packs.setdefault(pack, []).append(k)
    want = {}
    for pack, ks in sorted(packs.items()):
        ks = sorted(ks)
        a = [header(f'LeanVM.Guest.CoreMode.GlueA.«{pack}»', 'The advice of the pack\'s functions, by stable key.'),
             'public import Functional.Data.AdviceHints\npublic import LeanVM.Guest.CoreMode.GlueA.Drop\n']
        c = [header(f'LeanVM.Guest.CoreMode.GlueC.«{pack}»', 'The code of the pack\'s functions, the program\'s.'),
             f'public import LeanVM.Guest.SoundBase\npublic import LeanVM.Guest.CoreMode.GlueA.«{pack}»\n',
             ''.join(f'public import {m}\n' for m in sorted({link[adv[name[k]]] for k in ks if adv[name[k]] in link} |
                                                             {m for k in ks if tied(adv[name[k]])
                                                              for m in (tab[adv[name[k]]][0], plumb[adv[name[k]]][1])})),
             ''.join(f'public import LeanVM.Guest.Pack.«{q}».Bundle\n' for q in sorted({bpack[k] for k in ks})),
             ]
        a.append('\n/-! Each function\'s entry, length and hints by pc (`advice`) and its index in the program (`idx`). -/\n\n'
                 'namespace LeanVM.Guest\n\n@[expose] public section\n\n')
        c.append('\n/-! Each function\'s code is the program\'s (`code_mem`); the program\'s tables at its index are its data '
                 '(`tie`), its frame size its own (`fsEq`). -/\n\nnamespace LeanVM.Guest\n\npublic section\n\n')
        for k in ks:
            j = adv[name[k]]
            a.append(f'abbrev Fn.«{k}».advice := Data.adviceFn{j}\nabbrev Fn.«{k}».idx : ℕ := {j}\n'
                     f'theorem Fn.«{k}».advAt : Data.adviceFns[idx]? = some advice := by\n'
                     f'  rw [show idx = {ADV_S * (j // ADV_S)} + {j % ADV_S} from rfl, ← List.getElem?_drop, '
                     f'CoreMode.AdvDrop.d{j // ADV_S}]; rfl\n')
            if k in jt0:
                a.append(f'abbrev Fn.«{k}».jt0 : ℕ := {jt0[k]}\n')
            if j in link:
                c.append(f'theorem Fn.«{k}».code_mem : code ∈ Data.functions := Checked.code{j} ▸ End.fnOf_mem (by decide)\n')
            if tied(j):
                c.append(f'theorem Fn.«{k}».tie : fnOf idx = code ∧ coreOf idx = core ∧ certOf idx = cert.withPows Data.powTree ∧ '
                         f'B2C.plumbOf idx = plumb ∧ (Bridge.extraOf idx, Bridge.entsOf idx, Bridge.adviceOf idx) = '
                         f'({tab[j][1]}, {tab[j][2]}, advice) :=\n  ⟨Checked.code{j}, Checked.core{j}, Checked.cert{j}, '
                         f'{plumb[j][0]}.plumbEq{j}, Bridge.ProgAl.tab{j}⟩\n')
            if j in fseq:
                c.append(f'theorem Fn.«{k}».fsEq : B2C.fsN idx = fs := Checked.fsEq{j}\n')
        a.append('\nend\n\nend LeanVM.Guest\n')
        c.append('\nend\n\nend LeanVM.Guest\n')
        want[os.path.join(GUEST, 'CoreMode', 'GlueA', pack + '.lean')] = ''.join(a)
        want[os.path.join(GUEST, 'CoreMode', 'GlueC', pack + '.lean')] = ''.join(c)
    want = genfiles.group_packs(want, os.path.join(GUEST, 'CoreMode', 'GlueA'), 'CoreMode.GlueA', header,
                                'The advice of the packs\' functions, by stable key.')
    want = genfiles.group_packs(want, os.path.join(GUEST, 'CoreMode', 'GlueC'), 'CoreMode.GlueC', header,
                                'The code of the packs\' functions, the program\'s.')
    want[os.path.join(GUEST, 'CoreMode', 'GlueA', 'Drop.lean')] = drop_module(max(adv.values()) + 1)
    have = glob.glob(os.path.join(GUEST, 'CoreMode', 'GlueA', '*.lean')) + \
        glob.glob(os.path.join(GUEST, 'CoreMode', 'GlueC', '*.lean'))
    stale = genfiles.sync(want, have, check)
    genfiles.fail_if_stale(stale, check)
    print('glue: %d packs in %d modules' % (len(packs), len(want) // 2))


if __name__ == '__main__':
    main('--check' in sys.argv)
