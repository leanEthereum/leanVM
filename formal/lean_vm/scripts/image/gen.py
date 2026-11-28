"""Writes the guest's images (`LeanVM/Guest/Image/Gen/`): the core IR's records as a range tree (`Core{k}.lean`, its
subtrees, and `Core.lean`), its columns (`Pos*.lean`, `Occ*.lean`, by `cols.py`), the walk tying them to the core IR in slices (`CoreOk{k}.lean`) and its join
(`CoreOk.lean`); the bytecode's records likewise (`Code{k}.lean`, `Code.lean`, `CodeOk{k}.lean`, `CodeOk.lean`), and their columns
(`CodeCol*.lean`, by `cols.py`).

    python3 -I scripts/image/gen.py [--check]

Run from `formal/lean_vm` after `guest-core`. A slice of the core IR's walk takes at most `SLICE` positions, of the
bytecode's at most `SLICE` instructions; a subtree holds `2^SUB` records.
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, '..'))
import bytecode  # noqa: E402
import cols  # noqa: E402
import core  # noqa: E402
import genfiles  # noqa: E402

ROOT = os.path.normpath(os.path.join(HERE, '..', '..'))
GEN = os.path.join(ROOT, 'LeanVM', 'Guest', 'Image', 'Gen')
SLICE = 2048
MODULE = 32768
CODE_MODULE = 32768
SUB = 14
head = genfiles.header('image/gen.py')
NS = 'namespace LeanVM.Guest.Image.Gen\n\nopen LeanVM.Guest.Packed\n\n'


def lit(xs):
    return 'data% [' + ', '.join(str(x) for x in xs) + ']'


def tree(xs, lo, n):
    """The range tree of leaves `xs[lo:lo + n]`, `n` a power of two."""
    if n == 1:
        return f'.leaf {xs[lo]}'
    h = n // 2
    return f'.node ({tree(xs, lo, h)}) ({tree(xs, lo + h, h)})'


def tree_files(name, what, recs):
    """`recs` as a range tree of subtrees of `2^SUB` leaves: `Gen/{name}{k}.lean` and `Gen/{name}.lean`."""
    depth = max(SUB, (len(recs) - 1).bit_length())
    recs = recs + [0] * ((1 << depth) - len(recs))
    n = 1 << SUB
    full = (len(recs) + n - 1) // n
    files = {}
    subs = []
    for k in range(full):
        part = recs[k * n:(k + 1) * n]
        if not any(part):
            subs.append('zeros')
            continue
        mod = f'LeanVM.Guest.Image.Gen.{name}{k}'
        subs.append(f'{name.lower()}{k}')
        files[os.path.join(GEN, f'{name}{k}.lean')] = (
            head(mod, f'Records {k * n} to {(k + 1) * n} of {what}.') +
            'public import LeanVM.Guest.Packed.RTree\nmeta import LeanVM.Guest.DataLit\n\n'
            'set_option maxRecDepth 100000\n\n' + NS + '@[expose] public section\n\n'
            f'/-- Records {k * n} to {(k + 1) * n} of {what}. -/\n'
            f'noncomputable def {name.lower()}{k} : RTree := data% ({tree(part, 0, n)})\n\n'
            'end\nend LeanVM.Guest.Image.Gen\n')

    def join(lo, m):
        if m == 1:
            return subs[lo]
        return f'.node ({join(lo, m // 2)}) ({join(lo + m // 2, m // 2)})'

    imports = ''.join(f'public import LeanVM.Guest.Image.Gen.{name}{k}\n' for k in range(full) if subs[k] != 'zeros')
    files[os.path.join(GEN, f'{name}.lean')] = (
        head(f'LeanVM.Guest.Image.Gen.{name}', f'{cap(what)} as one range tree.') +
        'public import LeanVM.Guest.Packed.RTree\n' + imports + '\n' + NS + '@[expose] public section\n\n' +
        (f'/-- A subtree of `2^{SUB}` zero leaves. -/\n'
         f'noncomputable def zeros : RTree := Nat.rec (motive := fun _ ↦ RTree) (.leaf 0) (fun _ t ↦ .node t t) {SUB}\n\n'
         if 'zeros' in subs else '') +
        f'/-- {cap(what)}, `2^{depth}` leaves. -/\n'
        f'noncomputable def {name.lower()} : RTree := {join(0, full)}\n\n'
        f'/-- The leaves in the left subtree of `{name.lower()}`. -/\n'
        f'def {name.lower()}Half : ℕ := {1 << (depth - 1)}\n\n'
        'end\nend LeanVM.Guest.Image.Gen\n')
    return files


def cap(s):
    return s[0].upper() + s[1:]


def slice_thm(k, a, b, pieces, last):
    """Slice `k` (pieces `a` to `b`)'s theorem."""
    u = pieces[a][3]
    u2 = pieces[b][3] if b < len(pieces) else last
    ends = [e for p in pieces[a:b] for e in p[2]]
    j, i = pieces[a][4], pieces[a][5]
    xs = f'(pieces (coreProgram.drop {j})).drop {i}'
    if b < len(pieces):
        xs = f'({xs}).take {b - a}'
    return ('set_option maxRecDepth 100000 in\n'
            f'/-- Pieces {a} to {b} of the core IR\'s walk. -/\n'
            f'theorem coreOk{k} : runTo record ({xs}) ⟨{u[0]}, {u[1]}, {u[2]}⟩ ({lit(ends)})\n'
            f'    ⟨{u2[0]}, {u2[1]}, {u2[2]}⟩ = true := by\n  decide +kernel\n\n')


def core_files():
    recs, pieces, last = core.image()
    files = tree_files('Core', 'the core IR\'s image', recs)
    files.update(cols.col_files(recs, GEN, head))
    cuts = core.slices(pieces, SLICE)
    bounds = list(zip(cuts, cuts[1:] + [len(pieces)]))
    groups, n = [[]], 0
    for k, (a, b) in enumerate(bounds):
        size = sum(p[1] for p in pieces[a:b])
        if groups[-1] and n + size > MODULE:
            groups.append([])
            n = 0
        groups[-1].append(k)
        n += size
    for m, ks in enumerate(groups):
        a, b = bounds[ks[0]][0], bounds[ks[-1]][1]
        files[os.path.join(GEN, f'CoreOk{m}.lean')] = (
            head(f'LeanVM.Guest.Image.Gen.CoreOk{m}', f'Pieces {a} to {b} of the core IR\'s walk, checked by the kernel.') +
            'public import LeanVM.Guest.Image.Read\npublic import LeanVM.Guest.Image.Walk\n'
            'public import LeanVM.Guest.CoreData\nmeta import LeanVM.Guest.DataLit\n\n'
            'namespace LeanVM.Guest.Image.Gen\n\nopen LeanVM.Guest\n\npublic section\n\n' +
            ''.join(slice_thm(k, *bounds[k], pieces, last) for k in ks) +
            'end\nend LeanVM.Guest.Image.Gen\n')
    chain = f'run_last coreOk{len(bounds) - 1}'
    for k in reversed(range(len(bounds) - 1)):
        dj = pieces[bounds[k + 1][0]][4] - pieces[bounds[k][0]][4]
        chain = f'run_cut (k := {dj}) coreOk{k} (by decide +kernel)\n      ({chain})'
    files[os.path.join(GEN, 'CoreOk.lean')] = (
        head('LeanVM.Guest.Image.Gen.CoreOk', 'The core IR\'s walk, its slices joined.') +
        'public import LeanVM.Guest.Image.Read\npublic import LeanVM.Guest.Image.Walk\n'
        'public import LeanVM.Guest.CoreData\n' +
        ''.join(f'import LeanVM.Guest.Image.Gen.CoreOk{m}\n' for m in range(len(groups))) +
        '\nnamespace LeanVM.Guest.Image.Gen\n\nopen LeanVM.Guest\n\npublic section\n\n'
        '/-- **`record` reads the core IR\'s image.** -/\n'
        'theorem coreImage : ImageOf record coreProgram := by\n'
        f'  have h :=\n    {chain}\n'
        '  rw [List.drop_zero, List.drop_zero] at h\n'
        '  exact imageOf_run h\n\n'
        'end\nend LeanVM.Guest.Image.Gen\n')
    return files


def code_files():
    """The bytecode's records in slices of blocks (`Code{k}.lean`), joined (`Code.lean`), and the slices' checks."""
    bs = bytecode.blocks()
    cuts, n = [0], 0
    for i, b in enumerate(bs):
        if n and n + len(b) > SLICE:
            cuts.append(i)
            n = 0
        n += len(b)
    bounds = list(zip(cuts, cuts[1:] + [len(bs)]))
    files, pcs = {}, [0]
    for a, b in bounds:
        pcs.append(pcs[-1] + sum(len(blk) for blk in bs[a:b]))
    groups, n = [[]], 0
    for k in range(len(bounds)):
        if groups[-1] and n + pcs[k + 1] - pcs[k] > CODE_MODULE:
            groups.append([])
            n = 0
        groups[-1].append(k)
        n += pcs[k + 1] - pcs[k]
    for m, ks in enumerate(groups):
        defs = ''.join(
            f'/-- Records {pcs[k]} to {pcs[k + 1]} of the bytecode\'s image. -/\n'
            f'noncomputable def code{k} : List Nat := {lit([r for blk in bs[bounds[k][0]:bounds[k][1]] for r in blk])}\n\n'
            for k in ks)
        files[os.path.join(GEN, f'Code{m}.lean')] = (
            head(f'LeanVM.Guest.Image.Gen.Code{m}', f'Records {pcs[ks[0]]} to {pcs[ks[-1] + 1]} of the bytecode\'s image.') +
            'meta import LeanVM.Guest.DataLit\n\nset_option maxRecDepth 100000\n\n'
            'namespace LeanVM.Guest.Image.Gen\n\n@[expose] public section\n\n' + defs + 'end\nend LeanVM.Guest.Image.Gen\n')
    slice_module = {k: m for m, ks in enumerate(groups) for k in ks}
    files.update(cols.code_col_files([[r for blk in bs[a:b] for r in blk] for a, b in bounds], slice_module, GEN, head))
    join = 'code' + str(len(bounds) - 1)
    for k in reversed(range(len(bounds) - 1)):
        join = f'code{k} ++ ({join})'
    files[os.path.join(GEN, 'Code.lean')] = (
        head('LeanVM.Guest.Image.Gen.Code', 'The bytecode\'s image.') +
        ''.join(f'public import LeanVM.Guest.Image.Gen.Code{m}\n' for m in range(len(groups))) +
        '\nnamespace LeanVM.Guest.Image.Gen\n\n@[expose] public section\n\n'
        '/-- The bytecode\'s image: a record per instruction, in program order. -/\n'
        f'noncomputable def code : List Nat := {join}\n\nend\nend LeanVM.Guest.Image.Gen\n')

    def thm(k):
        a, b = bounds[k]
        xs = f'((Data.blocks.drop {a}).take {b - a}).flatten' if b < len(bs) else f'(Data.blocks.drop {a}).flatten'
        return ('set_option maxRecDepth 100000 in\n'
                f'/-- Blocks {a} to {b} of the bytecode, instructions {pcs[k]} to {pcs[k + 1]}. -/\n'
                f'theorem codeOk{k} : codeOk {xs} code{k} {pcs[k]} {pcs[k + 1]} = true := by\n  decide +kernel\n\n')
    for m, ks in enumerate(groups):
        files[os.path.join(GEN, f'CodeOk{m}.lean')] = (
            head(f'LeanVM.Guest.Image.Gen.CodeOk{m}', f'Instructions {pcs[ks[0]]} to {pcs[ks[-1] + 1]} of the bytecode\'s '
                 'image, checked by the kernel.') +
            f'public import LeanVM.Guest.Image.Code\npublic import LeanVM.Guest.Image.Gen.Code{m}\n'
            'public import Statement.Data.Bytecode\nimport all Statement.Data.Bytecode\n\n'
            'namespace LeanVM.Guest.Image.Gen\n\nopen LeanVM.Guest\n\npublic section\n\n' +
            ''.join(thm(k) for k in ks) + 'end\nend LeanVM.Guest.Image.Gen\n')
    chain = f'codeOk{len(bounds) - 1}'
    for k in reversed(range(len(bounds) - 1)):
        chain = f'codeOk_cut codeOk{k} rfl\n      ({chain})'
    files[os.path.join(GEN, 'CodeOk.lean')] = (
        head('LeanVM.Guest.Image.Gen.CodeOk', 'The bytecode\'s image, its slices joined.') +
        'public import LeanVM.Guest.Image.Code\npublic import LeanVM.Guest.Image.Gen.Code\n'
        'public import Statement.Data.Bytecode\n' +
        ''.join(f'import LeanVM.Guest.Image.Gen.CodeOk{m}\n' for m in range(len(groups))) +
        '\nnamespace LeanVM.Guest.Image.Gen\n\nopen LeanVM.Guest\n\npublic section\n\n'
        '/-- **`code` is the bytecode\'s image.** -/\n'
        f'theorem codeImage : codeOk Data.blocks.flatten code 0 {pcs[-1]} = true := by\n'
        f'  have h :=\n    {chain}\n'
        '  rwa [List.drop_zero] at h\n\n'
        'end\nend LeanVM.Guest.Image.Gen\n')
    return files


def main():
    check = '--check' in sys.argv
    files = core_files()
    files.update(code_files())
    existing = [os.path.join(d, f) for d, _, fs in os.walk(GEN) for f in fs if f.endswith('.lean')]
    stale = genfiles.sync(files, existing, check)
    genfiles.fail_if_stale(stale, check, ROOT)


if __name__ == '__main__':
    main()
