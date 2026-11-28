"""The core IR's image as columns (`LeanVM/Guest/Image/Cols.lean`): each position column's chunks as literals, each
equal to its `posCol` by the kernel (`Gen/Pos{Name}.lean`), and the value occurrences' chunks, a chunk per block of
`2^OCC_K` positions, each equal to its `occCol` (`Gen/Occ{m}.lean`, joined in `Gen/Occ.lean`). Called by `gen.py`.
"""
import os

POS_K = 18
OCC_K = 15
OCC_LANES = 1 << 18
OCC_GROUP = 2
NS = 'namespace LeanVM.Guest.Image.Gen\n\nopen LeanVM.Guest.Image LeanVM.Guest.Packed\n\n'
IMPORTS = 'public import LeanVM.Guest.Image.Cols\nmeta import LeanVM.Guest.Packed.NatLit\n\n'


def bits(r, o, w):
    return (r >> o) & ((1 << w) - 1)


def aux(r, o, w):
    return bits(r, 97 + 20 * bits(r, 85, 12) + o, w)


# name, Lean function of a record, Python function, what it is
FIELDS = [
    ('Kind', 'Rec.kind', lambda r: bits(r, 20, 5), 'kind'),
    ('CtxE', 'fun r ↦ (Rec.ctx r).e', lambda r: bits(r, 25, 20), 'context\'s `e`'),
    ('CtxT', 'fun r ↦ (Rec.ctx r).t', lambda r: bits(r, 45, 20), 'context\'s `t`'),
    ('CtxA', 'fun r ↦ (Rec.ctx r).a', lambda r: bits(r, 65, 20), 'context\'s `a`'),
    ('Nv', 'Rec.nv', lambda r: bits(r, 85, 12), 'number of own values'),
] + [(f'Val{m}', f'fun r ↦ Rec.val r {m}', (lambda m: lambda r: bits(r, 97 + 20 * m, 20))(m), f'own value {m}')
     for m in range(5)] + [
    ('Lo', 'Rec.lo', lambda r: aux(r, 0, 64), 'constant\'s low limb (`aux` bits 0 to 64)'),
    ('Hi', 'Rec.hi', lambda r: aux(r, 64, 64), 'constant\'s high limb (`aux` bits 64 to 128)'),
]


def hexlit(x):
    return f'nat_hex% "{x:x}"'


def pack(lanes):
    x = 0
    for k, v in enumerate(lanes):
        x |= (v % (1 << 64)) << (64 * k)
    return x


def chunks_eq(name, nchunks, spec):
    """`{name}_eq`: every chunk of the list `{name}` is its spec (`spec(b)`), from the chunks' checks `h{b}`."""
    cases = ''.join(f'  · exact h{b}\n' for b in range(nchunks))
    return (f'theorem {name}_eq : ∀ b < posN / 2 ^ {{K}}, {name}.getD b 0 = {spec} := by\n'
            f'  intro b hb\n  have hN : posN / 2 ^ {{K}} = {nchunks} := by decide\n  rw [hN] at hb\n'
            f'  match b, hb with\n' + ''.join(f'  | {b}, _ => exact h{b}\n' for b in range(nchunks)) +
            f'  | _ + {nchunks}, h => omega\n')


def col_files(recs, gen, head):
    files = {}
    n = 1 << POS_K
    total = 1
    while total < len(recs):
        total *= 2
    total = max(total, 1 << 14)
    recs = recs + [0] * (total - len(recs))
    nch = total // n
    for name, lean_f, py_f, what in FIELDS:
        mod = f'LeanVM.Guest.Image.Gen.Pos{name}'
        body = ''
        for b in range(nch):
            body += (f'/-- Chunk {b} of the {what} column. -/\n'
                     f'noncomputable def pos{name}{b} : ℕ := {hexlit(pack(py_f(r) for r in recs[b * n:(b + 1) * n]))}\n\n')
        body += (f'/-- The {what} column, chunks of `2^{POS_K}` positions. -/\n'
                 f'noncomputable def pos{name} : List ℕ := [{", ".join(f"pos{name}{b}" for b in range(nch))}]\n\n')
        haves = ''.join(f'  have h{b} : pos{name}{b} = posCol ({lean_f}) {POS_K} {b} := by decide +kernel\n'
                        for b in range(nch))
        eq = chunks_eq(f'pos{name}', nch, f'posCol ({lean_f}) {POS_K} b').replace('{K}', str(POS_K))
        eq = eq.replace('  intro b hb\n', haves + '  intro b hb\n')
        files[os.path.join(gen, f'Pos{name}.lean')] = (
            head(mod, f'The {what} column of the core IR\'s image.') + IMPORTS + NS + '@[expose] public section\n\n' +
            body + f'/-- **The {what} column\'s chunks are its `posCol`s.** -/\n' + eq +
            '\nend\nend LeanVM.Guest.Image.Gen\n')
    # value occurrences
    m = 1 << OCC_K
    nblk = total // m
    groups = [list(range(g, min(g + OCC_GROUP, nblk))) for g in range(0, nblk, OCC_GROUP)]
    for gi, bs in enumerate(groups):
        body = ''
        for b in bs:
            lanes = []
            for j, r in enumerate(recs[b * m:(b + 1) * m]):
                g = b * m + j
                kind = bits(r, 20, 5)
                for i in range(bits(r, 85, 12)):
                    lanes.append(bits(r, 0, 20) + (i << 20) + (bits(r, 97 + 20 * i, 20) << 32) + (kind << 52))
            assert len(lanes) <= OCC_LANES, (b, len(lanes))
            body += (f'/-- The value occurrences of positions {b * m} to {(b + 1) * m}. -/\n'
                     f'noncomputable def occ{b} : ℕ := {hexlit(pack(lanes))}\n\n'
                     f'/-- **They are `occCol`\'s**, {len(lanes)} lanes. -/\n'
                     f'theorem occ{b}_eq : occCol Rec.nv occLane {OCC_K} {b} = (occ{b}, {len(lanes)}) := by decide +kernel\n\n')
        files[os.path.join(gen, f'Occ{gi}.lean')] = (
            head(f'LeanVM.Guest.Image.Gen.Occ{gi}',
                 f'The value occurrences of positions {bs[0] * m} to {(bs[-1] + 1) * m} of the core IR\'s image.') +
            IMPORTS + NS + '@[expose] public section\n\n' + body + 'end\nend LeanVM.Guest.Image.Gen\n')
    counts = []
    for b in range(nblk):
        counts.append(sum(bits(r, 85, 12) for r in recs[b * m:(b + 1) * m]))
    eq = chunks_eq('occ', nblk, f'(occCol Rec.nv occLane {OCC_K} b).1').replace('{K}', str(OCC_K))
    haves = ''.join(f'  have h{b} : occ{b} = (occCol Rec.nv occLane {OCC_K} {b}).1 := by rw [occ{b}_eq]\n'
                    for b in range(nblk))
    eq = eq.replace('  intro b hb\n', haves + '  intro b hb\n')
    eqn = chunks_eq('occN', nblk, f'(occCol Rec.nv occLane {OCC_K} b).2').replace('{K}', str(OCC_K))
    hav2 = ''.join(f'  have h{b} : {counts[b]} = (occCol Rec.nv occLane {OCC_K} {b}).2 := by rw [occ{b}_eq]\n'
                   for b in range(nblk))
    eqn = eqn.replace('  intro b hb\n', hav2 + '  intro b hb\n')
    files[os.path.join(gen, 'Occ.lean')] = (
        head('LeanVM.Guest.Image.Gen.Occ', 'The value occurrences of the core IR\'s image, a chunk per block.') +
        'public import LeanVM.Guest.Image.Cols\n' +
        ''.join(f'public import LeanVM.Guest.Image.Gen.Occ{gi}\n' for gi in range(len(groups))) + '\n' + NS +
        '@[expose] public section\n\n'
        f'/-- The value occurrences, a chunk of `2^{18}` lanes per block of `2^{OCC_K}` positions. -/\n'
        f'noncomputable def occ : List ℕ := [{", ".join(f"occ{b}" for b in range(nblk))}]\n\n'
        f'/-- Each chunk\'s number of occurrences. -/\n'
        f'def occN : List ℕ := [{", ".join(str(c) for c in counts)}]\n\n'
        f'/-- **The chunks are the blocks\' `occCol`s.** -/\n' + eq + '\n'
        f'/-- **The counts are the blocks\' `occCol`s\'.** -/\n' + eqn +
        '\nend\nend LeanVM.Guest.Image.Gen\n')
    return files
