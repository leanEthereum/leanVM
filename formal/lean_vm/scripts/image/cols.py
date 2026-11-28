"""The core IR's image as columns (`LeanVM/Guest/Image/Cols.lean`), written as literals each tied to its fold by the
kernel: the packed position columns, a module per chunk of `2^POS_K` positions (`Gen/Pos{b}.lean`, joined in
`Gen/Pos.lean`), and the value occurrences in dense chunks of at most `2^18` lanes, each the occurrences of whole
blocks of `2^OCC_K` positions (`Gen/OccD{m}.lean`, joined in `Gen/OccD.lean`). Called by `gen.py`.
"""
import os

POS_K = 18
OCC_K = 12
OCC_LANES = 1 << 18
OCC_GROUP = 2
NS = 'namespace LeanVM.Guest.Image.Gen\n\nopen LeanVM.Guest.Image LeanVM.Guest.Packed\n\n'
IMPORTS = 'public import LeanVM.Guest.Image.Cols\nmeta import LeanVM.Guest.Packed.NatLit\n\n'
M20 = (1 << 20) - 1


def bits(r, o, w):
    return (r >> o) & ((1 << w) - 1)


def aux(r, o, w):
    return bits(r, 97 + 20 * bits(r, 85, 12) + o, w)


# the packed position columns, in `posChunk`'s order
PACKED = [
    ('kind and number of own values', lambda r: bits(r, 20, 5) | bits(r, 85, 12) << 5),
    ('context', lambda r: bits(r, 25, 60)),
    ('own values 0 to 2', lambda r: bits(r, 97, 60)),
    ('own values 3 and 4', lambda r: bits(r, 157, 40)),
    ('low limbs', lambda r: aux(r, 0, 64)),
    ('high limbs', lambda r: aux(r, 64, 64)),
]


def hexlit(lanes):
    """`nat_hex%` of the column whose 64-bit lanes are `lanes`."""
    return 'nat_hex% "' + (''.join(f'{x:016x}' for x in reversed(lanes)).lstrip('0') or '0') + '"'


def occ_lanes(r):
    """Record `r`'s value occurrences' lanes (`occLane`)."""
    base = bits(r, 0, 20) | bits(r, 20, 5) << 52
    vs = r >> 97
    return [base | i << 20 | ((vs >> 20 * i) & M20) << 32 for i in range(bits(r, 85, 12))]


def col_files(recs, gen, head):
    files = {}
    total = 1
    while total < len(recs):
        total *= 2
    total = max(total, 1 << POS_K)
    recs = recs + [0] * (total - len(recs))
    n = 1 << POS_K
    nch = total // n
    for b in range(nch):
        part = recs[b * n:(b + 1) * n]
        lits = ''.join(f'  -- {what}\n  {hexlit([f(r) for r in part])}{"," if k < len(PACKED) - 1 else ""}\n'
                       for k, (what, f) in enumerate(PACKED))
        files[os.path.join(gen, f'Pos{b}.lean')] = (
            head(f'LeanVM.Guest.Image.Gen.Pos{b}', f'Chunk {b} of the packed position columns of the core IR\'s image.') +
            IMPORTS + NS + '@[expose] public section\n\n'
            f'/-- Chunk {b} of the packed position columns, in `posChunk`\'s order. -/\n'
            f'noncomputable def pos{b} : List ℕ := [\n{lits}]\n\n'
            f'/-- **They are its `posChunk`.** -/\n'
            f'theorem pos{b}_eq : pos{b} = posChunk {b} := by decide +kernel\n\n'
            'end\nend LeanVM.Guest.Image.Gen\n')
    cases = ''.join(f'  | {b}, _ => show pos{b} = _; exact pos{b}_eq\n' for b in range(nch))
    files[os.path.join(gen, 'Pos.lean')] = (
        head('LeanVM.Guest.Image.Gen.Pos', 'The packed position columns of the core IR\'s image, a list per chunk.') +
        'public import LeanVM.Guest.Image.Cols\n' +
        ''.join(f'public import LeanVM.Guest.Image.Gen.Pos{b}\n' for b in range(nch)) + '\n' + NS +
        '@[expose] public section\n\n'
        f'/-- The packed position columns, a list per chunk of `2^{POS_K}` positions. -/\n'
        f'noncomputable def posChunks : List (List ℕ) := [{", ".join(f"pos{b}" for b in range(nch))}]\n\n'
        '/-- **Each chunk is its `posChunk`.** -/\n'
        f'theorem posChunks_eq : ∀ b < posN / 2 ^ {POS_K}, posChunks.getD b [] = posChunk b := by\n'
        f'  intro b hb\n  have hN : posN / 2 ^ {POS_K} = {nch} := by decide\n  rw [hN] at hb\n'
        f'  match b, hb with\n{cases}  | _ + {nch}, h => omega\n\n'
        'end\nend LeanVM.Guest.Image.Gen\n')
    # value occurrences, dense: whole blocks of 2^OCC_K positions per chunk
    m = 1 << OCC_K
    runs = [occ_lanes(r) for r in recs]
    counts = [sum(len(x) for x in runs[j * m:(j + 1) * m]) for j in range(total // m)]
    starts, cur = [0], 0
    for j, c in enumerate(counts):
        assert c <= OCC_LANES, (j, c)
        if cur + c > OCC_LANES:
            starts.append(j)
            cur = 0
        cur += c
    starts.append(len(counts))
    nc = len(starts) - 1
    groups = [list(range(g, min(g + OCC_GROUP, nc))) for g in range(0, nc, OCC_GROUP)]
    sizes = []
    for gi, cs in enumerate(groups):
        body = ''
        for c in cs:
            j, j2 = starts[c], starts[c + 1]
            lanes = [x for run in runs[j * m:j2 * m] for x in run]
            sizes.append(len(lanes))
            body += (f'/-- The value occurrences of positions {j * m} to {j2 * m}. -/\n'
                     f'noncomputable def occD{c} : ℕ := {hexlit(lanes)}\n\n'
                     f'/-- **They are `occChunk`\'s**, {len(lanes)} lanes. -/\n'
                     f'theorem occD{c}_eq : occChunk {OCC_K} {j} {j2 - j} = (occD{c}, {len(lanes)}) := by decide +kernel\n\n')
        files[os.path.join(gen, f'OccD{gi}.lean')] = (
            head(f'LeanVM.Guest.Image.Gen.OccD{gi}',
                 f'The value occurrences of positions {starts[cs[0]] * m} to {starts[cs[-1] + 1] * m} of the core IR\'s image.') +
            IMPORTS + NS + '@[expose] public section\n\n' + body + 'end\nend LeanVM.Guest.Image.Gen\n')
    cases = ''.join(f'  | {c}, _ => show occChunk {OCC_K} {starts[c]} {starts[c + 1] - starts[c]} = (occD{c}, {sizes[c]}); '
                    f'exact occD{c}_eq\n' for c in range(nc))
    files[os.path.join(gen, 'OccD.lean')] = (
        head('LeanVM.Guest.Image.Gen.OccD', 'The value occurrences of the core IR\'s image in dense chunks.') +
        'public import LeanVM.Guest.Image.Cols\n' +
        ''.join(f'public import LeanVM.Guest.Image.Gen.OccD{gi}\n' for gi in range(len(groups))) + '\n' + NS +
        '@[expose] public section\n\n'
        f'/-- The value occurrences in chunks of at most `2^18` lanes, each the occurrences of whole blocks of `2^{OCC_K}`\n'
        'positions. -/\n'
        f'noncomputable def occD : List ℕ := [{", ".join(f"occD{c}" for c in range(nc))}]\n\n'
        '/-- Each chunk\'s number of occurrences. -/\n'
        f'def occDN : List ℕ := [{", ".join(str(x) for x in sizes)}]\n\n'
        f'/-- The chunks\' first blocks of `2^{OCC_K}` positions, then the image\'s number of blocks. -/\n'
        f'def occDBlk : List ℕ := [{", ".join(str(x) for x in starts)}]\n\n'
        '/-- **Each chunk is its blocks\' `occChunk`.** -/\n'
        f'theorem occD_eq : ∀ c < occDN.length, occChunk {OCC_K} (occDBlk.getD c 0) (occDBlk.getD (c + 1) 0 - occDBlk.getD c 0) =\n'
        '    (occD.getD c 0, occDN.getD c 0) := by\n'
        f'  intro c hc\n  have hN : occDN.length = {nc} := rfl\n  rw [hN] at hc\n  match c, hc with\n'
        f'{cases}  | _ + {nc}, h => omega\n\n'
        'end\nend LeanVM.Guest.Image.Gen\n')
    return files
