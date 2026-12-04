# WFcommon rule 17 for `verify_stacked_opening`'s cuts: at each cut label, every register live there and every frame
# slot loaded before its next store (`liveness_arity.py` over the generated template) must be stated by the cut in the
# Lean (`Whir/StackedOpening/Cuts.lean`: L's `liveness.mentions` of its predicate, through the defs it names, or the
# register `r .xN` or the slot's offset `0xOFF` in their text, as the structural predicates `ESl X M 0x1d0 0x1c8` and
# `blkS M X.sp 0x220 0x228 3` name slots), or be listed below as dead on purpose with the reason. The twin's reads
# (`contracts/whir2_cuts.py`, the `W2STATED` dumps of a capture run) are the cross-check: a live word the Lean states
# and the twin never reads there, or the twin reads and the Lean does not state, gets its own line. Exits 1 if a live
# word is not stated in the Lean nor dead on purpose.
#
#   W2STATED=/tmp/st python3 -I capture.py --mode contracts --contracts whir2 --cut w2-... WORDS...
#   python3 -I whir2_live.py /tmp/st
#
# Standard library only.
import glob, json, os, re, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import liveness  # noqa: E402
import liveness_arity  # noqa: E402

TMPL = os.path.join(HERE, '..', '..', '..', 'Rv64mc', 'GenF', 'Tmpl', 'Verifier', 'VerifyStackedOpening.lean')
PROOF = os.path.join(HERE, '..', '..', '..', 'Rv64mcFaithful', 'ProofF')
# the cuts and the drop chain's predicates they name (`Mid`, `St`, `blkS`, `blocks`, ...)
LEAN = [os.path.join(PROOF, 'Whir', 'StackedOpening', 'Cuts.lean'), os.path.join(PROOF, 'StackedOpening', 'Chain.lean'),
        os.path.join(PROOF, 'StackedOpening', 'Defs.lean'), os.path.join(PROOF, 'StackedOpening', 'Region.lean')]
# words a structural predicate covers at the slot it is applied to (beyond `liveness.SPAN`)
SPAN = dict(liveness.SPAN, SubspaceAtH=6, VecAtH=3, KVecAtH=3, U64VecAtH=3, PVecAtH=3)


def body(name, ds, seen=None):
    """The text of def `name` and of every def of `ds` it names, transitively (lower-case names too: `blocks`)."""
    seen = set() if seen is None else seen
    if name in seen or name not in ds:
        return ''
    seen.add(name)
    return ds[name] + ''.join(body(i, ds, seen) for i in set(re.findall(r'\b(\w+)\b', ds[name])) & set(ds))

PAYLOAD = ("the error's payload word, returned in a1: VsoPost states only the result's tag (the Model's none carries "
           "no error value)")
NONE_PAYLOAD = ("the payload of the None that vec![None; mu] (fromElemGlobal, label 1809) copies whole: only the "
                "copies' tags are read back")
ROWS_UNCHECKED = ("the rows' pointer and capacity, freed at label 1800: read only on the unchecked branch at label "
                  "2026, which 0x1b8 = 1 (stated) excludes")
DEAD = {
    'w2-d0': {'x25': PAYLOAD}, 'w2-d1': {'x25': PAYLOAD}, 'w2-d2': {'x25': PAYLOAD},
    'w2-d3': {'x8': PAYLOAD}, 'w2-m': {'x8': PAYLOAD}, 'w2-xc': {'x8': PAYLOAD}, 'w2-xs': {'x8': PAYLOAD},
    'w2-x': {'x8': PAYLOAD},
    'w2-c11': {'s0x308': NONE_PAYLOAD, 's0x310': NONE_PAYLOAD},
    'w2-c12': {'s0x308': NONE_PAYLOAD, 's0x310': NONE_PAYLOAD},
    'w2-c13': {'s0x308': NONE_PAYLOAD, 's0x310': NONE_PAYLOAD},
    'w2-c14': {'s0x308': NONE_PAYLOAD, 's0x310': NONE_PAYLOAD},
    'w2-c15': {'s0x1c0': ROWS_UNCHECKED, 's0x1e8': ROWS_UNCHECKED},
    'w2-c16': {'s0x1c0': ROWS_UNCHECKED, 's0x1e8': ROWS_UNCHECKED},
}

# the cut table of `contracts/whir2_cuts.py` (name, label), without importing the capture harness
TABLE = [('w2-c0', 0), ('w2-c2', 147), ('w2-c3', 304), ('w2-c3a', 368), ('w2-c3b', 525), ('w2-c3c', 546),
         ('w2-c4', 181), ('w2-c5', 620), ('w2-c6', 734), ('w2-c7', 799), ('w2-c7a', 885), ('w2-c8', 919),
         ('w2-c9', 976), ('w2-c10', 1072), ('w2-c10a', 1194), ('w2-c11', 1466), ('w2-c12', 1719), ('w2-c13', 1736),
         ('w2-c14', 1804), ('w2-c15', 1899), ('w2-c16', 1929), ('w2-d0', 1556), ('w2-d1', 1561), ('w2-d2', 1569),
         ('w2-d3', 1571), ('w2-m', 1326), ('w2-xc', 1427), ('w2-xs', 1446), ('w2-x', 1449)]


def lean_name(name):
    """The Lean predicate of a cut: `w2-c3a` is `C3aAt`, `w2-xs` is `XSAt`."""
    t = name[3:]
    return t[0].upper() + (t[1:] if t[0] == 'c' else t[1:].upper()) + 'At'


def lean_stated(name, ds):
    """The registers and slots the cut's Lean predicate states: `liveness.mentions`, or the register or the offset
    named in its text (through the defs it names)."""
    rs, ss, _ = liveness.mentions(name, ds, set())
    text = body(name, ds)
    regs = {int(x[1:]) for x in rs} | {int(x) for x in re.findall(r'(?<![\w\'.])(?:r|\.rg) \.x(\d+)\b', text)}
    for a, b in re.findall(r'\bEReg r \.x(\d+) \.x(\d+)', text):
        regs |= {int(a), int(b)}
    regs |= {int(x) for x in re.findall(r'\bsome \.x(\d+)\b', text)}
    if re.search(r'\br = X\.regs\b', text):
        regs |= set(range(1, 32))
    slots = set(ss) | {int(x, 16) for x in re.findall(r'\b0x([0-9a-f]+)\b', text)}
    for a, b in re.findall(r'\bblkS M X\.sp (0x[0-9a-f]+|\d+) (0x[0-9a-f]+|\d+) ', text):
        slots |= {int(a, 0), int(b, 0)}
    for line in text.split('\n'):
        for m in re.finditer(r'\bM \(X\.at_ (0x[0-9a-f]+)\)', line):
            names = [n for n in re.findall(r'\b(\w+)\b', line[:m.start()]) if n in SPAN]
            slots |= {int(m.group(1), 16) + 8 * k for k in range(SPAN[names[-1]] if names else 1)}
    return regs, slots


def stated(prefix):
    out = {}
    for fn in glob.glob(prefix + '.*'):
        for k, (r, s) in json.load(open(fn)).items():
            a, b = out.setdefault(k, (set(), set()))
            a.update(r)
            b.update(s)
    return out


def main():
    st = stated(sys.argv[1])
    ds = {}
    for f in LEAN:
        ds.update(liveness.lean_defs(os.path.abspath(f)))
    path = os.path.abspath(TMPL)
    gen = path.split('/Tmpl/')[0]
    arity = liveness_arity.arities(gen, path, {}, {path})
    ins, lab = liveness.parse(path)
    cm, unknown = liveness_arity.callmem_of(ins, lab)
    # closure 1's environment holds `&scales`, whose header (24 bytes at `sp + 0x1f0`) it reads
    live, delta, _, _ = liveness.analyse(ins, lab, liveness_arity.opts_of(arity, frame=True, obj={0x1f0: 24}))
    print('rule 17 liveness check of %s; frame pointers to callees not modelled: %s' % (
        os.path.relpath(path, HERE), unknown or 'none'))
    bad = 0
    for name, l in TABLE:
        k = lab[l]
        regs, slots = live[k]
        sr, ss = st.get(name, (set(), set()))
        lr, ls = lean_stated(lean_name(name), ds)
        items = ['x%d' % int(x[1:]) for x in sorted(regs, key=lambda r: int(r[1:])) if x != 'x2']
        items += ['s0x%x' % (o - delta[k]) for o, _ in sorted(slots) if 0 <= o - delta[k] < 0x380]
        visited = name in st
        ok, dead, miss, lean_only, twin_only = [], [], [], [], []
        for it in items:
            in_lean = (it[0] == 'x' and int(it[1:]) in lr) or (it[0] == 's' and int(it[1:], 16) in ls)
            in_twin = (it[0] == 'x' and int(it[1:]) in sr) or (it[0] == 's' and int(it[1:], 16) in ss)
            if it in DEAD.get(name, {}):  # first: an existential's binding (`Mid`'s `r .x8 = v8`) reads as a mention
                dead.append(it)
            elif in_lean:
                ok.append(it)
                if visited and not in_twin:
                    lean_only.append(it)
            else:
                miss.append(it)
                if in_twin:
                    twin_only.append(it)
        bad += len(miss)
        print('%s (label %d, %s)%s: %d live, %d stated in the Lean, dead on purpose %s, MISSING %s' % (
            name, l, lean_name(name), '' if visited else ' [not visited: no twin reads recorded]', len(items),
            len(ok), ' '.join(dead) or '-', ' '.join(miss) or '-'))
        if lean_only or twin_only:
            print('    cross-check: stated in the Lean, not read by the twin: %s; read by the twin, not in the Lean: '
                  '%s' % (' '.join(lean_only) or '-', ' '.join(twin_only) or '-'))
    for name, why in sorted({(n, w) for d in DEAD.values() for n, w in d.items()}):
        print('dead on purpose, %s: %s' % (name, why))
    print('result: %s' % ('every live word stated or dead on purpose' if not bad else '%d missing' % bad))
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
